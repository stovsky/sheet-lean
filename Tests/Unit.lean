import App.Protocol

/-!
# Answers worked out by hand

The proofs say that the engine agrees with `Formula.eval`. They can't say that `eval` is ordinary
arithmetic, or that the parser reads formulas the way people do. These cases do. Cells are listed
as `A1`, `A2`, … and the last one is what the formula under test should show.
-/
namespace Sheet.Unit

def sheet (contents : List String) : String :=
  "\n".intercalate (contents.mapIdx fun i c => s!"A{i + 1}\t1\t{c}")

/-- What the last cell shows, or the error message. -/
def last (contents : List String) : String :=
  match App.loadText (sheet contents) with
  | .ok x => ((App.valuesText x).splitOn " ").getLast?.getD ""
  | .error e => e

/-- A1 = 7, A2 = -7, A3 = 0, A4 = 12, A5 = 1/0 -/
def base := ["7", "-7", "0", "12", "=1/A3"]

def formulas : List (String × String) := [
  ("=1+2*3", "7"), ("=(1+2)*3", "9"), ("=10-3-2", "5"), ("=100/10/5", "2"), ("=2*3+4*5", "26"),
  ("=-3+5", "2"), ("=-A1*2", "-14"), ("=2--3", "5"), ("=-(2+3)", "-5"), ("=2*-3", "-6"), ("=-2-3", "-5"), ("=-A1/2", "-4"), ("=-(A1/2)", "-3"), ("=--4", "4"),
  ("=A1/2", "3"), ("=A2/2", "-4"), ("=7/-2", "-4"), ("=A2/-2", "3"), ("=A1/0", "!"), ("=A5+1", "!"), ("=0*A5", "!"),
  ("=1+1=2", "1"), ("=1+1<>2", "0"), ("=3>2", "1"), ("=2>3", "0"), ("=2>=2", "1"), ("=2<=1", "0"), ("=2<3", "1"), ("=3<3", "0"),
  ("=IF(A1>5,1,2)", "1"), ("=IF(A1>7,1,2)", "2"), ("=IF(A3,1,A4)", "12"), ("=IF(1,2,A5)", "2"), ("=IF(A5,1,2)", "!"),
  ("=IFERROR(A5,9)", "9"), ("=IFERROR(A1,9)", "7"), ("=IFERROR(A5,A5)", "!"),
  ("=SUM(A1:A4)", "12"), ("=SUM(A1:A5)", "!"), ("=SUM(A1,A4,1)", "20"), ("=SUM(A1:A2,A4)", "12"), ("=SUM(A4)", "12"),
  ("=MIN(A1:A4)", "-7"), ("=MAX(A1:A4)", "12"), ("=MAX(1,A1-3)", "4"), ("=MIN(3,1,2)", "1"),
  ("=AVERAGE(A1:A4)", "3"), ("=AVERAGE(1,2)", "1"), ("=$A$1+a4", "19"), ("= sum( a1 : a2 ) + 5 ", "5"),
  ("=99999999999*99999999999", "9999999999800000000001"),
  ("  42 ", "42"), ("-5", "-5"),
  ("hello", "A6\ttype a whole number, or a formula that starts with ="), ("", "A6\ttype a whole number, or a formula that starts with ="),
  ("=", "A6\tthe formula stops too early"), ("=1+", "A6\tthe formula stops too early"), ("=(1", "A6\ta ) is missing"),
  ("=1)", "A6\t) is in the wrong place"), ("=1 2", "A6\tan operator is missing"), ("=1.5", "A6\tonly whole numbers work here"),
  ("=B1", "A6\tit mentions an empty cell"), ("=SUM(A1:A9)", "A6\tit mentions an empty cell"),
  ("=SUM(A4:A1)", "A6\ta range goes from its top left cell to its bottom right one"), ("=FOO(1)", "A6\tthere is no function called FOO"),
  ("=IF(1,2)", "A6\tIF needs three parts: a test, then a value for yes and one for no"), ("=1&2", "A6\tcan't read '&'"),
  ("=A6", "\tthat makes a cell depend on itself")]

/-- A loaded sheet, edits, then what every cell should show and which cells should be recomputed.
Cell numbers start at 0. The formulas: A3 = A1+A2, A4 = max(A3,10), A5 = A4*2, A6 = A1*100. -/
def steps : List (String × String × String) := [
  ("set 0 4", "4 3 7 10 20 400", "2 3 5"),              -- A4 stays 10, so A5 is left alone
  ("set 1 20", "4 20 24 24 48 400", "2 3 4"),
  ("set 1 20", "4 20 24 24 48 400", ""),
  ("set 1 5\nset 1 20", "4 20 24 24 48 400", ""),       -- changed and changed back
  ("set 2 99", "4 20 24 24 48 400", ""),                -- A3 is a formula
  ("hide 5\nset 0 5", "5 20 25 25 50 400", "2 3 4"),    -- A6 is hidden and left alone
  ("show 5", "5 20 25 25 50 500", "5"),
  ("nonsense\nset 77 1", "5 20 25 25 50 500", "")]

def main : IO UInt32 := do
  let mut bad := 0
  for (f, want) in formulas do
    let got := last (base ++ [f])
    if got ≠ want then
      bad := bad + 1
      IO.println s!"unit: {f} gives {got}, not {want}"
  match App.loadText (sheet ["1", "3", "=A1+A2", "=MAX(A3,10)", "=A4*2", "=A1*100"]) with
  | .error e => IO.println s!"unit: {e}"; return 1
  | .ok x =>
    let mut x := x
    for (edits, values, computed) in steps do
      x := App.updateText x edits
      let sorted := " ".intercalate ((x.recomputed.toArray.qsort (· < ·)).toList.map toString)
      if App.valuesText x ≠ values || sorted ≠ computed then
        bad := bad + 1
        IO.println s!"unit: after {edits.quote}: {App.valuesText x}, recomputed {sorted}, not {values}, recomputed {computed}"
  if bad = 0 then IO.println s!"unit: {formulas.length + steps.length} cases passed"
  return if bad = 0 then 0 else 1

end Sheet.Unit

def main := Sheet.Unit.main
