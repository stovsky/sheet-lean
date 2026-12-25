import Sheet.Spec

/-!
# Reading formulas

Turns text such as `=IF(B2>=10, SUM(C3:C9)/2, 0)` into a `Formula`. This file is not proved. If it
misread a formula, the engine would correctly compute the wrong thing. `Tests/Unit.lean` and
`web/test.mjs` test it.
-/
namespace Sheet.Parse

inductive Token where
  | num (n : Nat)
  /-- Letters only: a function name. -/
  | word (w : String)
  /-- `B12` is column 1, row 11. -/
  | ref (col row : Nat)
  | sym (s : String)
  deriving Repr, BEq

/-- `A` is 0, `Z` is 25, `AA` is 26. -/
def column (letters : List Char) : Nat :=
  letters.foldl (fun n c => n * 26 + (c.toNat - 'A'.toNat + 1)) 0 - 1

def digits (ds : List Char) : Nat := ds.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

def cellName (s : String) : Option (Nat × Nat) :=
  let letters := s.toList.takeWhile (·.isUpper)
  let rest := s.toList.dropWhile (·.isUpper)
  if letters.isEmpty || rest.isEmpty || !rest.all (·.isDigit) || digits rest = 0 then none
  else some (column letters, digits rest - 1)

/-- `limit` is the number of characters left, and makes it obvious that this ends. -/
def tokens : (limit : Nat) → List Char → Except String (List Token)
  | _, [] => return []
  | 0, _ => throw "too long"
  | limit + 1, c :: cs => do
    if c = ' ' then tokens limit cs
    else if c.isDigit then
      let ds := (c :: cs).takeWhile (·.isDigit)
      let rest := (c :: cs).dropWhile (·.isDigit)
      if rest.head? = some '.' then throw "only whole numbers work here"
      return .num (digits ds) :: (← tokens limit rest)
    else if c.isAlpha || c = '$' then
      let w := (c :: cs).takeWhile fun c => c.isAlphanum || c = '$'
      let rest := (c :: cs).dropWhile fun c => c.isAlphanum || c = '$'
      let name := String.ofList ((w.filter (· ≠ '$')).map (·.toUpper))
      let t ← match cellName name with
        | some (col, row) => pure (.ref col row)
        | none => if name.toList.all (·.isUpper) && !name.isEmpty then pure (.word name) else throw s!"what is {name}?"
      return t :: (← tokens limit rest)
    else match c, cs with
      | '<', '=' :: cs => return .sym "<=" :: (← tokens limit cs)
      | '>', '=' :: cs => return .sym ">=" :: (← tokens limit cs)
      | '<', '>' :: cs => return .sym "<>" :: (← tokens limit cs)
      | _, _ =>
        if "+-*/()<>=,:".toList.contains c then return .sym (String.singleton c) :: (← tokens limit cs)
        else throw s!"can't read '{c}'"

/-- How tightly each operator binds, and what it means. -/
def binary : String → Option (Nat × (Formula → Formula → Formula))
  | "=" => some (1, .op .eq)
  | "<>" => some (1, .op .ne)
  | "<" => some (1, .op .lt)
  | "<=" => some (1, .op .le)
  | ">" => some (1, fun a b => .op .lt b a)
  | ">=" => some (1, fun a b => .op .le b a)
  | "+" => some (2, .op .add)
  | "-" => some (2, .op .sub)
  | "*" => some (3, .op .mul)
  | "/" => some (3, .op .div)
  | _ => none

/-- An argument of a function: a formula, or the cells of a range. -/
inductive Arg where
  | one (f : Formula)
  | range (c : Cell) (cs : List Cell)

/-- `o` across all arguments. -/
def combine (o : Op) (args : List Arg) : Except String Formula :=
  let one : Arg → Formula
    | .one f => f
    | .range c cs => .across o c cs
  match args.map one with
  | [] => throw "needs something to work on"
  | f :: fs => return fs.foldl (.op o) f

def call (name : String) (args : List Arg) : Except String Formula :=
  match name, args with
  | "SUM", _ => combine .add args
  | "MIN", _ => combine .min args
  | "MAX", _ => combine .max args
  | "AVERAGE", _ => do
    let count := args.foldl (fun n a => match a with | .one _ => n + 1 | .range _ cs => n + 1 + cs.length) 0
    return .op .div (← combine .add args) (.num count)
  | "IF", [.one test, .one yes, .one no] => return .cond test yes no
  | "IF", _ => throw "IF needs three parts: a test, then a value for yes and one for no"
  | "IFERROR", [.one a, .one b] => return .ifError a b
  | "IFERROR", _ => throw "IFERROR needs two parts"
  | _, _ => throw s!"there is no function called {name}"

section
variable (find : Nat → Nat → Except String Cell)

/-- The cells of a rectangle, row by row. -/
def rectangle (c₁ r₁ c₂ r₂ : Nat) : Except String Arg := do
  let cells ← (List.range (r₂ + 1 - r₁)).mapM fun r =>
    (List.range (c₂ + 1 - c₁)).mapM fun c => find (c₁ + c) (r₁ + r)
  match cells.flatten with
  | [] => throw "a range goes from its top left cell to its bottom right one"
  | c :: cs => return .range c cs

mutual
/-- A formula whose operators bind at least as tightly as `level`. -/
def expr : (limit : Nat) → (level : Nat) → List Token → Except String (Formula × List Token)
  | 0, _, _ => throw "too long"
  | limit + 1, level, ts => do
    let (a, ts) ← atom limit ts
    more limit level a ts

/-- What follows `a`. -/
def more : (limit : Nat) → (level : Nat) → Formula → List Token → Except String (Formula × List Token)
  | 0, _, _, _ => throw "too long"
  | limit + 1, level, a, .sym s :: ts => match binary s with
    | some (l, f) =>
      if level ≤ l then do
        let (b, ts) ← expr limit (l + 1) ts
        more limit level (f a b) ts
      else return (a, .sym s :: ts)
    | none => return (a, .sym s :: ts)
  | _, _, a, ts => return (a, ts)

def atom : (limit : Nat) → List Token → Except String (Formula × List Token)
  | 0, _ => throw "too long"
  | _, .num n :: ts => return (.num n, ts)
  | _, .ref c r :: ts => return (.cell (← find c r), ts)
  | limit + 1, .sym "-" :: ts => do
    let (a, ts) ← atom limit ts  -- so `-7/2` is `(-7)/2`
    return (.op .sub (.num 0) a, ts)
  | limit + 1, .sym "(" :: ts => do
    let (a, ts) ← expr limit 0 ts
    match ts with
    | .sym ")" :: ts => return (a, ts)
    | _ => throw "a ) is missing"
  | limit + 1, .word w :: .sym "(" :: ts => do
    let (as, ts) ← args limit ts
    return (← call w as, ts)
  | _, .word w :: _ => throw s!"what is {w}?"
  | _, .sym s :: _ => throw s!"{s} is in the wrong place"
  | _, [] => throw "the formula stops too early"

/-- Arguments up to the closing parenthesis. -/
def args : (limit : Nat) → List Token → Except String (List Arg × List Token)
  | 0, _ => throw "too long"
  | limit + 1, ts => do
    let (a, ts) ← match ts with
      | .ref c₁ r₁ :: .sym ":" :: .ref c₂ r₂ :: ts => do pure (← rectangle find c₁ r₁ c₂ r₂, ts)
      | _ => do
        let (f, ts) ← expr limit 0 ts
        pure (.one f, ts)
    match ts with
    | .sym ")" :: ts => return ([a], ts)
    | .sym "," :: ts => do
      let (as, ts) ← args limit ts
      return (a :: as, ts)
    | _ => throw "a ) is missing"
end

/-- What a cell holds: a whole number, or `=` and a formula. `find` looks up a cell by column and row. -/
def content (s : String) : Except String (Content Value Formula) := do
  match s.trimAscii.toString.toList with
  | '=' :: cs =>
    let ts ← tokens (cs.length + 1) cs
    match ← expr find (4 * ts.length + 4) 0 ts with
    | (f, []) => return .formula f
    | (_, .sym s :: _) => throw s!"{s} is in the wrong place"
    | _ => throw "an operator is missing"
  | cs => match (String.ofList cs).toInt? with
    | some n => return .typed (.num n)
    | none => throw "type a whole number, or a formula that starts with ="
end

end Sheet.Parse
