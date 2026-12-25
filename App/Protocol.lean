import Sheet.Verified
import App.Parse

/-!
# The app

Everything between the web page and the verified engine: reads a sheet and edits from text, runs
`verified.engine`, and writes the results as text. Not proved, but it makes no decisions about what
to compute. That is all `Session.start` and `Session.update`.
-/
namespace Sheet

abbrev App := Session verified.engine

namespace App

structure Line where
  name : String
  col : Nat
  row : Nat
  visible : Bool
  content : String

/-- One cell per line: its name, 1 or 0 for visible, and what it holds, with tabs between. -/
def readLine (l : String) : Except String Line :=
  match l.splitOn "\t" with
  | name :: visible :: content => match Parse.cellName name with
    | some (col, row) => return { name, col, row, visible := visible = "1", content := "\t".intercalate content }
    | none => throw s!"{name}\tis not a cell name"
  | _ => throw s!"\tcan't read the line {l}"

def readSheet (text : String) : Except String Sheet := do
  let lines ← (text.splitOn "\n").toArray.filter (· ≠ "") |>.mapM readLine
  let width := lines.foldl (fun n l => max n (l.col + 1)) 0
  let height := lines.foldl (fun n l => max n (l.row + 1)) 0
  -- `places[row * width + col]` is the number of the cell there
  let places : Array (Option Cell) := (lines.mapIdx fun i l => (i, l)).foldl
    (fun a (i, l) => a.setIfInBounds (l.row * width + l.col) (some i)) (.replicate (width * height) none)
  let find (col row : Nat) : Except String Cell :=
    match if col < width then places[row * width + col]? else none with
    | some (some c) => return c
    | _ => throw "it mentions an empty cell"
  lines.mapM fun l => match Parse.content find l.content with
    | .ok content => return { content, visible := l.visible }
    | .error e => throw s!"{l.name}\t{e}"

def loadText (text : String) : Except String App := do
  let sheet ← readSheet text
  match Session.start verified.engine sheet with
  | some x => return x
  | none => throw "\tthat makes a cell depend on itself"

/-- One edit per line: `set 12 450`, `show 12` or `hide 12`, where 12 is the number of the cell. -/
def readEdit (l : String) : Option (Edit Value) :=
  match l.splitOn " " with
  | ["set", c, v] => return .set (← c.toNat?) (.num (← v.toInt?))
  | ["show", c] => return .show (← c.toNat?)
  | ["hide", c] => return .hide (← c.toNat?)
  | _ => none

def updateText (x : App) (text : String) : App :=
  Session.update x ((text.splitOn "\n").filterMap readEdit)

def showValue : Option Value → String
  | some (.num n) => toString n
  | some (.err .divByZero) => "!"
  | none => "?"

/-- The cells that the latest update computed, in order. -/
def recomputedText (x : App) : String :=
  " ".intercalate (x.recomputed.reverse.map toString)

/-- What the engine shows for every cell. The theorems speak about the visible ones. -/
def valuesText (x : App) : String :=
  " ".intercalate ((List.range x.loaded.size).map fun c => showValue (x.read c))

end App
end Sheet
