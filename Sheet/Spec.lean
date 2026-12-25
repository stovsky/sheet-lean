/-!
# The claims

This is the file to review. It says what a sheet is, what the right answer is, what an engine may
do, and what is proved about it. Nothing here is a proof. `Sheet/Verified.lean` supplies an engine
together with proofs of everything in `Correct`, and that engine is the one the demo runs.
-/
namespace Sheet

/-! ## Values and formulas -/

inductive Error where
  | divByZero
  deriving DecidableEq, Repr

inductive Value where
  | num (n : Int)
  | err (e : Error)
  deriving DecidableEq, Repr

instance : Inhabited Value := ⟨.num 0⟩

/-- Cells are numbered from 0. -/
abbrev Cell := Nat

inductive Op where
  | add | sub | mul | div | min | max | eq | ne | lt | le
  deriving DecidableEq, Repr

/-- Division rounds down. Comparisons give 1 for true and 0 for false. -/
def Op.onInts : Op → Int → Int → Value
  | add, x, y => .num (x + y)
  | sub, x, y => .num (x - y)
  | mul, x, y => .num (x * y)
  | div, x, y => if y = 0 then .err .divByZero else .num (x.fdiv y)
  | min, x, y => .num (if x ≤ y then x else y)
  | max, x, y => .num (if x ≤ y then y else x)
  | eq, x, y => .num (if x = y then 1 else 0)
  | ne, x, y => .num (if x = y then 0 else 1)
  | lt, x, y => .num (if x < y then 1 else 0)
  | le, x, y => .num (if x ≤ y then 1 else 0)

/-- An error on either side is the result. The left one wins. -/
def Op.apply (o : Op) : Value → Value → Value
  | .num x, .num y => o.onInts x y
  | .num _, .err e => .err e
  | .err e, _ => .err e

inductive Formula where
  | num (n : Int)
  | cell (c : Cell)
  | op (o : Op) (a b : Formula)
  /-- `IF(test, yes, no)`. Zero means no. -/
  | cond (test yes no : Formula)
  /-- `IFERROR(a, b)` -/
  | ifError (a b : Formula)
  /-- `o` across a range: `SUM(B1:B3)` is `across .add B1 [B2, B3]`. -/
  | across (o : Op) (c : Cell) (cs : List Cell)
  deriving Repr

/-- The value of a formula, given the value of every cell. -/
def Formula.eval (read : Cell → Value) : Formula → Value
  | num n => .num n
  | cell c => read c
  | op o a b => o.apply (a.eval read) (b.eval read)
  | cond test yes no => match test.eval read with
    | .num n => if n = 0 then no.eval read else yes.eval read
    | .err e => .err e
  | ifError a b => match a.eval read with
    | .num n => .num n
    | .err _ => b.eval read
  | across o c cs => cs.foldl (fun total d => o.apply total (read d)) (read c)

/-- The cells a formula mentions. -/
def Formula.mentions : Formula → List Cell
  | num _ => []
  | cell c => [c]
  | op _ a b | ifError a b => a.mentions ++ b.mentions
  | cond test yes no => test.mentions ++ yes.mentions ++ no.mentions
  | across _ c cs => c :: cs

/-! ## Sheets -/

/-- What a cell holds: a value somebody typed, or a formula. -/
inductive Content (V F : Type) where
  | typed (v : V)
  | formula (f : F)
  deriving Repr

structure Entry (V F : Type) where
  content : Content V F
  visible : Bool
  deriving Repr

/-- A sheet. Cell `c` is entry number `c`. -/
abbrev Sheet := Array (Entry Value Formula)

inductive Edit (V : Type) where
  | set (c : Cell) (v : V)
  | show (c : Cell)
  | hide (c : Cell)
  deriving Repr

namespace Sheet

/-- The direct inputs of a cell: the cells its formula mentions. -/
def inputs (s : Sheet) (c : Cell) : List Cell :=
  match s[c]? with
  | some { content := .formula f, .. } => f.mentions
  | _ => []

/-- `c` uses `d`, directly or through other cells. -/
inductive DependsOn (s : Sheet) : Cell → Cell → Prop where
  | direct : d ∈ s.inputs c → DependsOn s c d
  | through : d ∈ s.inputs c → DependsOn s d e → DependsOn s c e

/-- Formulas mention only cells that exist, and no cell depends on itself. -/
structure Valid (s : Sheet) : Prop where
  exist : ∀ c, ∀ d ∈ s.inputs c, d < s.size
  acyclic : ∀ c, ¬ s.DependsOn c c

def Visible (s : Sheet) (c : Cell) : Prop := ∃ e, s[c]? = some e ∧ e.visible = true

/-- `c` is visible, or something visible depends on it. -/
def Needed (s : Sheet) (c : Cell) : Prop := ∃ v, s.Visible v ∧ (v = c ∨ s.DependsOn v c)

/-- Make one edit. Typing into a formula cell, or editing a cell that doesn't exist, does nothing. -/
def edit (s : Sheet) : Edit Value → Sheet
  | .set c v => s.modify c fun e => match e.content with
    | .typed _ => { e with content := .typed v }
    | .formula _ => e
  | .show c => s.modify c fun e => { e with visible := true }
  | .hide c => s.modify c fun e => { e with visible := false }

/-- The value of cell `c`, given the values of the cells it mentions. -/
def compute (s : Sheet) (c : Cell) (read : Cell → Value) : Value :=
  match s[c]? with
  | some { content := .typed v, .. } => v
  | some { content := .formula f, .. } => f.eval read
  | none => default

/-- One pass over the whole sheet, computing every cell from the values in `old`. -/
def sweep (s : Sheet) (old : Array Value) : Array Value :=
  (Array.range s.size).map fun c => s.compute c fun d => old.getD d default

/-- **The right answer.** Start from nothing and recompute the whole sheet, as many times as it has
cells. Slow, but obviously uses no cache. (`Sheet/Sanity.lean` proves that every cell then equals
its own formula, and that no other values do.) -/
def scratch (s : Sheet) : Array Value :=
  Nat.repeat s.sweep s.size #[]

/-- The sheet after the first `k` updates. Each update is a batch of edits. -/
def after (s : Sheet) (updates : Nat → List (Edit Value)) : Nat → Sheet
  | 0 => s
  | k + 1 => (updates k).foldl edit (s.after updates k)

end Sheet

/-! ## Engines

An engine works for any type `V` of values. It can store values and compare them, but it has no
way to make one, and it is never shown a formula: `Outline` replaces each formula by the list of
cells it mentions. So the only way to get a cell computed is to ask `settle`, which does every
computation and writes each one down. An engine can't do extra work off the record. -/

abbrev Outline (V : Type) := Array (Entry V (List Cell))

def Sheet.outline (s : Sheet) : Outline Value :=
  s.map fun e => match e.content with
    | .typed v => { e with content := .typed v }
    | .formula f => { e with content := .formula f.mentions }

structure Engine where
  State : Type → Type
  /-- `none` means the sheet is not valid. -/
  load : {V : Type} → [DecidableEq V] → Outline V → Option (State V)
  /-- Take in a batch of edits. -/
  edit : {V : Type} → [DecidableEq V] → State V → List (Edit V) → State V
  /-- Which cell to compute next. `none` means everything is up to date. -/
  next : {V : Type} → State V → Option Cell × State V
  /-- Receive the value just computed for a cell. -/
  store : {V : Type} → [DecidableEq V] → State V → Cell → V → State V
  /-- The value to show for a cell. -/
  read : {V : Type} → State V → Cell → Option V

/-- Compute whatever the engine asks for until it stops asking, adding each computed cell to `log`.
`limit` only makes it obvious that this ends. -/
def settle (E : Engine) (s : Sheet) (limit : Nat) (st : E.State Value) (log : List Cell) :
    E.State Value × List Cell :=
  match limit with
  | 0 => (st, log)
  | limit + 1 => match E.next st with
    | (none, st) => (st, log)
    | (some c, st) =>
      let v := s.compute c fun d => (E.read st d).getD default
      settle E s limit (E.store st c v) (c :: log)

/-- A loaded sheet. This is what the demo runs. -/
structure Session (E : Engine) where
  /-- The sheet as it was loaded. Only its formulas are used. -/
  loaded : Sheet
  state : E.State Value
  /-- The cells computed by the latest update, newest first. -/
  recomputed : List Cell

namespace Session

def settled (E : Engine) (s : Sheet) (st : E.State Value) : Session E :=
  let (st, log) := settle E s s.size st []
  { loaded := s, state := st, recomputed := log }

def start (E : Engine) (s : Sheet) : Option (Session E) :=
  (E.load s.outline).map (settled E s)

def update {E : Engine} (x : Session E) (edits : List (Edit Value)) : Session E :=
  settled E x.loaded (E.edit x.state edits)

def read {E : Engine} (x : Session E) (c : Cell) : Option Value := E.read x.state c

/-- The session after the first `k` updates. -/
def after {E : Engine} (x : Session E) (updates : Nat → List (Edit Value)) : Nat → Session E
  | 0 => x
  | k + 1 => (x.after updates k).update (updates k)

end Session

/-! ## The claims -/

/-- What is proved. `s` is any sheet, `x` is the engine having loaded it, `updates` is any sequence
of updates, and `k` says how many of them have been made. -/
structure Correct (E : Engine) : Prop where
  /-- The engine loads exactly the valid sheets. -/
  loads : ∀ s, (∃ x, Session.start E s = some x) ↔ s.Valid
  /-- **Never stale.** Every visible cell shows the right answer. -/
  never_stale : ∀ s x, Session.start E s = some x → ∀ updates k c,
    (s.after updates k).Visible c → (x.after updates k).read c = (s.after updates k).scratch[c]?
  /-- **No needless work, 1.** No cell is recomputed twice in one update. -/
  once : ∀ s x, Session.start E s = some x → ∀ updates k,
    (x.after updates k).recomputed.Nodup
  /-- **No needless work, 2.** A cell is recomputed only if something visible depends on it. -/
  needed : ∀ s x, Session.start E s = some x → ∀ updates k,
    ∀ c ∈ (x.after updates k).recomputed, (s.after updates k).Needed c
  /-- **No needless work, 3.** If a cell is computed in update `j` and again in a later update `k`,
  then in between, the right answer for one of its direct inputs changed. -/
  changed : ∀ s x, Session.start E s = some x → ∀ updates j k, j < k →
    ∀ c ∈ (x.after updates j).recomputed, c ∈ (x.after updates k).recomputed →
      ∃ d ∈ s.inputs c, ∃ i, j < i ∧ i ≤ k ∧
        (s.after updates i).scratch[d]? ≠ (s.after updates j).scratch[d]?

/-- An engine and the proof that it is correct. The demo runs the `engine` of the one value of this
type in `Sheet/Verified.lean`. -/
structure Verified where
  engine : Engine
  correct : Correct engine

end Sheet
