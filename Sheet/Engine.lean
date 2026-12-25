import Sheet.Spec

/-!
# The engine

Every cell gets a level, higher than the levels of all its direct inputs. Cells waiting to be
computed sit in `queue`, sorted by level, and the lowest level goes first. So when a cell's turn
comes, all its inputs are final, and it never has to be computed again in the same update.

Two marks per cell decide what goes in the queue:
* `dirty`: a formula that was never computed, or has an input that changed since it was.
* `need`: how many reasons there are to keep the cell up to date. One if it is visible, plus one
  for each mention in the formula of a needed cell. A cell with `need = 0` is left alone.

Nothing in this file has to be trusted: `Sheet/Verified.lean` proves that it does what
`Sheet/Spec.lean` asks.
-/
namespace Sheet.Impl

variable {V : Type}

/-- The shape of a sheet. It never changes once loaded. -/
structure Plan where
  /-- The direct inputs of each cell. -/
  inputs : Array (List Cell)
  /-- For each cell, the cells that mention it. -/
  users : Array (List Cell)
  level : Array Nat

structure State (V : Type) where
  plan : Plan
  /-- The latest typed value of each cell. `none` for formulas. -/
  typed : Array (Option V)
  visible : Array Bool
  /-- The value each cell shows. `none` if it was never computed. -/
  value : Array (Option V)
  dirty : Array Bool
  need : Array Nat
  /-- Cells waiting to be computed, by level. -/
  queue : Array (List Cell)
  /-- Every level below this one is empty. -/
  cursor : Nat

/-! ## Marking cells dirty -/

/-- Put `c` in the queue. -/
def push (st : State V) (c : Cell) : State V :=
  let l := st.plan.level.getD c 0
  { st with queue := st.queue.modify l (c :: ·), cursor := min st.cursor l }

/-- One of the inputs of `c` changed. -/
def touch (st : State V) (c : Cell) : State V :=
  if st.dirty.getD c true then st
  else if st.need.getD c 0 = 0 then { st with dirty := st.dirty.setIfInBounds c true }
  else push { st with dirty := st.dirty.setIfInBounds c true } c

/-- Give `c` a new value. If it differs from the old one, the cells that use `c` become dirty. -/
def assign [DecidableEq V] (st : State V) (c : Cell) (v : V) : State V :=
  if st.value.getD c none = some v then st
  else (st.plan.users.getD c []).foldl touch { st with value := st.value.setIfInBounds c (some v) }

/-! ## Counting reasons to be needed -/

/-- Each cell in `todo` got one more reason to be needed. A cell that had none before needs its own
inputs from now on, and is added to `woken`. -/
def retain (inputs : Array (List Cell)) (todo : List Cell) (need : Array Nat) (woken : List Cell) :
    Array Nat × List Cell :=
  match todo with
  | [] => (need, woken)
  | c :: todo =>
    if h : c < need.size then
      if h0 : need[c] = 0 then retain inputs (inputs.getD c [] ++ todo) (need.set c 1) (c :: woken)
      else retain inputs todo (need.set c (need[c] + 1)) woken
    else retain inputs todo need woken
termination_by (need.countP (· == 0), todo.length)
decreasing_by
  · apply Prod.Lex.left
    have : 0 < need.countP (· == 0) := Array.countP_pos_iff.2 ⟨need[c], Array.getElem_mem h, by simp [h0]⟩
    simp [Array.countP_set, h0]; omega
  · apply Prod.Lex.right' <;> simp [Array.countP_set, h0]
  · apply Prod.Lex.right; simp

/-- Each cell in `todo` lost one reason to be needed. A cell that has none left stops needing its
own inputs. -/
def release (inputs : Array (List Cell)) (todo : List Cell) (need : Array Nat) : Array Nat :=
  match todo with
  | [] => need
  | c :: todo =>
    if h : c < need.size then
      if h1 : need[c] = 1 then release inputs (inputs.getD c [] ++ todo) (need.set c 0)
      else release inputs todo (need.set c (need[c] - 1))
    else release inputs todo need
termination_by (need.countP (· != 0), todo.length)
decreasing_by
  · apply Prod.Lex.left
    have : 0 < need.countP (· != 0) := Array.countP_pos_iff.2 ⟨need[c], Array.getElem_mem h, by simp [h1]⟩
    simp [Array.countP_set, h1]; omega
  · apply Prod.Lex.right'
    · by_cases h0 : need[c] = 0
      · simp [Array.countP_set, h0]
      · have : 0 < need.countP (· != 0) :=
          Array.countP_pos_iff.2 ⟨need[c], Array.getElem_mem h, by simp [h0]⟩
        have : need[c] - 1 ≠ 0 := by omega
        simp [Array.countP_set, h0, this]; omega
    · simp
  · apply Prod.Lex.right; simp

/-- The cells in `cs` got one more reason to be needed. Newly needed dirty cells go in the queue. -/
def want (st : State V) (cs : List Cell) : State V :=
  let (need, woken) := retain st.plan.inputs cs st.need []
  woken.foldl (fun st c => if st.dirty.getD c false then push st c else st) { st with need := need }

/-! ## Edits -/

/-- Make one edit. Typed values are only written down, in `typed`, and their cells added to the list.
They take effect in `edit`, so typing 5 and then the old value again changes nothing. -/
def editOne (x : State V × List Cell) : Edit V → State V × List Cell
  | .set c v =>
    let (st, changed) := x
    if (st.typed.getD c none).isSome then
      ({ st with typed := st.typed.setIfInBounds c (some v) }, c :: changed)
    else (st, changed)
  | .show c =>
    let (st, changed) := x
    if st.visible.getD c true then (st, changed)
    else (want { st with visible := st.visible.setIfInBounds c true } [c], changed)
  | .hide c =>
    let (st, changed) := x
    if st.visible.getD c false then
      ({ st with
          visible := st.visible.setIfInBounds c false
          need := release st.plan.inputs [c] st.need }, changed)
    else (st, changed)

/-- Show the latest typed value of `c`. -/
def flush [DecidableEq V] (st : State V) (c : Cell) : State V :=
  match st.typed.getD c none with
  | some v => assign st c v
  | none => st

def edit [DecidableEq V] (st : State V) (edits : List (Edit V)) : State V :=
  let (st, changed) := edits.foldl editOne (st, [])
  changed.foldl flush st

/-! ## Computing -/

/-- Take the next dirty and needed cell out of the queue. -/
def scan (dirty : Array Bool) (need : Array Nat) (queue : Array (List Cell)) (cursor : Nat) :
    Option Cell × Array (List Cell) × Nat :=
  if h : cursor < queue.size then
    match hq : queue[cursor] with
    | [] => scan dirty need queue (cursor + 1)
    | c :: cs =>
      if dirty.getD c false && need.getD c 0 != 0 then (some c, queue.set cursor cs, cursor)
      else scan dirty need (queue.set cursor cs) cursor
  else (none, queue, cursor)
termination_by (queue.size - cursor, (queue.getD cursor []).length)
decreasing_by
  · apply Prod.Lex.left; omega
  · simp only [Array.size_set]; apply Prod.Lex.right; simp [h, hq]

def next (st : State V) : Option Cell × State V :=
  let (c, queue, cursor) := scan st.dirty st.need st.queue st.cursor
  (c, { st with queue := queue, cursor := cursor })

def store [DecidableEq V] (st : State V) (c : Cell) (v : V) : State V :=
  assign { st with dirty := st.dirty.setIfInBounds c false } c v

def read (st : State V) (c : Cell) : Option V := st.value.getD c none

/-! ## Loading -/

/-- For each cell, the cells that mention it, once per mention. -/
def usersOf (inputs : Array (List Cell)) : Array (List Cell) :=
  (List.range inputs.size).foldl (init := .replicate inputs.size []) fun users c =>
    (inputs.getD c []).foldl (fun users d => users.modify d (c :: ·)) users

/-- Working state of the sort that finds the levels. -/
structure Sorting where
  /-- Cells whose inputs are all done. -/
  ready : List Cell
  /-- For each cell, how many of its inputs are not done. -/
  missing : Array Nat
  level : Array Nat

/-- An input of `c`, one level below `l`, is done. -/
def Sorting.arrive (l : Nat) (x : Sorting) (c : Cell) : Sorting :=
  let m := x.missing.getD c 0 - 1
  { ready := if m = 0 then c :: x.ready else x.ready
    missing := x.missing.setIfInBounds c m
    level := x.level.modify c (max l) }

/-- Repeatedly take a ready cell and tell its users. Returns the levels and how many cells got done.
Cells on a cycle never do. -/
def sort (users : Array (List Cell)) (limit : Nat) (x : Sorting) (done : Nat) : Array Nat × Nat :=
  match limit, x with
  | limit + 1, { ready := c :: ready, missing, level } =>
    sort users limit
      ((users.getD c []).foldl (Sorting.arrive (level.getD c 0 + 1)) { ready, missing, level }) (done + 1)
  | _, x => (x.level, done)

def inputsOf (o : Outline V) : Array (List Cell) :=
  o.map fun e => match e.content with
    | .typed _ => []
    | .formula ds => ds

def typedOf (o : Outline V) : Array (Option V) :=
  o.map fun e => match e.content with
    | .typed v => some v
    | .formula _ => none

/-- The levels, and how many cells could be given one. -/
def levelsOf (inputs users : Array (List Cell)) : Array Nat × Nat :=
  let missing := inputs.map List.length
  let ready := (List.range inputs.size).filter fun c => missing.getD c 1 = 0
  sort users inputs.size { ready, missing, level := .replicate inputs.size 0 } 0

/-- Nothing computed, nothing needed, every formula dirty. -/
def begin (o : Outline V) (plan : Plan) : State V :=
  let levels := plan.level.foldl max 0 + 1
  let typed := typedOf o
  { plan, typed
    visible := o.map (·.visible)
    value := typed
    dirty := typed.map (·.isNone)
    need := .replicate o.size 0
    queue := .replicate levels []
    cursor := levels }

def load (o : Outline V) : Option (State V) :=
  let inputs := inputsOf o
  if inputs.all fun ds => ds.all (· < o.size) then
    let users := usersOf inputs
    let (level, done) := levelsOf inputs users
    if done = o.size then
      let st := begin o { inputs, users, level }
      some (want st ((List.range o.size).filter fun c => st.visible.getD c false))
    else none
  else none

end Sheet.Impl

namespace Sheet

@[reducible] def impl : Engine where
  State := Impl.State
  load := Impl.load
  edit := Impl.edit
  next := Impl.next
  store := Impl.store
  read := Impl.read

end Sheet
