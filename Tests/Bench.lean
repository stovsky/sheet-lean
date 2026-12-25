import App.Race

/-!
# Benchmarks

Each row compares one update by the verified engine with one full pass: computing every formula
once, in an order that is already known, with no bookkeeping at all. That is the fastest way to
recompute everything, and it uses the same formula evaluator, so it is a fair opponent.
-/
namespace Sheet.Bench
open Race (typed formula fullPass orders quantity)

instance : Inhabited (Entry Value Formula) := ⟨typed 0⟩

/-- `rows` rows of `width`. The first row is typed. Each other cell is one more than the
larger of the two cells above it. -/
def grid (width rows : Nat) : Sheet := Array.ofFn (n := width * rows) fun i =>
  let r := i.val / width
  let c := i.val % width
  if r = 0 then typed c
  else formula (.op .add (.op .max (.cell (i.val - width)) (.cell ((r - 1) * width + (c + 1) % width))) (.num 1))

/-- Like a bank statement: amounts, and a running balance that adds each amount to the one before. -/
def ledger (rows : Nat) : Sheet := Array.ofFn (n := 2 * rows) fun i =>
  if i.val % 2 = 0 then typed (i.val % 100)
  else if i.val = 1 then formula (.cell 0)
  else formula (.op .add (.cell (i.val - 2)) (.cell (i.val - 1)))

/-- `n` typed cells and one cell with their sum. -/
def bigSum (n : Nat) : Sheet :=
  ((Array.range n).map fun i => typed (Int.ofNat (i % 1000))).push (formula (.across .add 0 ((List.range (n - 1)).map (· + 1))))

/-- `grid`, but only the last row's first cell is visible. -/
def mostlyHidden (width rows : Nat) : Sheet :=
  (grid width rows).mapIdx fun i e => { e with visible := i == width * (rows - 1) }

def ms (ns : Nat) : String :=
  let us := ns / 1000
  let frac := toString (us % 1000)
  s!"{us / 1000}.{"".pushn '0' (3 - frac.length)}{frac}"

def median (xs : Array Nat) : Nat := (xs.qsort (· < ·)).getD (xs.size / 2) 0

def pad (n : Nat) (s : String) : String := s!"{"".pushn ' ' (n - s.length)}{s}"

structure Row where
  name : String
  cells : Nat
  computed : Nat
  updateNs : Nat
  fullNs : Nat

/-- Times `edits 0, edits 1, ...` one update at a time, and checks the final result. -/
def measure (name : String) (s : Sheet) (edits : Nat → List (Edit Value)) (reps : Nat := 25) : IO Row := do
  let some x := Session.start verified.engine s | throw (.userError s!"{name}: did not load")
  let mut session := some x
  let mut computed := 0
  let mut updateNs := #[]
  for i in [0:reps] do
    let es := edits i
    let some x := session | unreachable!
    session := none  -- so that `x` is the only reference, as in the demo
    let t0 ← IO.monoNanosNow
    let x := x.update es
    if x.loaded.size ≠ s.size then throw (.userError "size")  -- makes sure the update ran
    let t1 ← IO.monoNanosNow
    computed := x.recomputed.length
    updateNs := updateNs.push (t1 - t0)
    session := some x
  let final := (List.range reps).foldl (fun s i => (edits i).foldl Sheet.edit s) s
  let mut fullNs := #[]
  let mut right := #[]
  for _ in [0:9] do
    let t0 ← IO.monoNanosNow
    right := fullPass final
    if right.size ≠ s.size then throw (.userError "size")
    let t1 ← IO.monoNanosNow
    fullNs := fullNs.push (t1 - t0)
  let some x := session | unreachable!
  for c in [0:s.size] do
    if final[c]!.visible && x.read c ≠ right[c]? then throw (.userError s!"{name}: wrong value in cell {c}")
  return { name, cells := s.size, computed, updateNs := median updateNs, fullNs := median fullNs }

def rows (big : Nat) : IO (List Row) := do
  let w := big / 100
  let g := grid w 100
  return [
    ← measure "orders: one quantity" (orders (big / 300)) fun i => [.set (quantity (i * 331)) (.num (i + 100))],
    ← measure "ledger: an amount 100 rows from the end" (ledger (big / 2)) fun i => [.set (2 * (big / 2 - 100)) (.num (i + 1000))],
    ← measure "grid: one input" g fun i => [.set (i * 31 % w) (.num (i * 7 + 1000000))],
    ← measure "grid: one input, only a far corner visible" (mostlyHidden w 100) fun i => [.set (w / 2) (.num (i + 1000000))],
    ← measure "grid: 1% of the inputs" g fun i => (List.range (w / 100)).map fun c => .set (c * 100) (.num (i * 1000 + 1000000)),
    ← measure "one big SUM: one input" (bigSum big) fun i => [.set (i * 101) (.num (i + 5000000))],
    ← measure "orders: the rate every row uses" (orders (big / 300)) fun i => [.set 0 (.num (i + 130))],
    ← measure "grid: every input" g fun i => (List.range w).map fun c => .set c (.num (i * 1000 + c + 1000000)),
    ← measure "ledger: the first amount" (ledger (big / 2)) fun i => [.set 0 (.num (i + 1000))]]

def loadTimes (big : Nat) : IO Unit := do
  let s := grid (big / 100) 100
  let mut loads := #[]
  let mut fulls := #[]
  for _ in [0:5] do
    let t0 ← IO.monoNanosNow
    let n := match Session.start verified.engine s with
      | some x => x.recomputed.length
      | none => 0
    if n = 0 then throw (.userError "load")
    let t1 ← IO.monoNanosNow
    if (fullPass s).size = 0 then throw (.userError "size")
    let t2 ← IO.monoNanosNow
    loads := loads.push (t1 - t0)
    fulls := fulls.push (t2 - t1)
  IO.println s!"Loading the grid ({s.size} cells) takes {ms (median loads)} ms, against {ms (median fulls)} ms for one full pass."

/-- Generous limits, for `scripts/check.sh`. An engine can satisfy every theorem and still be slow,
because the theorems count computed cells and not the bookkeeping around them. -/
def gate : IO UInt32 := do
  let big := 100000
  let mut bad := 0
  for r in ← rows big do
    -- how many times slower than a full pass this update may be, times 100
    let limit := if r.computed ≤ 100 && !r.name.startsWith "one big SUM" then 5 else if r.computed ≤ 100 then 500 else 1500
    if r.updateNs * 100 > r.fullNs * limit then
      bad := bad + 1
      IO.println s!"speed: {r.name}: {ms r.updateNs} ms against {ms r.fullNs} ms for a full pass"
  -- load, then hide and show everything
  let s := grid (big / 100) 100
  let t0 ← IO.monoNanosNow
  let some x := Session.start verified.engine s | throw (.userError "load")
  let x := x.update ((List.range s.size).map .hide)
  let x := x.update ((List.range s.size).map .show)
  if x.loaded.size ≠ s.size then throw (.userError "size")
  let t1 ← IO.monoNanosNow
  if (fullPass s).size ≠ s.size then throw (.userError "size")
  let t2 ← IO.monoNanosNow
  if t1 - t0 > 100 * (t2 - t1) then
    bad := bad + 1
    IO.println s!"speed: loading, hiding and showing {s.size} cells: {ms (t1 - t0)} ms against {ms (t2 - t1)} ms for a full pass"
  if bad = 0 then IO.println s!"speed: one edit in {big} cells is far faster than a full pass, and nothing is far slower"
  return if bad = 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  if args == ["gate"] then return ← gate
  let big := (args[0]?.bind String.toNat?).getD 100000
  IO.println "| Update | Cells | Recomputed | Engine (ms) | Full pass (ms) | |"
  IO.println "|---|---:|---:|---:|---:|---|"
  for r in ← rows big do
    let ratio := r.fullNs * 10 / max 1 r.updateNs
    let verdict := if ratio ≥ 100 then s!"{ratio / 10}x faster" else if ratio ≥ 10 then s!"{ratio / 10}.{ratio % 10}x faster"
      else s!"**{r.updateNs / max 1 r.fullNs}.{r.updateNs * 10 / max 1 r.fullNs % 10}x slower**"
    IO.println s!"| {r.name} | {r.cells} | {r.computed} | {ms r.updateNs} | {ms r.fullNs} | {verdict} |"
  loadTimes big
  return 0

end Sheet.Bench

def main := Sheet.Bench.main
