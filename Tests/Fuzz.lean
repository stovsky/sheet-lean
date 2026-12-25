import Sheet.Spec

/-!
# The fuzzer

Loads random sheets into an engine, makes random edits, and checks every claim in `Sheet/Spec.lean`
by brute force, against the slow from-scratch answer. It knows nothing about how the engine works.
-/
namespace Sheet.Fuzz

/-! ## Random things -/

instance : Inhabited Op := ⟨.add⟩
instance : Inhabited (Edit Value) := ⟨.show 0⟩
instance : Inhabited (Entry Value Formula) := ⟨{ content := .typed default, visible := false }⟩

abbrev Rand := StateM UInt64

/-- A random number below `n` (or 0). -/
def below (n : Nat) : Rand Nat := do
  -- splitmix64
  let s := (← get) + 0x9E3779B97F4A7C15
  set s
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  return (z ^^^ (z >>> 31)).toNat % max n 1

/-- True once in `n` times. -/
def oneIn (n : Nat) : Rand Bool := return (← below n) = 0

def pick {α} [Inhabited α] (xs : Array α) : Rand α := return xs[← below xs.size]!

/-- Mostly small numbers, so that results often stay the same and errors are common. -/
def value : Rand Value := do
  if ← oneIn 12 then return .err .divByZero
  if ← oneIn 12 then return .num ((← below 1000000) * 1000000007 - 500000000000000)
  return .num ((← below 7) - 3)

def ops : Array Op := #[.add, .sub, .mul, .div, .min, .max, .eq, .ne, .lt, .le]

/-- A random formula that mentions only cells from `from`. -/
def formula (cells : Array Cell) : Nat → Rand Formula
  | 0 => leaf
  | depth + 1 => do
    match ← below 9 with
    | 0 | 1 => leaf
    | 2 | 3 | 4 => return .op (← pick ops) (← formula cells depth) (← formula cells depth)
    | 5 => return .cond (← formula cells depth) (← formula cells depth) (← formula cells depth)
    | 6 => return .ifError (← formula cells depth) (← formula cells depth)
    | _ =>
      if cells.isEmpty then return .num 1
      let mut cs := []
      for _ in [0:← below 6] do cs := (← pick cells) :: cs
      return .across (← pick #[.add, .min, .max, .mul]) (← pick cells) cs
where
  leaf : Rand Formula := do
    if cells.isEmpty || (← oneIn 4) then return .num ((← below 7) - 3)
    return .cell (← pick cells)

/-- A random sheet of `n` cells. Cells mention only cells before them in a random order, except that
one sheet in five also gets a few arbitrary mentions, which may make cycles or point nowhere. -/
def sheet (n : Nat) : Rand Sheet := do
  let mut order := Array.range n
  for i in [0:n] do order := order.swapIfInBounds i (i + (← below (n - i)))
  let wild ← oneIn 5
  let typedOneIn := 2 + (← below 5)
  let hiddenOneIn := 1 + (← below 6)
  let reach := 1 + (← below n)
  let mut s : Sheet := .replicate n { content := .typed (.num 0), visible := false }
  for i in [0:n] do
    let content ← if ← oneIn typedOneIn then pure (.typed (← value)) else do
      let mut cells := order.extract (i - reach) i
      if wild && (← oneIn 6) then cells := cells.push (← below (n + 1))
      pure (.formula (← formula cells 3))
    s := s.setIfInBounds order[i]! { content, visible := !(← oneIn hiddenOneIn) }
  return s

def edits (n : Nat) : Rand (List (Edit Value)) := do
  let mut out := []
  for _ in [0:← below (← pick #[2, 3, 8])] do
    let c ← below (n + 1)
    out := (← pick #[Edit.set c (← value), .set c (← value), .show c, .hide c]) :: out
    -- sometimes type something and then something else
    if ← oneIn 5 then out := .set c (← value) :: out
  return out

/-! ## Brute-force versions of the claims -/

/-- `m[c][d]` says whether `c` depends on `d`: all paths of length 1, then 2, 4, 8, ... -/
def dependsOn (s : Sheet) : Array (Array Bool) := Id.run do
  let n := s.size
  let mut m := Array.ofFn (n := n) fun c => Array.ofFn (n := n) fun d => (s.inputs c).contains d.val
  for _ in [0:n.log2 + 1] do
    m := m.map fun row => Array.ofFn (n := n) fun d =>
      row[d]! || (Array.range n).any fun e => row[e]! && m[e]![d]!
  return m

def valid (s : Sheet) : Bool :=
  let m := dependsOn s
  (Array.range s.size).all fun c => (s.inputs c).all (· < s.size) && !m[c]![c]!

/-- Everything wrong with one update. `history` holds the right answers so far, the current one
included, and `last` says in which update each cell was last computed. -/
def problems (E : Engine) (s : Sheet) (depends : Array (Array Bool)) (x : Session E)
    (history : Array (Array Value)) (last : Array (Option Nat)) : List String := Id.run do
  let mut out := []
  let now := history.back!
  let visible (c : Nat) := s[c]!.visible
  for c in [0:s.size] do
    if visible c && x.read c ≠ now[c]? then out := s!"stale: cell {c}" :: out
  if !decide x.recomputed.Nodup then out := s!"computed twice in one update: {x.recomputed}" :: out
  for c in x.recomputed do
    let needed := (Array.range s.size).any fun v => visible v && (v = c || depends[v]![c]!)
    if !needed then out := s!"computed but not needed: cell {c}" :: out
    if let some (some j) := last[c]? then
      let changed := (s.inputs c).any fun d =>
        (history.extract (j + 1) history.size).any fun h => h[d]? ≠ history[j]![d]?
      if !changed then out := s!"computed again for nothing: cell {c}" :: out
  return out

/-- One random sheet and a series of updates. Returns the problems found, how many cells were
computed and how many there were. -/
def one (E : Engine) (seed : Nat) : List String × Nat × Nat := Id.run do
  let mut rng : UInt64 := .ofNat (seed * 7919 + 1)
  let (n, r) := (below 24).run rng
  let (s0, r) := (sheet (n + 1)).run r
  rng := r
  let good := valid s0
  match Session.start E s0 with
  | none => return (if good then ["refused a valid sheet"] else [], 0, 0)
  | some x0 =>
    if !good then return (["loaded an invalid sheet"], 0, 0)
    let depends := dependsOn s0
    let mut s := s0
    let mut x := x0
    let mut history := #[s.scratch]
    let mut last : Array (Option Nat) := .replicate s.size none
    let mut computed := 0
    for k in [0:12] do
      let bad := problems E s depends x history last
      if !bad.isEmpty then return (bad.map (s!"update {k}: " ++ ·), computed, k * s.size)
      computed := computed + x.recomputed.length
      for c in x.recomputed do last := last.setIfInBounds c (some k)
      let (es, r) := (edits s.size).run rng
      rng := r
      s := es.foldl Sheet.edit s
      x := x.update es
      history := history.push s.scratch
    return ([], computed, 12 * s.size)

/-- Runs seeds `lo` to `hi`. Returns the first failure and some totals. -/
def runSeeds (E : Engine) (lo hi : Nat) : Option (Nat × List String) × Nat × Nat := Id.run do
  let mut computed := 0
  let mut total := 0
  for seed in [lo:hi] do
    let (bad, c, t) := one E seed
    if !bad.isEmpty then return (some (seed, bad), computed, total)
    computed := computed + c
    total := total + t
  return (none, computed, total)

/-- Runs `count` random sheets on several threads and prints the result. -/
def main (E : Engine) (args : List String) : IO UInt32 := do
  let count := (args[0]?.bind String.toNat?).getD 20000
  let base := (args[1]?.bind String.toNat?).getD 0
  let parts := 8
  let tasks := (List.range parts).map fun i =>
    Task.spawn fun _ => runSeeds E (base + count * i / parts) (base + count * (i + 1) / parts)
  let mut computed := 0
  let mut total := 0
  for t in tasks do
    let (bad, c, n) := t.get
    computed := computed + c
    total := total + n
    if let some (seed, problems) := bad then
      IO.println s!"FUZZ: FAILED at seed {seed}: {"; ".intercalate (problems.take 3)}"
      return 1
  IO.println s!"FUZZ: ok. {count} random sheets, 12 rounds each. Computed {computed} cells out of {total}."
  return 0

end Sheet.Fuzz
