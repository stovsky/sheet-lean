import Sheet.Verified

/-!
# The race

The opponent for the engine, and a big sheet to race on. Used by the benchmarks and by the page.
-/
namespace Sheet.Race

/-- Compute every formula once, in order, with no bookkeeping. This is the fastest way to recompute
everything, and it uses the same formula evaluator as the engine. It needs each cell to come after
its inputs, which is true of the sheets it is used on. -/
def fullPass (s : Sheet) : Array Value := Id.run do
  let mut v : Array Value := .emptyWithCapacity s.size
  for c in [0:s.size] do
    v := v.push (s.compute c fun d => v.getD d default)
  return v

def typed (n : Int) (visible := true) : Entry Value Formula := { content := .typed (.num n), visible }
def formula (f : Formula) (visible := true) : Entry Value Formula := { content := .formula f, visible }

/-- Orders in groups of 100. Cell 0 is a tax rate. Each order has a price, a quantity and a total
that uses the rate. Then come one subtotal per group and a grand total. -/
def orders (groups : Nat) : Sheet :=
  let rows := 100 * groups
  let lines := Array.ofFn (n := 3 * rows) fun i => match i.val % 3 with
    | 0 => typed (i.val % 90 + 10)
    | 1 => typed (i.val % 7 + 1)
    | _ => formula (.op .div (.op .mul (.op .mul (.cell (i.val - 1)) (.cell i.val)) (.cell 0)) (.num 100))
  let subtotals := Array.ofFn (n := groups) fun g =>
    formula (.across .add (300 * g.val + 3) ((List.range 99).map fun i => 300 * g.val + 3 * i + 6))
  let total := formula (.across .add (3 * rows + 1) ((List.range (groups - 1)).map fun g => 3 * rows + 2 + g))
  #[typed 120] ++ lines ++ subtotals ++ #[total]

/-- The cell with the quantity of order `i`. -/
def quantity (i : Nat) : Cell := 3 * i + 2

structure Lane where
  session : Session verified.engine
  sheet : Sheet
  groups : Nat
  laps : Nat

def start (groups : Nat) : Option Lane :=
  let sheet := orders groups
  (Session.start verified.engine sheet).map fun session => { session, sheet, groups, laps := 0 }

/-- `times` updates, each changing the quantity of one order. -/
def oneOrder (times : Nat) (x : Lane) : Lane :=
  times.fold (init := x) fun _ _ x =>
    { x with
      session := x.session.update [.set (quantity (x.laps * 7919 % (100 * x.groups))) (.num (x.laps % 50 + 10))]
      laps := x.laps + 1 }

/-- `times` updates, each changing the tax rate that every order uses. -/
def rate (times : Nat) (x : Lane) : Lane :=
  times.fold (init := x) fun _ _ x =>
    { x with session := x.session.update [.set 0 (.num (x.laps % 60 + 101))], laps := x.laps + 1 }

end Sheet.Race
