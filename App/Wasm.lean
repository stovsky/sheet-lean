import App.Protocol
import App.Race

/-!
# Names for the web page to call

`wasm/glue.cpp` keeps the current state and calls these. This is the only file with `@[export]`.
-/
namespace Sheet.Wasm

@[export sheet_load] def load (text : String) : Except String App := App.loadText text
@[export sheet_update] def update (x : App) (text : String) : App := App.updateText x text
@[export sheet_recomputed] def recomputed (x : App) : String := App.recomputedText x
@[export sheet_values] def values (x : App) : String := App.valuesText x

@[export race_start] def raceStart (groups : UInt32) : Option Race.Lane := Race.start groups.toNat
@[export race_order] def raceOrder (x : Race.Lane) (times : UInt32) : Race.Lane := Race.oneOrder times.toNat x
@[export race_rate] def raceRate (x : Race.Lane) (times : UInt32) : Race.Lane := Race.rate times.toNat x
@[export race_cells] def raceCells (x : Race.Lane) : UInt32 := .ofNat x.sheet.size
@[export race_recomputed] def raceRecomputed (x : Race.Lane) : UInt32 := .ofNat x.session.recomputed.length
/-- Returns the number of cells, so that the work can't be skipped. -/
@[export race_full] def raceFull (x : Race.Lane) : UInt32 := .ofNat (Race.fullPass x.sheet).size

end Sheet.Wasm
