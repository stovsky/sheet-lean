import Sheet
import App
import Lean

/-!
Looks at every definition and theorem after Lean has checked them, and reports anything that would
weaken what we claim. Run through `scripts/check.sh`.
-/
open Lean

/-- The ordinary axioms of Lean mathematics. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The files that may be changed without review. -/
def isEngineModule (m : Name) : Bool := m == `Sheet.Engine || (`Sheet.Proofs).isPrefixOf m

/-- Code written by Lean itself for every project: `f._unsafe_rec`, the compiler's copy of an
ordinary recursive `f`, and `T.ctorIdx._impl` for an inductive type `T`. -/
def isGenerated (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p "_unsafe_rec" => env.contains p
  | .str p "_impl" => match p with
    | .str t "ctorIdx" => (env.find? t).any (· matches .inductInfo _)
    | _ => false
  | _ => false

run_cmd
  let env ← getEnv
  let mut problems : Array String := #[]
  let mut count := 0
  let ours := (env.header.moduleNames.zip env.header.moduleData).filter fun (m, _) =>
    (`Sheet).isPrefixOf m || (`App).isPrefixOf m
  for (mod, name) in ours.flatMap fun (m, data) => data.constNames.map (m, ·) do
    let some info := env.find? name | problems := problems.push s!"missing: {name}"; continue
    count := count + 1
    if info matches .axiomInfo _ then problems := problems.push s!"axiom: {name} (in {mod})"
    for ax in ← Elab.Command.liftCoreM (collectAxioms name) do
      unless standardAxioms.contains ax do problems := problems.push s!"{name} rests on {ax}"
    let user := (privateToUserName? name).getD name
    -- a name outside `Sheet.Impl` could take the place of something the app or the tests use
    -- (Lean adds helper lemmas elsewhere, but those have no place in the source)
    if isEngineModule mod && !(`Sheet.Impl).isPrefixOf user && (← findDeclarationRanges? name).isSome then
      problems := problems.push s!"outside the namespace Sheet.Impl: {user} (in {mod})"
    -- ways for compiled code to differ from what the theorems talk about
    if isGenerated env name then continue
    if info.isUnsafe then problems := problems.push s!"unsafe: {name}"
    if info.isPartial || (info matches .opaqueInfo _) then problems := problems.push s!"partial or opaque: {name}"
    if isExtern env name then problems := problems.push s!"extern: {name}"
    if (Compiler.getImplementedBy? env name).any fun n => !isGenerated env n then
      problems := problems.push s!"implemented_by: {name}"
    if (getExportNameFor? env name).isSome && mod != `App.Wasm then problems := problems.push s!"export: {name}"
    if (getInitFnNameFor? env name).isSome then problems := problems.push s!"init: {name}"
    if Compiler.CSimp.ext.getState env |>.map.contains name then problems := problems.push s!"csimp: {name}"
  -- an instance is used wherever its class is needed, so one in an engine file must be about its own types
  for (name, _) in (Meta.instanceExtension.getState env).instanceNames.toList do
    let some i := env.getModuleIdxFor? name | continue
    if isEngineModule env.header.moduleNames[i.toNat]! then
      let some info := env.find? name | continue
      unless info.type.getForallBody.getUsedConstants.any (`Sheet.Impl).isPrefixOf do
        problems := problems.push s!"instance for a type of someone else: {name}"
  -- the claim is about the engine that the app runs
  let some (.defnInfo v) := env.find? `Sheet.verified | throwError "audit: Sheet.verified is not a definition"
  unless v.type == .const `Sheet.Verified [] do problems := problems.push "Sheet.verified has the wrong type"
  let some (.defnInfo a) := env.find? `Sheet.App | throwError "audit: Sheet.App is missing"
  unless a.value == mkApp (.const `Sheet.Session []) (.app (.const `Sheet.Verified.engine []) (.const `Sheet.verified [])) do
    problems := problems.push "the app does not run Sheet.verified.engine"
  if count < 300 then problems := problems.push s!"looked at only {count} declarations"
  for p in problems do logError s!"audit: {p}"
  if problems.isEmpty then
    logInfo s!"audit: {count} declarations, resting on {(← Elab.Command.liftCoreM (collectAxioms `Sheet.verified)).qsort Name.lt}"
