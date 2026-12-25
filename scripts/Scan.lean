import Lean

/-!
Reads the engine and proof files with Lean's own parser, before anything in them is run, and refuses
whatever is not on a short list. Allowed are definitions, theorems and the like, a few harmless
attributes, and two limits for slow proofs. So there is no `axiom`, no `macro`, no `#eval`, no
`@[extern]`, and no trick with a name nobody thought to ban.

Usage: lean --run scripts/Scan.lean FILE...
-/
open Lean Parser

def allowedCommands : List Name :=
  [``Command.declaration, ``Command.namespace, ``Command.section, ``Command.end, ``Command.variable,
   ``Command.open, ``Command.in, ``Command.mutual, ``Command.moduleDoc, ``Command.universe, ``Command.include,
   ``Command.set_option, ``Command.eoi]

def allowedDeclarations : List Name :=
  [``Command.definition, ``Command.theorem, ``Command.abbrev, ``Command.structure, ``Command.inductive,
   ``Command.instance, ``Command.example]

/-- `unsafe`, `partial` and `opaque` are left out on purpose. -/
def allowedModifiers : List Name :=
  [``Command.docComment, ``Command.private, ``Command.protected, ``Command.public, ``Command.noncomputable]

def allowedAttributes : List String :=
  ["simp", "ext", "inline", "noinline", "always_inline", "macro_inline", "specialize", "nospecialize",
   "reducible", "irreducible", "elab_as_elim", "grind", "local simp", "scoped simp"]

def allowedOptions : List Name := [`maxHeartbeats, `maxRecDepth]

/-- Terms and tactics that run code while Lean is checking, or leave a hole in a proof. The later
steps would catch the holes too. -/
def bannedWords : List String :=
  ["sorry", "admit", "native_decide", "bv_decide", "bv_check", "run_tac", "by_elab", "elab_term", "run_cmd", "run_elab",
   "run_meta", "unsafe", "partial", "opaque", "axiom", "extern", "implemented_by", "csimp", "export",
   "builtin_init", "sorryAx", "ofReduceBool", "ofReduceNat", "trustCompiler", "lcProof", "dbg_trace", "include_str",
   "unsafeCast", "unsafeIO", "unsafeBaseIO", "unsafeEIO", "ptrAddrUnsafe", "skipKernelTC", "decide_native", "+native"]

partial def nodes (s : Syntax) : Array Syntax := s.getArgs.foldl (fun a t => a ++ nodes t) #[s]

def words (s : Syntax) : Array String := (nodes s).foldl (init := #[]) fun a t => match t with
  | .atom _ w => a.push w
  | .ident _ _ n _ => a ++ n.componentsRev.toArray.map (·.toString (escape := false))
  | _ => a

def text (s : Syntax) : String :=
  " ".intercalate ((words s).toList)

def checkCommand (cmd : Syntax) : Array String := Id.run do
  let mut bad := #[]
  unless allowedCommands.contains cmd.getKind do bad := bad.push s!"this kind of command is not allowed: {cmd.getKind}"
  for n in nodes cmd do
    let k := n.getKind
    if k == ``Command.declaration then
      unless allowedDeclarations.contains n[1].getKind do
        bad := bad.push s!"this kind of declaration is not allowed: {n[1].getKind}"
    if k == ``Command.declModifiers then
      for m in n.getArgs do for m in m.getArgs do
        unless m.getKind == ``Term.attributes || allowedModifiers.contains m.getKind do
          bad := bad.push s!"this modifier is not allowed: {text m}"
    if k == ``Term.attrInstance then
      let name := (text n).splitOn " " |>.filter (· ≠ "") |>.head?.getD ""
      unless allowedAttributes.contains name || allowedAttributes.contains (text n) do
        bad := bad.push s!"this attribute is not allowed: {text n}"
    if k == ``Command.set_option || k == ``Term.set_option || k == ``Tactic.set_option then
      unless allowedOptions.contains n[1].getId do bad := bad.push s!"this option is not allowed: {n[1].getId}"
    if (toString k).splitOn "native" |>.length |> (· > 1) then bad := bad.push s!"not allowed: {text n}"
    -- `deriving` runs Lean's own code only, but keep to the usual ones
    if k == ``Command.optDeriving || k == ``Command.deriving then
      for w in words n do
        unless ["deriving", ",", "Repr", "DecidableEq", "BEq", "Inhabited"].contains w do
          bad := bad.push s!"can't derive {w}"
  for w in words cmd do
    if bannedWords.contains w then bad := bad.push s!"not allowed: {w}"
  return bad

def checkFile (env : Environment) (path : System.FilePath) : IO (Array String) := do
  let input := mkInputContext (← IO.FS.readFile path) path.toString
  let mut bad := #[]
  let (header, state, msgs) ← parseHeader input
  -- only `import Sheet.…`, with none of the words that may come before it
  for w in words header do
    unless w == "import" || w == "Sheet" || w.all (fun c => c.isAlphanum || c == '_') && !["module", "prelude", "public", "meta", "all", "Lean", "Std", "Lake", "Init"].contains w do
      bad := bad.push s!"{path}: not allowed in the imports: {w}"
  for n in nodes header do
    if n.getKind == ``Module.import then
      for i in nodes n do
        if i.isIdent && !(`Sheet).isPrefixOf i.getId then bad := bad.push s!"{path}: this import is not allowed: {i.getId}"
  let mut state := state
  let mut msgs := msgs
  let mut count := 0
  -- the namespaces and sections we are in, `true` for `namespace Sheet.Impl`
  let mut inside : List Bool := []
  repeat
    let (cmd, state', msgs') := parseCommand input { env, options := {} } state msgs
    state := state'; msgs := msgs'
    count := count + 1
    let line := (cmd.getPos?.map (input.fileMap.toPosition · |>.line)).getD 0
    bad := bad ++ (checkCommand cmd).map (s!"{path}:{line}: {·}")
    let mut outside := false
    if cmd.getKind == ``Command.namespace then
      inside := (cmd[1].getId == `Sheet.Impl && inside.isEmpty) :: inside
    else if cmd.getKind == ``Command.section then inside := false :: inside
    else if cmd.getKind == ``Command.end then inside := inside.drop 1
    else if cmd.getKind != ``Command.moduleDoc && cmd.getKind != ``Command.eoi then outside := inside.getLast? != some true
    if outside || (words cmd).contains "_root_" then
      bad := bad.push s!"{path}:{line}: everything has to be inside `namespace Sheet.Impl`"
    if isTerminalCommand cmd then break
  -- a file that this parser can't read is not checked, so it is refused
  for m in msgs.toList do bad := bad.push s!"{path}: can't parse: {← m.toString}"
  if count ≤ 1 then bad := bad.push s!"{path}: empty"
  return bad

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  if args.isEmpty then IO.println "scan: no files"; return 1
  let bad := (← args.toArray.mapM fun a => checkFile env (System.FilePath.mk a)).flatten
  for b in bad do IO.println s!"scan: {b}"
  if bad.isEmpty then IO.println s!"scan: {args.length} files, nothing unusual"
  return if bad.isEmpty then 0 else 1
