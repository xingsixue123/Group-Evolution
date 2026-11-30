/-
Trusted checker (run by the validator in a read-only, offline container).

usage: lake env lean --run /check/TrustedCheck.lean --replay <Module>
       lake env lean --run /check/TrustedCheck.lean --decls <Module>... -- <decl>...

1. Kernel replay: for every listed module of the worker's library, the module's constants are re-checked by the
   kernel on top of the environment of its imports (`Lean.Kernel.Environment.replay`, as lean4checker does). This
   catches "environment hacking": constants added without kernel checking, forged .olean files.
2. Axioms: computed here by walking the constants each claimed declaration depends on (types, values, constructors,
   recursor rules). It deliberately does NOT use `#print axioms` / `collectAxioms`: those read a per-module cache that
   is stored in the .olean files, which the worker's build-time code can write.
3. Statements: pretty-printed from an environment imported without environment extensions, so the worker's
   notations and delaborators are not in effect.

Output: one JSON object per line ({"replay": …} per module, {"decl": …} per declaration), then {"done": true}.
Nothing from the worker's code runs here: importing an .olean does not execute it.
-/
import Lean
open Lean

def jsonLine (j : Json) : IO Unit := do
  IO.println j.compress
  (← IO.getStdout).flush

unsafe def replayModule (module : Name) : IO (Except String Nat) := do
  try
    let mFile ← findOLean module
    unless (← mFile.pathExists) do
      return .error s!"no .olean for {module}"
    let mut fnames := #[mFile]
    let sFile := OLeanLevel.server.adjustFileName mFile
    if (← sFile.pathExists) then
      fnames := fnames.push sFile
      let pFile := OLeanLevel.private.adjustFileName mFile
      if (← pFile.pathExists) then
        fnames := fnames.push pFile
    let parts ← readModuleDataParts fnames
    if h : parts.size = 0 then return .error "failed to read module data" else
    let (mod, _) := parts[0]
    let (_, s) ← importModulesCore mod.imports |>.run
    let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
    let mut newConstants : Std.HashMap Name ConstantInfo := {}
    let last := parts[parts.size - 1].1
    for name in last.constNames, ci in last.constants do
      newConstants := newConstants.insert name ci
    let _ ← Lean.Kernel.Environment.replay newConstants env.toKernelEnv
    return .ok newConstants.size
  catch e =>
    return .error (toString e)

/-- The constants a constant refers to: its type, its value (opaque values too), the constructors of an inductive
type and the right-hand sides of a recursor's rules. -/
def depsOf (ci : ConstantInfo) : List Name :=
  let fromType := ci.type.getUsedConstants.toList
  let fromValue := match ci.value? (allowOpaque := true) with
    | some v => v.getUsedConstants.toList
    | none => []
  let extra := match ci with
    | .inductInfo v => v.ctors
    | .recInfo v => (v.rules.map (·.rhs.getUsedConstants.toList)).flatten
    | _ => []
  fromType ++ fromValue ++ extra

/-- All axioms `n` depends on, found by walking `depsOf` transitively. -/
def axiomsOf (env : Environment) (n : Name) : Array Name := Id.run do
  let mut todo : Array Name := #[n]
  let mut seen : NameSet := {}
  let mut acc : Array Name := #[]
  while h : todo.size > 0 do
    let c := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      if ci matches .axiomInfo _ then acc := acc.push c
      for d in depsOf ci do
        unless seen.contains d do todo := todo.push d
  return acc

/-- usage:
  `--replay <Module>`: kernel re-check of one module's constants (one process per module, so memory is
  released between modules);
  `--decls <Module>... -- <decl>...`: statements and axioms of the declarations. -/
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | ["--replay", m] =>
    match ← replayModule m.toName with
    | .ok k => jsonLine <| Json.mkObj [("replay", m), ("ok", true), ("constants", k)]
    | .error e => jsonLine <| Json.mkObj [("replay", m), ("ok", false), ("error", Json.str (String.ofList (e.toList.take 2000)))]
    return 0
  | "--decls" :: rest =>
    let (mods, rest) := rest.span (· != "--")
    let decls := rest.drop 1
    let imports := mods.toArray.map fun m => ({ module := m.toName } : Import)
    let env ← importModules imports {} (loadExts := false)
    for d in decls do
      let n := d.toName
      match env.find? n with
      | none => jsonLine <| Json.mkObj [("decl", d), ("present", false)]
      | some ci =>
        let stmt ← try
            let (fmt, _) ← (Meta.MetaM.run' (PrettyPrinter.ppExpr ci.type)).toIO
              { fileName := "", fileMap := default } { env }
            pure (toString fmt)
          catch _ => pure (toString ci.type)
        let kind := match ci with
          | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
          | _ => "other"
        let axs := (axiomsOf env n).map toString
        let modName := match env.getModuleIdxFor? n with
          | some idx => toString (env.header.moduleNames[idx.toNat]?.getD .anonymous)
          | none => ""
        jsonLine <| Json.mkObj [("decl", d), ("present", true), ("kind", kind), ("statement", stmt),
          ("axioms", toJson axs), ("module", modName)]
    jsonLine <| Json.mkObj [("done", true)]
    return 0
  | _ =>
    IO.eprintln "usage: --replay <Module> | --decls <Module>... -- <decl>..."
    return 2
