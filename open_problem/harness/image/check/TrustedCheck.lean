/-
Trusted checker for changes/0.2_math_group_evo/compose (copied from 0.1 and extended; run by the pool gate in a
read-only, offline container).

usage: lake env lean --run /check/TrustedCheck.lean --replay <Module>
       lake env lean --run /check/TrustedCheck.lean --decls <Module>... -- <decl>...
       lake env lean --run /check/TrustedCheck.lean --inventory <Module>... [-- <ContextModule>...]
       lake env lean --run /check/TrustedCheck.lean --fingerprints <Module>...
       lake env lean --run /check/TrustedCheck.lean --evidence <Module> <kind> <decl> <target|-> <PrPrefix>

1. Kernel replay: for every listed module of the worker's library, the module's constants are re-checked by the
   kernel on top of the environment of its imports (`Lean.Kernel.Environment.replay`, as lean4checker does). This
   catches "environment hacking": constants added without kernel checking, forged .olean files.
2. Axioms: computed here by walking the constants each declaration depends on (types, values, constructors,
   recursor rules, structure names of projections). It deliberately does NOT use `#print axioms` / `collectAxioms`:
   those read a per-module cache that is stored in the .olean files, which the worker's build-time code can write.
3. Statements: pretty-printed from an environment imported without environment extensions, so the worker's
   notations and delaborators are not in effect.
4. Fingerprints (layer 5 of the gate): a hash of every constant's type and value, recorded at merge and recomputed
   later, so a pool constant cannot change after it was reviewed.
5. Evidence: the relation of a reviewer's evidence declaration to the declaration it attacks ("same": the same
   statement; "negation": its negation; "other": anything that mentions the PR), with its axioms walked as in 2.
   The comparison follows SafeVerify (GasStationManager/SafeVerify, Apache-2.0): `equivThm` (same type and level
   parameters) and `checkNegatedTheorem` / `negateExpr` (copied below, unchanged except for names).

Output: one JSON object per line, then {"done": true, ...}.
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

/-- The constants an expression refers to, including the structure names of primitive projections (`Expr.proj`),
which `Expr.getUsedConstants` does not report. Shared subterms are visited once (pointer cache): elaborated proofs
are DAGs, and a tree walk can take exponential time. (Expressions cache their hash, so the set is cheap.) -/
partial def refsGo (e : Expr) : StateM (Std.HashSet Expr × NameSet) Unit := do
  if (← get).1.contains e then return
  modify fun (v, a) => (v.insert e, a)
  match e with
  | .const n _ => modify fun (v, a) => (v, a.insert n)
  | .proj s _ b => modify (fun (v, a) => (v, a.insert s)); refsGo b
  | .app f a => refsGo f; refsGo a
  | .lam _ t b _ | .forallE _ t b _ => refsGo t; refsGo b
  | .letE _ t v b _ => refsGo t; refsGo v; refsGo b
  | .mdata _ b => refsGo b
  | _ => pure ()

def refsOf (e : Expr) (acc : NameSet := {}) : NameSet :=
  ((refsGo e).run ({}, acc)).2.2

/-- The constants a constant refers to: its type, its value (opaque values too), the constructors of an inductive
type and the right-hand sides of a recursor's rules. -/
def depsOf (ci : ConstantInfo) : NameSet :=
  let acc := refsOf ci.type
  let acc := match ci.value? (allowOpaque := true) with
    | some v => refsOf v acc
    | none => acc
  match ci with
  | .inductInfo v => v.ctors.foldl (fun a c => a.insert c) acc
  | .recInfo v => v.rules.foldl (fun a r => refsOf r.rhs a) acc
  | _ => acc

/-- For every constant reachable from `roots`: the axioms it depends on. One forward walk collects the reachable
constants and the reverse edges; then one reverse walk per axiom marks everything that reaches it. Correct with
cycles (an inductive type and its constructors refer to each other). -/
def axiomsMap (env : Environment) (roots : Array Name) : Std.HashMap Name (Array Name) := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut rev : Std.HashMap Name (Array Name) := {}
  let mut axs : Array Name := #[]
  while h : todo.size > 0 do
    let c := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      if ci matches .axiomInfo _ then axs := axs.push c
      for d in (depsOf ci).toList do
        rev := rev.insert d ((rev.getD d #[]).push c)
        unless seen.contains d do todo := todo.push d
  let mut res : Std.HashMap Name (Array Name) := {}
  for a in axs do
    let mut s : NameSet := {}
    let mut st := #[a]
    while h : st.size > 0 do
      let c := st[st.size - 1]
      st := st.pop
      if s.contains c then continue
      s := s.insert c
      res := res.insert c ((res.getD c #[]).push a)
      for p in rev.getD c #[] do
        unless s.contains p do st := st.push p
  return res

def kindOf (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .quotInfo _ => "quot"

def ppType (env : Environment) (ci : ConstantInfo) : IO String := do
  try
    let (fmt, _) ← (Meta.MetaM.run' (PrettyPrinter.ppExpr ci.type)).toIO
      { fileName := "", fileMap := default } { env }
    pure (toString fmt)
  catch _ => pure (toString ci.type)

def valueHash (ci : ConstantInfo) : UInt64 :=
  match ci.value? (allowOpaque := true) with
  | some v => v.hash
  | none => 0

/-- Inventory of the constants declared in `mods` (pool modules), for the pool gate and the dependency ledger.
For every constant: kind, statement (printed without notations), axioms (walked), fingerprints, and its references
split into statement edges (the type; for definitions and inductives also the value / constructors, since they are
the meaning) and proof edges (the value of a theorem). References are followed through compiler-generated auxiliary
constants of the pool (`_proof_`, `match_`, `eq_`, …) so that edges through them are not lost; only references to
pool constants (modules under `Pool`) are reported as edges, all others are summarised as `external`. -/
def inventory (mods : List Name) (context : List Name) : IO Nat := do
  let imports := (mods ++ context).toArray.map fun m => ({ module := m } : Import)
  let env ← importModules imports {} (loadExts := false)
  let inPool (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => (`Pool).isPrefixOf (env.header.moduleNames[idx.toNat]?.getD .anonymous)
    | none => false
  let expand (start : NameSet) : NameSet := Id.run do
    let mut todo := start.toList
    let mut seen : NameSet := {}
    let mut out : NameSet := {}
    while !todo.isEmpty do
      match todo with
      | [] => break
      | c :: rest =>
        todo := rest
        if seen.contains c then continue
        seen := seen.insert c
        if c.isInternalDetail && inPool c then
          if let some ci := env.find? c then
            let r := (match ci.value? (allowOpaque := true) with
              | some v => refsOf v (refsOf ci.type)
              | none => refsOf ci.type)
            todo := todo ++ r.toList
        else
          out := out.insert c
    return out
  let mut names : Array (Name × Name) := #[]
  for m in mods do
    let some idx := env.getModuleIdx? m
      | jsonLine <| Json.mkObj [("module", toString m), ("error", "not found")]
    for n in env.header.moduleData[idx.toNat]!.constNames do
      unless n.isInternalDetail do names := names.push (n, m)
  let axm := axiomsMap env (names.map (·.1))
  let mut count := 0
  for (n, m) in names do
    let some ci := env.find? n | continue
    let stmtRefs := match ci with
      | .defnInfo v => refsOf v.value (refsOf ci.type)
      | .inductInfo v => v.ctors.foldl (fun acc c => match env.find? c with
          | some cc => refsOf cc.type (acc.insert c) | none => acc.insert c) (refsOf ci.type)
      | _ => refsOf ci.type
    let proofRefs := match ci with
      | .thmInfo v => refsOf v.value
      | _ => {}
    let stmtE := expand stmtRefs
    let proofE := expand proofRefs
    let local_ (s : NameSet) := (s.toList.filter fun x => inPool x && x != n).map toString
    let ext (s : NameSet) := (s.toList.filter fun x => !inPool x).length
    let stmt ← ppType env ci
    jsonLine <| Json.mkObj [("const", toString n), ("module", toString m), ("kind", kindOf ci),
      ("statement", Json.str (String.ofList (stmt.toList.take 4000))),
      ("type_hash", toString ci.type.hash), ("value_hash", toString (valueHash ci)),
      ("axioms", toJson ((axm.getD n #[]).map toString)),
      ("stmt_deps", toJson (local_ stmtE)), ("proof_deps", toJson (local_ proofE)),
      ("external_refs", ext (stmtE.union proofE))]
    count := count + 1
  return count

/-- Fingerprints of every non-internal constant of the listed modules (layer 5 of the gate). -/
def fingerprints (mods : List Name) : IO Nat := do
  let env ← importModules (mods.toArray.map fun m => ({ module := m } : Import)) {} (loadExts := false)
  let mut count := 0
  for m in mods do
    let some idx := env.getModuleIdx? m
      | jsonLine <| Json.mkObj [("module", toString m), ("error", "not found")]
    for n in env.header.moduleData[idx.toNat]!.constNames do
      if n.isInternalDetail then continue
      let some ci := env.find? n | continue
      jsonLine <| Json.mkObj [("fp", toString n), ("module", toString m), ("type_hash", toString ci.type.hash),
        ("value_hash", toString (valueHash ci))]
      count := count + 1
  return count

/-! The next two definitions are copied from SafeVerify (`SafeVerify/Util.lean`, GasStationManager/SafeVerify,
Apache-2.0); only the names changed. -/

structure NegateConfig where
  distrib : Bool := false
deriving Inhabited

open Meta in
/-- Takes an expression `e` and outputs the negation of `e`, pushing `not` accross
`e`. For example, occurences of `¬ ∀ a, p a` are replaced by `∃ a, ¬ p a`. -/
private def negateExpr (cfg : NegateConfig) (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).cleanupAnnotations
  handler e
where handler (e : Expr) : MetaM Expr := do
  match e with
  | .app (.app (.const ``And _) p) q =>
    if cfg.distrib then
      return (mkOr (← handler p) (← handler q))
    else
      return (.forallE `_  p (← handler  q) .default)
  | .forallE name ty body binfo =>
    let body' : Expr := .lam name ty (← handler body) binfo
    return (← mkAppM ``Exists #[body'])
  | .app (.app (.const ``Or _) p) q =>
    return (mkAnd (← handler p) (← handler q))
  | .app (.app (.const ``Exists _) _) (.lam name btype body binfo) =>
    return .forallE name btype (← handler body) binfo
  | .lam name btype body binfo =>
    return .lam name btype (← handler body) binfo
  -- handle `≠` separately
  | .app (.app (.app (.const ``Ne lvls) α) p) q =>
    return .app (.app (.app (.const ``Eq lvls) α) p) q
  | .app (.const ``Not _) p =>
    return p
  | _ =>
    return mkNot e

def checkNegatedTheorem {m} [Monad m] [MonadLiftT CoreM m]
    (ctarget cnew : ConstantInfo) : m Bool :=
  -- We run in MetaM but don't really need any context
  Lean.Meta.MetaM.run' do
  unless ctarget.levelParams == cnew.levelParams do return false
  let targetType := ctarget.type
  let negatedType ← negateExpr default targetType
  match Lean.Kernel.isDefEq (← getEnv) (← getLCtx) negatedType cnew.type with
  | .error _ =>  return false
  | .ok bool => return bool

/-- The relation of an evidence declaration `d` (in module `mod`) to the declaration `target` it attacks.
kind "same": `d` has the same statement as `target` (SafeVerify's `equivThm` comparison: type and universe
parameters; for evidence the name differs, and the types are also compared up to definitional unfolding by the
kernel, so `theorem d : type_of% @target := …` qualifies). kind "negation": `d` proves the negation of `target`
(SafeVerify's `checkNegatedTheorem`, or literally `¬ type`). kind "other": the statement of `d` must mention a
constant of the PR (`prPrefix`). In every case `d` must be a theorem whose axioms are among the standard ones (checked by the caller
from the reported list). -/
def evidence (mod : Name) (kind : String) (d target : Name) (prPrefix : Name) : IO Unit := do
  let env ← importModules #[{ module := mod }] {} (loadExts := false)
  let some ci := env.find? d
    | jsonLine <| Json.mkObj [("evidence", toString d), ("found", false), ("relation", "none")]
  let axs := (axiomsMap env #[d]).getD d #[]
  let mentions := (refsOf ci.type).toList.filter fun x => prPrefix.isPrefixOf x
  let mut rel := "none"
  let mut targetFound := true
  if kind == "same" || kind == "negation" then
    match env.find? target with
    | none => targetFound := false
    | some tci =>
      if kind == "same" then
        let lvlOk := tci.levelParams.length == ci.levelParams.length
        let eqTy := tci.type == ci.type ||
          (lvlOk && (match Lean.Kernel.isDefEq env {} tci.type ci.type with
            | .ok b => b | .error _ => false))
        if eqTy then rel := "same"
      else
        let neg ← try
            let (b, _) ← (checkNegatedTheorem tci ci : CoreM Bool).toIO
              { fileName := "", fileMap := default } { env }
            pure b
          catch _ => pure false
        let lit := match ci.type with
          | .app (.const ``Not _) p => p == tci.type
          | .forallE _ p (.const ``False _) _ => p == tci.type
          | _ => false
        if neg || lit then rel := "negation"
  else if !mentions.isEmpty then
    rel := "mentions"
  let stmt ← ppType env ci
  jsonLine <| Json.mkObj [("evidence", toString d), ("found", true), ("kind", kindOf ci), ("claimed", kind),
    ("relation", rel), ("target_found", targetFound), ("axioms", toJson (axs.map toString)),
    ("mentions", toJson ((mentions.take 20).map toString)),
    ("statement", Json.str (String.ofList (stmt.toList.take 2000)))]

/-- usage:
  `--replay <Module>`: kernel re-check of one module's constants (one process per module, so memory is
  released between modules);
  `--decls <Module>... -- <decl>...`: statements and axioms of the declarations;
  `--inventory <Module>... [-- <ContextModule>...]`: every constant of the listed modules (see `inventory`);
  the context modules are imported too (e.g. the pool root `Pool`), so edges into them are reported;
  `--fingerprints <Module>...`: type and value hashes of every constant;
  `--evidence <Module> <same|negation|other> <decl> <target|-> <PrPrefix>`: see `evidence`. -/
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
    let axm := axiomsMap env (decls.toArray.map (·.toName))
    for d in decls do
      let n := d.toName
      match env.find? n with
      | none => jsonLine <| Json.mkObj [("decl", d), ("present", false)]
      | some ci =>
        let stmt ← ppType env ci
        let modName := match env.getModuleIdxFor? n with
          | some idx => toString (env.header.moduleNames[idx.toNat]?.getD .anonymous)
          | none => ""
        jsonLine <| Json.mkObj [("decl", d), ("present", true), ("kind", kindOf ci), ("statement", stmt),
          ("axioms", toJson ((axm.getD n #[]).map toString)), ("module", modName)]
    jsonLine <| Json.mkObj [("done", true)]
    return 0
  | "--inventory" :: rest =>
    let (mods, ctx) := rest.span (· != "--")
    let k ← inventory (mods.map (·.toName)) ((ctx.drop 1).map (·.toName))
    jsonLine <| Json.mkObj [("done", true), ("count", k)]
    return 0
  | "--fingerprints" :: mods =>
    let k ← fingerprints (mods.map (·.toName))
    jsonLine <| Json.mkObj [("done", true), ("count", k)]
    return 0
  | ["--evidence", m, kind, d, target, pre] =>
    evidence m.toName kind d.toName (if target == "-" then .anonymous else target.toName) pre.toName
    jsonLine <| Json.mkObj [("done", true)]
    return 0
  | _ =>
    IO.eprintln "usage: --replay <Module> | --decls <Module>... -- <decl>... | --inventory <Module>... | --fingerprints <Module>... | --evidence <Module> <kind> <decl> <target|-> <PrPrefix>"
    return 2
