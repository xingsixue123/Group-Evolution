import Pool

/-!
# Statement integrity of `Pool.P0294.main` (reverify)

Run with `lake env lean Scratch/AuditUnfold.lean` in a workspace where `Pool` is built.

1. The type of `Pool.P0294.main` is the constant `Pool.P0001.MinimaxPolylogAchievable` (raw `Expr`).
2. `#print` with `pp.all` of every P0001 definition the statement uses.
3. The statement closure: starting from the type of `main`, follow the types of all non-theorem
   constants, the values of definitions, the constructors of inductive types and the inductive
   type of constructors / recursors (never the value of a theorem; theorems reached through proof
   terms inside definitions are recorded as leaves). For every constant: its module of origin.
4. The same statement, with every P0001 definition except the structurally recursive
   `Machine.stateDist` delta-unfolded, printed with `pp.all` and with default notation.
5. Every constant declared in a `Pool` module: kinds, unsafe / partial definitions, axioms, opaque
   constants, names outside the `Pool` namespace, names whose last component looks like a
   statement constant.
6. The union of the axioms reachable from all constants declared in `Pool` modules (one forward
   walk over types and values, proofs included).
-/

open Lean Meta Elab Command

namespace AuditRV.Unfold

/-- Constants occurring in `e`, including the structure names of primitive projections. -/
partial def refsGo (e : Expr) : StateM (Std.HashSet Expr × Std.HashSet Name) Unit := do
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

def refsOf (e : Expr) : List Name := (((refsGo e).run ({}, {})).2.2).toList

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `_this_file

/-- The statement closure of `roots` (see the module doc, item 3). -/
def stmtClosure (env : Environment) (roots : List Name) : Array (Name × String × Name) := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut out : Array (Name × String × Name) := #[]
  let mut todo : Array Name := roots.toArray
  while h : todo.size > 0 do
    let c := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | none => out := out.push (c, "MISSING", .anonymous)
    | some ci =>
      out := out.push (c, kindOf ci, moduleOf env c)
      let nexts : List Name := match ci with
        | .thmInfo _ => if roots.contains c then refsOf ci.type else []
        | .defnInfo v => refsOf ci.type ++ refsOf v.value
        | .opaqueInfo v => refsOf ci.type ++ refsOf v.value
        | .inductInfo v => refsOf ci.type ++ v.ctors ++ v.all
        | .ctorInfo v => refsOf ci.type ++ [v.induct]
        | .recInfo v => refsOf ci.type ++ v.all
        | _ => refsOf ci.type
      for d in nexts do
        unless seen.contains d do todo := todo.push d
  return out

/-- Topmost component of a module name (`Mathlib`, `Init`, `Pool`, ...); for `Pool` modules the
module name itself. -/
def bucket (m : Name) : String :=
  if (`Pool).isPrefixOf m then toString m else
  match m.components with
  | c :: _ => toString c
  | [] => "?"

end AuditRV.Unfold

open AuditRV.Unfold in
-- Item 1: raw type of `main`.
run_cmd do
  let env ← getEnv
  let some ci := env.find? `Pool.P0294.main | throwError "Pool.P0294.main not found"
  logInfo m!"[1] kind {kindOf ci}, module {moduleOf env `Pool.P0294.main}, levelParams {ci.levelParams}"
  logInfo m!"[1] raw type: {toString ci.type}"
  logInfo m!"[1] type == .const Pool.P0001.MinimaxPolylogAchievable [] : {ci.type == .const `Pool.P0001.MinimaxPolylogAchievable []}"
  logInfo m!"[1] module of Pool.P0001.MinimaxPolylogAchievable: {moduleOf env `Pool.P0001.MinimaxPolylogAchievable}"

-- Item 2: the P0001 definitions, every implicit argument, instance and coercion shown.
set_option pp.all true
#print Pool.P0294.main
#print Pool.P0001.MinimaxPolylogAchievable
#print Pool.P0001.Family
#print Pool.P0001.MemoryBound
#print Pool.P0001.RegretBound
#print Pool.P0001.regret
#print Pool.P0001.bestLoss
#print Pool.P0001.cumLoss
#print Pool.P0001.LossSeq
#print Pool.P0001.Machine
#print Pool.P0001.Machine.fintypeState
#print Pool.P0001.Machine.memBits
#print Pool.P0001.Machine.IsHomogeneous
#print Pool.P0001.Machine.expLoss
#print Pool.P0001.Machine.armDist
#print Pool.P0001.Machine.stateDist
set_option pp.all false

-- The recursion of `stateDist` computes what its source says (definitional unfolding).
example {n : ℕ} (M : Pool.P0001.Machine n) (ℓ : Pool.P0001.LossSeq n) :
    M.stateDist ℓ 0 = M.init := rfl
example {n : ℕ} (M : Pool.P0001.Machine n) (ℓ : Pool.P0001.LossSeq n) (t : ℕ) :
    M.stateDist ℓ (t + 1) =
      (M.stateDist ℓ t).bind fun s => (M.act t s).bind fun a => M.next t s a (ℓ t a) := rfl

open AuditRV.Unfold in
-- Item 3: statement closure with modules of origin.
run_cmd do
  let env ← getEnv
  let cl := stmtClosure env [`Pool.P0294.main]
  let mut buckets : Std.HashMap String Nat := {}
  for (_, _, m) in cl do
    buckets := buckets.insert (bucket m) (buckets.getD (bucket m) 0 + 1)
  logInfo m!"[3] statement closure of Pool.P0294.main: {cl.size} constants"
  logInfo m!"[3] by module bucket: {buckets.toList.toArray.qsort (fun a b => a.1 < b.1)}"
  let pool := cl.filter fun (_, _, m) => (`Pool).isPrefixOf m
  logInfo m!"[3] constants from Pool modules ({pool.size}): {pool.toList.map fun (n, k, m) => s!"{n} [{k}] @ {m}"}"
  let bad := pool.filter fun (n, _, m) =>
    !(m == `Pool.P0001.Model || m == `Pool.P0001.Targets || m == `Pool.P0294.Statement) ||
      (m == `Pool.P0294.Statement && n != `Pool.P0294.main)
  logInfo m!"[3] Pool constants outside Pool.P0001.Model / Pool.P0001.Targets (besides main itself): {bad.toList.map (·.1)}"
  let missing := cl.filter fun (_, k, _) => k == "MISSING"
  logInfo m!"[3] missing constants: {missing.toList.map (·.1)}"
  let axs := cl.filter fun (_, k, _) => k == "axiom"
  logInfo m!"[3] axioms in the statement closure: {axs.toList.map (·.1)}"
  let opq := cl.filter fun (_, k, _) => k == "opaque"
  logInfo m!"[3] opaque constants in the statement closure: {opq.toList.map fun (n, _, m) => s!"{n} @ {m}"}"
  let unsafeOrPartial := cl.filter fun (n, _, _) => match env.find? n with
    | some (.defnInfo v) => v.safety != .safe
    | some ci => ci.isUnsafe
    | none => false
  logInfo m!"[3] unsafe/partial constants in the statement closure: {unsafeOrPartial.toList.map (·.1)}"

open AuditRV.Unfold in
-- Item 4: the statement with the P0001 definitions (except `stateDist`) delta-unfolded.
run_cmd do
  let names : List Name := [`Pool.P0001.MinimaxPolylogAchievable, `Pool.P0001.Family,
    `Pool.P0001.MemoryBound, `Pool.P0001.RegretBound, `Pool.P0001.regret, `Pool.P0001.bestLoss,
    `Pool.P0001.cumLoss, `Pool.P0001.LossSeq, `Pool.P0001.Machine.memBits,
    `Pool.P0001.Machine.IsHomogeneous, `Pool.P0001.Machine.expLoss, `Pool.P0001.Machine.armDist]
  let e0 := mkConst `Pool.P0001.MinimaxPolylogAchievable
  let e ← liftCoreM <| Core.transform e0 (post := fun e => do
    match e.getAppFn with
    | .const c lvls =>
      if names.contains c then
        let some ci := (← getEnv).find? c | return .done e
        let some v := ci.value? | return .done e
        return .visit ((v.instantiateLevelParams ci.levelParams lvls).beta e.getAppArgs)
      else return .done e
    | _ => return .done e)
  let e ← liftCoreM <| Core.betaReduce e
  let left := (refsOf e).filter fun n => names.contains n
  logInfo m!"[4] P0001 definitions left after unfolding (should be none): {left}"
  let pool := (refsOf e).filter fun n => (`Pool).isPrefixOf n
  logInfo m!"[4] Pool constants in the unfolded statement: {pool}"
  logInfo m!"[4] unfolded statement (default notation):\n{e}"
  let f ← liftCoreM <| withOptions (fun o => o.setBool `pp.all true) <|
    (PrettyPrinter.ppExpr e).run'
  logInfo m!"[4] unfolded statement (pp.all):\n{f}"

open AuditRV.Unfold in
-- Item 5: every constant declared in a Pool module.
run_cmd do
  let env ← getEnv
  let watch : List String := ["MinimaxPolylogAchievable", "Family", "MemoryBound", "RegretBound", "Machine",
    "memBits", "regret", "bestLoss", "cumLoss", "expLoss", "armDist", "stateDist", "IsHomogeneous", "LossSeq",
    "sqrt", "log", "logb", "card", "PMF", "Real", "main"]
  let mut total : Nat := 0
  let mut nmods : Nat := 0
  let mut kinds : Std.HashMap String Nat := {}
  let mut odd : Array String := #[]
  let mut internalOdd : Std.HashMap String Nat := {}
  let mut outside : Array String := #[]
  let mut watched : Array String := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless (`Pool).isPrefixOf m do continue
    nmods := nmods + 1
    for n in env.header.moduleData[i]!.constNames do
      total := total + 1
      let some ci := env.find? n | odd := odd.push s!"{n}: not found"; continue
      kinds := kinds.insert (kindOf ci) (kinds.getD (kindOf ci) 0 + 1)
      let flag : Option String := match ci with
        | .axiomInfo _ => some "AXIOM"
        | .opaqueInfo _ => some "opaque"
        | .quotInfo _ => some "quot"
        | .defnInfo v => if v.safety != .safe then some s!"{repr v.safety} def" else none
        | _ => if ci.isUnsafe then some "unsafe" else none
      if let some fl := flag then
        if n.isInternal then
          let key := s!"{fl} (internal, last component {n.components.getLast?.getD .anonymous})"
          internalOdd := internalOdd.insert key (internalOdd.getD key 0 + 1)
        else odd := odd.push s!"{n}: {fl} in {m}"
      let root := n.components.head?.getD .anonymous
      unless root == `Pool || n.isInternal do outside := outside.push s!"{n} @ {m}"
      if let .str _ s := n then
        if watch.contains s then watched := watched.push s!"{n} [{kindOf ci}] @ {m}"
  logInfo m!"[5] Pool modules in the environment: {nmods}; constants declared in them: {total}"
  logInfo m!"[5] kinds: {kinds.toList.toArray.qsort (fun a b => a.1 < b.1)}"
  logInfo m!"[5] user-level (non-internal) axioms / opaque / quot / unsafe / partial constants in Pool modules: {odd}"
  logInfo m!"[5] compiler-internal unsafe / partial auxiliaries (counts): {internalOdd.toList.toArray.qsort (fun a b => a.1 < b.1)}"
  logInfo m!"[5] non-internal constants of Pool modules outside the Pool namespace: {outside}"
  logInfo m!"[5] Pool constants whose last component is a watched name: {watched}"

open AuditRV.Unfold in
-- Item 6: union of the axioms reachable from every constant declared in a Pool module.
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for h : i in [0:env.header.moduleNames.size] do
    if (`Pool).isPrefixOf env.header.moduleNames[i] then
      roots := roots ++ env.header.moduleData[i]!.constNames
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  let mut axs : Array Name := #[]
  let mut missing : Array Name := #[]
  while h : todo.size > 0 do
    let c := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | none => missing := missing.push c
    | some ci =>
      if ci matches .axiomInfo _ then axs := axs.push c
      let vs : List Name := match ci.value? (allowOpaque := true) with
        | some v => refsOf v
        | none => []
      let extra : List Name := match ci with
        | .inductInfo v => v.ctors ++ v.all
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.foldl (fun acc r => acc ++ refsOf r.rhs) []
        | _ => []
      for d in refsOf ci.type ++ vs ++ extra do
        unless seen.contains d do todo := todo.push d
  logInfo m!"[6] roots (constants of Pool modules): {roots.size}; constants reached: {seen.size}"
  logInfo m!"[6] axioms reachable from the whole pool: {axs}"
  logInfo m!"[6] referenced but missing: {missing}"

#print axioms Pool.P0294.main
