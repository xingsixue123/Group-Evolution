import Lean

/-!
# Positive controls for the trusted checker (reverify)

* `AuditRV.forgedFalse : False`, added to the environment without kernel type checking
  (`debug.skipKernelTC`), with the ill-typed value `True.intro`. It has no axioms, so only the
  kernel replay can reject it: `--replay Scratch.AuditForge` must answer `ok: false`.
* `AuditRV.usesSorry`: the axiom walk of `--decls` must report `sorryAx`.

Never imported by anything else.
-/

open Lean Elab Command

set_option debug.skipKernelTC true in
run_cmd do
  let v : TheoremVal := { name := `AuditRV.forgedFalse, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
  liftCoreM (addDecl (.thmDecl v))

theorem AuditRV.usesSorry : (1 : Nat) = 2 := sorry
