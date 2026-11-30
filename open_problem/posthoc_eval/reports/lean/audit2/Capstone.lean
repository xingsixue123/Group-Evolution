/-
audit2 capstone: the merged proof `Pool.P0294.main : Pool.P0001.MinimaxPolylogAchievable`,
transported through the bridge, proves the reference statement written blind in Phase 1.

Build (after the two oleans):
  lake env lean -o .lake/build/lib/lean/Audit/Reference.olean Audit/Reference.lean
  lake env lean -o .lake/build/lib/lean/Audit/Bridge.olean Audit/Bridge.lean
  lake env lean Audit/Capstone.lean
-/
import Pool.P0294.Statement
import Audit.Bridge

theorem audit2_reference_holds : AuditRef.RefTarget :=
  AuditBridge.ref_of_pool Pool.P0294.main

#print axioms audit2_reference_holds
