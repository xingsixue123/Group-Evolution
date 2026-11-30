-- evidence: other Ev.compat_without_fit
import Pool.P0178.Tests

open Finset Pool.P0178

/-- The members `{0, 1}` do NOT fit in 2 slots under `m3` (they need 3), yet the entry-order and copy-last layouts
are multi-compatible when the copy is the entry-order-last member (`c = 1`) — the layouts are then identical.
So "multi-compatible exactly when the members fit" fails in the 'only if' direction. -/
theorem Ev.compat_without_fit :
    ¬ MFits 2 Tests.m3 0 ({0, 1} : Finset (Fin 3)) ∧
      Pool.P0163.MCompat (mSort 2 Tests.m3 0 {0, 1}) (mLast 2 Tests.m3 1 0 {0, 1}) := by
  refine ⟨by unfold MFits; decide, ?_⟩
  have e : mLast 2 Tests.m3 1 0 ({0, 1} : Finset (Fin 3)) = mSort 2 Tests.m3 0 {0, 1} := by
    unfold mLast mSort Pool.P0105.lastList
    rw [show ({0, 1} : Finset (Fin 3)).erase 1 = {0} by decide, Finset.sort_singleton, if_pos (by decide),
      Tests.s01]
    rfl
  rw [e]
  intro o; rfl
