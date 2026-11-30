-- evidence: other Ev.mcompat_without_fit
import Pool.P0178.Tests

open Finset Pool.P0178

/-- Members `{0, 1}` do NOT fit in 2 slots under `m3` (they need 3), yet with the copy `c = 1` (already last in entry
order) the entry-order and copy-last layouts are multi-compatible (indeed equal). So "multi-compatible exactly when
the members fit" (title) is false; only "fit ⇒ multi-compatible" is proved. -/
theorem Ev.mcompat_without_fit :
    ¬ MFits 2 Pool.P0178.Tests.m3 0 ({0, 1} : Finset (Fin 3)) ∧
      Pool.P0163.MCompat (mSort 2 Pool.P0178.Tests.m3 0 {0, 1}) (mLast 2 Pool.P0178.Tests.m3 1 0 {0, 1}) := by
  refine ⟨by unfold MFits; decide, ?_⟩
  have hl : Pool.P0105.lastList (1 : Fin 3) {0, 1} = [0, 1] := by
    unfold Pool.P0105.lastList
    rw [show ({0, 1} : Finset (Fin 3)).erase 1 = {0} by decide, Finset.sort_singleton, if_pos (by decide)]; rfl
  have he : mLast 2 Pool.P0178.Tests.m3 1 0 {0, 1} = mSort 2 Pool.P0178.Tests.m3 0 {0, 1} := by
    unfold mLast mSort; rw [hl, Pool.P0178.Tests.s01]
  rw [he]; intro o; rfl
