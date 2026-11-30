-- evidence: other Ev.crossParent_not_hyp
import Pool.P0049.Tests
open Pool.P0049 Pool.P0049.Tests

/-- Eviction data in which the copy entering thread 1 at round 0 is covered only at round 3,
after the end (round 2) of its enclosing thread-0 epoch (as happens in PR23 when a surviving copy is
inherited by a coarser thread). Such data is excluded by `Hyp`. -/
def evc (k a : ℕ) : Option ℕ := if k = 1 ∧ a = 0 then some 3 else none

theorem Ev.crossParent_not_hyp : ¬ Hyp 1 Bx 4 evc := by
  intro h
  have := h.ev_le 0 0 3 le_rfl (by simp [Bx]) (by norm_num) (by simp [evc])
  simp [Bx] at this
