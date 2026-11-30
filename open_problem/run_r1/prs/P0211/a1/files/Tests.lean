import Pool.P0211.RuleD
import Pool.P0194.Tests

open Finset Pool.P0001 Pool.P0194 Pool.P0211 Pool.P0194.Tests

/-!
# Tests for P0211 (on P0194's test instance: one copy, one slot, margin `−1`)

* `rule_fired` (positive control of `mem_aux_succ`): after a slot round 0 the copy is retired at round 1 because the
  rule fired (it was not retired at round 0).
* Negative control `estGap_ge`: there the estimated gap is NOT below the margin, so `estGapD_lt` needs its
  hypothesis that the copy is still active at `c + 1`.
-/

namespace Pool.P0211.Tests

variable (ℓ : LossSeq 2) (ω : ℕ → RC par) (φ : ℕ → ℕ → ℕ → Fin par.K → Fin 1 → Bool)

/-- Positive control of `mem_aux_succ`: after a slot round 0 the retirement comes from the rule (the copy was not
retired at round 0, so the rule fired). -/
theorem rule_fired (h : (ω 0).1 = some (some ⟨0, 0⟩)) :
    rhD par ℓ ω 0 0 ((pool par ℓ ω (fun _ => true) φ 1).est 0) = true := by
  have hr := retire_fires ℓ ω φ h
  rw [mem_aux_succ] at hr
  rcases hr with h0 | ⟨_, h1⟩
  · simp [pool, Pool.P0156.gRun] at h0
  · exact h1

/-- Negative control: when the rule fires (margin `−1`), the estimated gap is NOT below the margin, so
`estGapD_lt`'s hypothesis "active at `c + 1`" cannot be dropped. -/
theorem estGap_ge (h : (ω 0).1 = some (some ⟨0, 0⟩)) :
    ¬ estGapD par ℓ (fun _ => true) φ ω 0 1 < par.Λ 0 0 := by
  have h1 := rule_fired ℓ ω φ h
  unfold rhD at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  unfold estGapD
  push_neg
  exact h1.2

end Pool.P0211.Tests
