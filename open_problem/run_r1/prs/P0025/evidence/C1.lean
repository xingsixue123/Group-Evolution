-- evidence: same Ev.late_trivial Pool.P0025.late_interval
import Pool.P0025.Tests
open Real Finset Pool.P0025
-- The test `late_interval` holds without the fixed-share theorem: with β = 1/2, η = 1 the share term
-- 2·β·d/η = d already dominates the left side (each round contributes at most 1).
theorem Ev.late_trivial : type_of% @Pool.P0025.late_interval := by
  have hp : ∀ t j, 0 ≤ prob (1 / 2) 1 cSwitch t j := fun t j =>
    div_nonneg (fsw_pos (by norm_num) (by norm_num) cSwitch t j).le
      (W_pos (by norm_num) (by norm_num) cSwitch t).le
  have hc1 : ∀ t j, cSwitch t j ≤ 1 := by intro t j; unfold cSwitch; split_ifs <;> norm_num
  have hrow : ∀ t, ∑ j, prob (1 / 2) 1 cSwitch t j * cSwitch t j ≤ 1 := by
    intro t
    calc ∑ j, prob (1 / 2) 1 cSwitch t j * cSwitch t j ≤ ∑ j, prob (1 / 2) 1 cSwitch t j :=
          Finset.sum_le_sum fun j _ => by nlinarith [hp t j, hc1 t j]
      _ = 1 := sum_prob (by norm_num) (by norm_num) cSwitch t
  have hL : ∑ t ∈ Ico 10 20, ∑ j, prob (1 / 2) 1 cSwitch t j * cSwitch t j ≤ 10 := by
    calc _ ≤ ∑ t ∈ Ico 10 20, (1 : ℝ) := Finset.sum_le_sum fun t _ => hrow t
      _ = 10 := by simp
  have hsq : 0 ≤ ∑ t ∈ Ico 10 20, ∑ j, prob (1 / 2) 1 cSwitch t j * cSwitch t j ^ 2 :=
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun j _ => mul_nonneg (hp t j) (sq_nonneg _)
  have hlog : 0 ≤ log (2 / (1 / 2) : ℝ) := log_nonneg (by norm_num)
  push_cast
  nlinarith
