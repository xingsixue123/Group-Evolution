import Pool.P0124.Bridge
import Pool.P0114.Tests

/-!
# Tests for part 2

* `whp_Sub_constArm` (informative): `whp_Sub_tuned` for P0114's constant machine with `T = 1000`, `R = H = 1005`,
  `γ = 1/2`, `δ = e⁻⁵`: bound `401 < T` with failure probability `3e⁻⁵ < 1`.
* `sub_exp3ix_instance` (satisfiability only, failure bound `5e⁻¹ > 1`): `sub_exp3ix_whp` for P0110's EXP3-IX with
  `η = γ = ε = 1`, `K = R0 = R' = 101`, `T = 100`, `γ' = 1/2`, `δ = e⁻¹`, `H = 101`.
-/

open Pool.P0001 Pool.P0055 Real Pool.P0114

namespace Pool.P0124

lemma log_inv_exp_neg (c : ℝ) : log (1 / exp (-c)) = c := by rw [one_div, ← exp_neg, neg_neg, log_exp]

/-- Informative instance: bound `1 + 4√10000 = 401 < T = 1000`, failure probability `3e⁻⁵ < 1`. -/
theorem whp_Sub_constArm (n : ℕ) (a : Fin n) :
    WhpRegret (Sub (constArm n a) (1 / 2) (by norm_num) (by norm_num)) 1005 1000 a
      ((1 / 2) / (1 / 2) + 4 * √((1000 : ℕ) * log (1 / exp (-5)) / (1 / 2))) (0 + 3 * exp (-5)) ∧
    (1 / 2) / (1 / 2) + 4 * √((1000 : ℕ) * log (1 / exp (-5)) / (1 / 2)) = 401 ∧ 0 + 3 * exp (-5 : ℝ) < 1 := by
  refine ⟨whp_Sub_tuned (constArm n a) (by norm_num) (by norm_num) a (constArm_isHomogeneous n a) (by norm_num)
    (by norm_num) (H := 1005) (whp_constArm n a 1005 1005 le_rfl) (exp_pos _) (by rw [log_inv_exp_neg]; norm_num)
    (by rw [log_inv_exp_neg]; norm_num) (by rw [log_inv_exp_neg]; norm_num), ?_, ?_⟩
  · rw [log_inv_exp_neg, show ((1000 : ℕ) : ℝ) * 5 / (1 / 2) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · have : exp (-5 : ℝ) < 1 / 3 := by
      have h := Real.add_one_le_exp (5 : ℝ)
      rw [Real.exp_neg]; rw [inv_lt_comm₀ (exp_pos _) (by norm_num)]; linarith
    linarith

/-- Satisfiability only (failure bound `5e⁻¹ > 1`, so the conclusion is trivially true). -/
theorem sub_exp3ix_instance (n : ℕ) [NeZero n] (i : Fin n) :
    WhpRegret (Sub (Pool.P0110.machine n 1 1 1 101 101) (1 / 2) (by norm_num) (by norm_num)) 101 100 i
      ((log n / 1 + (1 + 1 / 2) * (n * (101 : ℕ) + log (1 / exp (-(1:ℝ))) / (2 * 1)) + (101 : ℕ) * ((1 + 1) * 1) +
          log (1 / exp (-(1:ℝ))) / (2 * 1)) / (1 / 2) + 4 * √((100 : ℕ) * log (1 / exp (-(1:ℝ))) / (1 / 2)))
      (2 * exp (-(1:ℝ)) + 3 * exp (-(1:ℝ))) := by
  have hMb : Pool.P0110.Mb 1 1 = 1 := by simp [Pool.P0110.Mb]
  exact sub_exp3ix_whp one_pos one_pos one_pos (by norm_num) (by norm_num) (T := 100) (H := 101)
    (by rw [hMb]) le_rfl le_rfl (by norm_num) i (exp_pos _) (by rw [log_inv_exp_neg 1]; norm_num)
    (by rw [log_inv_exp_neg 1]; norm_num) (by rw [log_inv_exp_neg 1]; norm_num)

end Pool.P0124
