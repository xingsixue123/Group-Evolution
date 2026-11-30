import Pool.P0124.Bridge
import Pool.P0114.Tests

/-!
# Tests for part 2

* `whp_Sub_constArm`: `whp_Sub_tuned` applies with concrete parameters (`T = 100`, `R = 101`, `γ = 1/2`, `δ = e^{-1}`,
  `H = 101`) to the constant machine of P0114's tests, so its hypotheses are jointly satisfiable.
* `sub_exp3ix_instance`: `sub_exp3ix_whp` applies to P0110's EXP3-IX machine with `η = γ = ε = 1`,
  `K = R0 = R' = 101`, `T = 100`, `γ' = 1/2`, `δ = e^{-1}`, `H = 101`.
-/

open Pool.P0001 Pool.P0055 Real Pool.P0114

namespace Pool.P0124

lemma log_inv_exp_neg_one : log (1 / exp (-1)) = 1 := by rw [one_div, ← exp_neg, neg_neg, log_exp]

theorem whp_Sub_constArm (n : ℕ) (a : Fin n) :
    WhpRegret (Sub (constArm n a) (1 / 2) (by norm_num) (by norm_num)) 101 100 a
      ((1 / 2) / (1 / 2) + 4 * √((100 : ℕ) * log (1 / exp (-1)) / (1 / 2))) (0 + 3 * exp (-1)) :=
  whp_Sub_tuned (constArm n a) (by norm_num) (by norm_num) a (constArm_isHomogeneous n a) (by norm_num)
    (by norm_num) (H := 101) (whp_constArm n a 101 101 le_rfl) (exp_pos _) (by rw [log_inv_exp_neg_one]; norm_num)
    (by rw [log_inv_exp_neg_one]; norm_num) (by rw [log_inv_exp_neg_one]; norm_num)

theorem sub_exp3ix_instance (n : ℕ) [NeZero n] (i : Fin n) :
    WhpRegret (Sub (Pool.P0110.machine n 1 1 1 101 101) (1 / 2) (by norm_num) (by norm_num)) 101 100 i
      ((log n / 1 + (1 + 1 / 2) * (n * (101 : ℕ) + log (1 / exp (-1)) / (2 * 1)) + (101 : ℕ) * ((1 + 1) * 1) +
          log (1 / exp (-1)) / (2 * 1)) / (1 / 2) + 4 * √((100 : ℕ) * log (1 / exp (-1)) / (1 / 2)))
      (2 * exp (-1) + 3 * exp (-1)) := by
  have hMb : Pool.P0110.Mb 1 1 = 1 := by simp [Pool.P0110.Mb]
  exact sub_exp3ix_whp one_pos one_pos one_pos (by norm_num) (by norm_num) (T := 100) (H := 101)
    (by rw [hMb]) le_rfl le_rfl (by norm_num) i (exp_pos _) (by rw [log_inv_exp_neg_one]; norm_num)
    (by rw [log_inv_exp_neg_one]; norm_num) (by rw [log_inv_exp_neg_one]; norm_num)

end Pool.P0124
