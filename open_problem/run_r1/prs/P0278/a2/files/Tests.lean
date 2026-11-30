import Pool.P0278.Statement

/-! Tests: the arithmetic facts used in the reduction, on concrete values. -/

namespace Pool.P0278.Tests

open Pool.P0161

/-- `1/q ≤ √(nT/q)` is tight at `T = n/q`: with `n = 1`, `q = 1/4`, `T = 4` both sides are `4`. -/
example : (1 : ℝ) / (1 / 4) = Real.sqrt ((1 : ℕ) * (4 : ℕ) / (1 / 4)) := by
  rw [show ((1 : ℕ) : ℝ) * (4 : ℕ) / (1 / 4) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

example : (1 : ℝ) / (1 / 4) ≤ Real.sqrt ((1 : ℕ) * (4 : ℕ) / (1 / 4)) :=
  inv_le_sqrt le_rfl (by norm_num) (by norm_num) (by norm_num)

/-- Negative control for `inv_le_sqrt`: without `n/T ≤ q` it fails (`n = 1`, `T = 1`, `q = 1/4`:
`4 > √4 = 2`). -/
example : ¬ ((1 : ℝ) / (1 / 4) ≤ Real.sqrt ((1 : ℕ) * (1 : ℕ) / (1 / 4))) := by
  rw [show ((1 : ℕ) : ℝ) * (1 : ℕ) / (1 / 4) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- The step's rate is admissible for the hypothesis: `0 < qOf c k n T ≤ 1/32`. -/
example (c : ℝ) (k : ℕ) : 0 < qOf c k 1 1 ∧ qOf c k 1 1 ≤ 1 / 32 :=
  ⟨qOf_pos c k 1 1 le_rfl le_rfl, qOf_le c k 1 1 le_rfl le_rfl⟩

/-- `T·e^{−qT} ≤ 1/q` on `T = 8`, `q = 1/2`. -/
example : ((8 : ℕ) : ℝ) * Real.exp (-((1 / 2) * (8 : ℕ))) ≤ 1 / (1 / 2) := T_exp_le (by norm_num) 8

end Pool.P0278.Tests
