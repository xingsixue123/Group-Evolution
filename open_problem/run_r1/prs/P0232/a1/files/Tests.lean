import Pool.P0232.Shift

/-! Tests for the AM-GM split. -/

namespace Pool.P0232.Tests

/-- Positive control: `widV(4·1, 1, 1) = 2√4 + 2 = 6 ≤ 1·4 + 1·1/1 + 2·1·1 = 7`. -/
theorem amgm_instance : Pool.P0158.widV ((4 : ℝ) * 1) 1 1 ≤ 1 * 4 + 1 * 1 / 1 + 2 * 1 * 1 :=
  widV_le_amgm (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The split is tight at `ε = √(L·ρ/len)`: with `len = 4`, `ρ = L = 1`, `ε = 1/2`, the right-hand side is
`2 + 2 + 2 = 6 = widV(4, 1, 1)`. -/
theorem amgm_tight : Pool.P0158.widV ((4 : ℝ) * 1) 1 1 = (1 / 2) * 4 + 1 * 1 / (1 / 2) + 2 * 1 * 1 := by
  unfold Pool.P0158.widV
  rw [show (4 : ℝ) * 1 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Why the shift matters (numbers): with `ρ = L = 1` and horizon `T = 10⁶`, P0226's constant
`widV(T·ρ, ρ, L) = 2002`, while the shifted constant with `ε = 10⁻²` is `L·ρ/ε + 2ρL = 102` (and the price
`ε·T = 10⁴` is paid once, not per record). -/
theorem horizon_vs_shift :
    Pool.P0158.widV ((10 ^ 6 : ℝ) * 1) 1 1 = 2002 ∧ (1 : ℝ) * 1 / (1 / 100) + 2 * 1 * 1 = 102 := by
  refine ⟨?_, by norm_num⟩
  unfold Pool.P0158.widV
  rw [show (10 ^ 6 : ℝ) * 1 * 1 = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end Pool.P0232.Tests
