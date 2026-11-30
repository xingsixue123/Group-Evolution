import Pool.P0291.Eval

/-! Tests for the ALG-term evaluation. -/

namespace Pool.P0291.Tests

open Pool.P0291

/-- The per-round budget bound is tight in its leading term: at `s = N = 1`, `w = 1`, `S = 0` the budget is
`(1/2)(5/4) + (1 + 2 + 1·(1 + 1/4)) + 1 = 47/8 ≤ 8`. -/
example : (0 + 1) * (1 / 1 / 2 * ((1 + 1 / (4 * 1 * (1 / 1))) / 1) + (1 / 1 + 2 / 1 + 1 / 1 * (1 / 1 + 1 / (4 * 1 *
    (1 * (1 / 1)))))) + 1 / 1 = (47 / 8 : ℝ) := by norm_num

example := cb_arith 1 1 1 0 le_rfl le_rfl (by norm_num) le_rfl le_rfl

/-- A coarse term at `n = 2`, `Tp = 8`, epochs `b = 4 ≤ b' = 8`: `(8 + 8)·2(1 + 1·2)/8 = 12 ≤ 4·2·1 + 4·1·4 = 24`. -/
example : ((8 : ℝ) + 8) * (2 * (1 + 1 * Real.sqrt 4) / 8) ≤ 4 * 2 * 1 + 4 * 1 * Real.sqrt (2 * 8) :=
  coarse_term 1 1 2 8 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- **The headline bound** at `n = 2`, `T = 64`, `q = 1/32` (all hypotheses discharged). -/
example (A : Pool.P0050.CoinAlg 2) (ℓ : Pool.P0001.LossSeq 2) (rc₀ : Pool.P0194.RC (Pool.P0284.famM 2 64 (1 / 32) A).P)
    (i : Fin 2) := algT_famM_le 2 64 (1 / 32) A (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) ℓ rc₀ i

end Pool.P0291.Tests
