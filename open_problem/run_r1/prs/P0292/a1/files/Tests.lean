import Pool.P0292.Statement

/-! Tests for the assembly. -/

namespace Pool.P0292.Tests

open Pool.P0292 Pool.P0284
open scoped Pool.P0290 Pool.P0201 Pool.P0287 Pool.P0050

/-- The family constant is positive and at least the memory constant. -/
example : 160 * 600001 ^ 2 * 5 ^ 26 ≤ CF 0 := by unfold CF; norm_num

/-- The bad-term numeric bound at a concrete horizon (`n = 1`, `T = 8`). -/
example : (Tp 8 : ℝ) * (2 * (1 / ((Tp 8 : ℝ) + 1) ^ 2) + (Fintype.card (Pool.P0261.CpG 1 (Tp 8)) *
    (2 * ((Tp 8 : ℝ) + 1) ^ 2 * Real.exp (-Lx 1 8)) + 2 * ((Tp 8 : ℝ) + 1) ^ 2 * Real.exp (-Lx 1 8)) +
      ((Fintype.card (Pool.P0261.CpG 1 (Tp 8)) : ℝ) + 2) * (((Tp 8 : ℝ) + 1) ^ 2 * Real.exp (-Lx 1 8))) ≤ 3 :=
  Tp_badB_le 1 8

/-- **The process-horizon regret bound applied** at `n = 2`, `T = 64`, `q = 1/32` (every hypothesis discharged). -/
example (A : Pool.P0050.CoinAlg 2) (ℓ : Pool.P0001.LossSeq 2)
    (ω₀ : Pool.P0201.Yc (famM 2 64 (1 / 32) A) × Pool.P0201.Zc (famM 2 64 (1 / 32) A))
    (rc₀ : Pool.P0194.RC (famM 2 64 (1 / 32) A).P) :=
  regret_famM_le 2 64 (1 / 32) A (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) ℓ ω₀ rc₀

end Pool.P0292.Tests
