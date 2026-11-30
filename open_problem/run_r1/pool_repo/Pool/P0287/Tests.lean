import Pool.P0287.Overflow

/-! # Tests: the overflow bounds instantiated at concrete parameters (joint satisfiability of the hypotheses). -/

namespace Pool.P0287.Tests

attribute [local instance] Pool.P0082.coinFintype

open Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0261 Pool.P0284

/-- The numeric bound at the smallest sizes `n = T = 1` (`Lam = 1`). -/
example : (1 : ℝ) * Dn 1 * Real.exp (Real.exp 1 - 1 - (s0 1 1 + 1)) +
    (1 : ℝ) * Dn 1 * ((Ld 1 : ℝ) + 1) * Kf 1 1 *
      Pool.P0042.delta (Fintype.card (CpG 1 1)) (qf 1 1) (Rc 1) (kk 1 1) (M0 1 1) ≤ 1 / ((1 : ℝ) + 1) ^ 2 := by
  have h := ovfB_le 1 1 le_rfl le_rfl
  norm_num at h ⊢; exact h

/-- `ovf_famM` at `n = 2`, `T = 64`, `q = 1/32` (`n/T ≤ q`) for any homogeneous BASE. -/
example (A : CoinAlg 2) (ℓ : LossSeq 2) (rc₀ : RC (famM 2 64 (1 / 32) A).P) :=
  ovf_famM 2 64 (1 / 32) A (by norm_num) (by norm_num) le_rfl ℓ rc₀

/-- `Tp_mul_ovf_famM` there: `Tp = 64`, so the overflow term of the machine bound is `≤ 1/65`. -/
example (A : CoinAlg 2) (ℓ : LossSeq 2) (rc₀ : RC (famM 2 64 (1 / 32) A).P) :=
  Tp_mul_ovf_famM 2 64 (1 / 32) A (by norm_num) (by norm_num) le_rfl ℓ rc₀

open Classical in
/-- `notFitAll_famM` there (the bound `B` of P0283 for `famM`). -/
example (A : CoinAlg 2) (ℓ : LossSeq 2) (rc₀ : RC (QF 2 64 (1 / 32) A)) :=
  notFitAll_famM 2 64 (1 / 32) A (by norm_num) (by norm_num) le_rfl ℓ rc₀

/-- `Tp 64 = 64`. -/
example : Tp 64 = 64 := by decide

end Pool.P0287.Tests
