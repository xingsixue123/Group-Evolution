import Pool.P0293.BadTerm

/-! # Tests: the bad-term bound instantiated at concrete parameters (joint satisfiability of its hypotheses). -/

namespace Pool.P0293.Tests

attribute [local instance] Pool.P0082.coinFintype

open Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0284
open scoped Pool.P0290

/-- `badTerm_famM` at `n = 2`, `T = 64`, `q = 1/32` (`n/T ≤ q`), any homogeneous BASE. -/
example (A : CoinAlg 2) (ℓ : LossSeq 2) (rc₀ : RC (TF 2 64 (1 / 32) A)) :=
  badTerm_famM 2 64 (1 / 32) A (by norm_num) (by norm_num) le_rfl ℓ rc₀

/-- The machine's process parameters are `TF` (by `rfl`). -/
example (A : CoinAlg 2) : (famM 2 64 (1 / 32) A).P = TF 2 64 (1 / 32) A := famM_P_eq 2 64 (1 / 32) A

/-- `Tp ≤ 2^LA` at `T = 5` (`Tp = 8`, `LA = 4`). -/
example : Tp 5 ≤ 2 ^ LA 5 := Tp_le_LA 5

/-- `ηA ≤ 1` and `εA > 0` at `n = 2`, `T = 64`, `q = 1/32`. -/
example : ηA 2 64 (1 / 32) ≤ 1 ∧ 0 < εA 2 64 (1 / 32) := ⟨ηA_le_one 2 64 _, εA_pos 2 64 _⟩


/-- **The numeric value** at `n = 2`, `T = 64`, `q = 1/32`: `Tp = 64`, so the averaged bad term is
`≤ 2/65² + 1/65 ≤ 1/60`. -/
example : 2 / ((Tp 64 : ℝ) + 1) ^ 2 + 1 / ((Tp 64 : ℝ) + 1) ≤ 1 / 60 := by
  have h : Tp 64 = 64 := by decide
  rw [h]; norm_num

/-- `badTerm_famM_machine` (P0258's machine-bound form, no bridge) at the same parameters. -/
example (A : CoinAlg 2) (ℓ : LossSeq 2) (rc₀ : RC (famM 2 64 (1 / 32) A).P) :=
  badTerm_famM_machine 2 64 (1 / 32) A (by norm_num) (by norm_num) le_rfl ℓ rc₀

/-- **Negative control for `tails_le`**: the confidence level matters. At level `0` instead of `Lx`, already the
middle tail `2(Tp+1)²e^{−0}` exceeds `1/(Tp+1)` (here `Tp = 64`). -/
example : ¬ (2 * (((64 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-0) ≤ 1 / (((64 : ℕ) : ℝ) + 1)) := by
  norm_num

/-- **Negative control for the role of `B`**: P0283's bound is `2B + tails`; with the trivial no-fit bound `B = 1`
(no overflow bound from P0287) the right-hand side is at least `2`, so the conclusion `≤ 2/(Tp+1)² + 1/(Tp+1)` is not
obtained this way for `Tp ≥ 1`. -/
example (t : ℝ) (ht : 0 ≤ t) : ¬ (2 * 1 + t ≤ 2 / ((1 : ℝ) + 1) ^ 2 + 1 / ((1 : ℝ) + 1)) := by
  norm_num; linarith

end Pool.P0293.Tests
