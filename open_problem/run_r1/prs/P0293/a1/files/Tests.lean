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

end Pool.P0293.Tests
