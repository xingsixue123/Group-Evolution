import Pool.P0106.MemThreshold
import Pool.P0021.Proof

/-! Tests: the hypotheses of `exists_regret_ge_half` are satisfiable, and the instance is right. -/

namespace Pool.P0106.Tests

open Pool.P0001

/-- Non-vacuity: P0021's one-state machine on two arms satisfies the memory hypothesis
(`0 ≤ log₂ 2 − 1 = 0`), so it has regret `≥ T/2` on some loss sequence. -/
example (T : ℕ) : ∃ ℓ : LossSeq 2, (T : ℝ) / 2 ≤ regret (Pool.P0021.trivialMachine 2) ℓ T := by
  refine exists_regret_ge_half _ ?_ T
  rw [Pool.P0021.trivialMachine_memBits]
  norm_num

/-- The good arm of `oneGood j` has loss `0` and every other arm loss `1`. -/
example : oneGood (n := 3) 1 5 1 = false ∧ oneGood (n := 3) 1 5 0 = true := by decide

/-- The best arm in hindsight on `oneGood j` has loss `0`. -/
example (T : ℕ) : bestLoss (oneGood (n := 3) 2) T = 0 := bestLoss_oneGood 2 T

/-- Negative control: the bound `T·(1 − |S|/n)` is vacuous (`≤ 0`) once `|S| ≥ n`; e.g. with
`|S| = n` it reads `0 ≤ regret`, which is the trivial statement. -/
example (T n S : ℕ) (hn : 0 < n) (h : n ≤ S) : (T : ℝ) * (1 - S / n) ≤ 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : (n : ℝ) ≤ S := by exact_mod_cast h
  have : (1 : ℝ) ≤ S / n := by rw [le_div_iff₀ hn']; linarith
  nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]

end Pool.P0106.Tests
