import Pool.P0064.QCoin

/-! Tests for `Pool.P0064`: a concrete algorithm (a counter of observed losses of arm 0, with a coin that may reset
it), its realized runs, the coin representation on day 2, and controls. -/

open Finset Pool.P0001 Pool.P0015
open scoped ENNReal

namespace Pool.P0064.Tests

/-- Two arms, one query (arm `0`), state = a counter in `Fin 3` of arm-0 losses, reset to `0` when the update coin is
`true` (fair coin); plays arm `1` while the counter is `0` and arm `0` otherwise. -/
noncomputable abbrev ctr : QCoinAlg 2 1 where
  S := Fin 3
  Z := Bool
  ν := PMF.bernoulli (1 / 2) (by norm_num)
  s0 := 0
  play _ s := PMF.pure (if s = 0 then 1 else 0)
  query _ _ _ := 0
  upd _ s bits z := if z then 0 else (if bits 0 then (if s = 2 then 2 else s + 1) else s)

/-- Arm `0` always loses, arm `1` never. -/
def ℓ0 : LossSeq 2 := fun _ i => decide (i = 0)

/-- Positive control: with coins `(false, false)` the counter reaches `2` on day 2. -/
example : ctr.runFin ℓ0 2 ![false, false] = (2 : Fin 3) := by decide

/-- Positive control: a reset coin on day 1 brings it back to `0`. -/
example : ctr.runFin ℓ0 2 ![false, true] = (0 : Fin 3) := by decide

/-- Negative control: the realized state does depend on the coins (the update is not deterministic). -/
example : ctr.runFin ℓ0 2 ![false, false] ≠ ctr.runFin ℓ0 2 ![false, true] := by decide

/-- The coin weights of a fair coin: every sequence of length 2 has weight `1/4`. -/
example (ω : Fin 2 → Bool) : ctr.W ω = 1 / 4 := by
  unfold QCoinAlg.W
  rw [Fin.prod_univ_two]
  cases ω 0 <;> cases ω 1 <;> simp [PMF.bernoulli_apply] <;> norm_num

/-- Memory of the test machine: `log₂ 3` bits. -/
example : ctr.toQ.memBits = Real.logb 2 3 := by
  rw [memBits_toQ]; simp [ctr]

/-- The expected loss on day 0 is `0` (arm `1` is played from the initial counter `0`), via `expLoss_eq`. -/
example : ctr.toQ.expLoss ℓ0 0 = 0 := by
  rw [expLoss_eq]
  simp [QCoinAlg.runFin, ctr, ℓ0, E_pure]

end Pool.P0064.Tests
