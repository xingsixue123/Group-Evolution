import Pool.P0143.Anytime

/-!
# Tests for `Pool.P0143.Anytime`

* Positive: the zero-padding identity on P0001's `ℓbad0` with the arm-0 machine (regret `3` over the
  first `3` rounds, also over `5` rounds of the padded sequence); the prefix lemma at a concrete
  bound; `regret_one`.
* Negative control: padding matters: over `5` rounds of the UNPADDED sequence the regret is `5`,
  not `3`.
-/

namespace Pool.P0143

open Pool.P0001

example : regret (constMachine (0 : Fin 2)) ℓbad0 3 = 3 := by
  rw [constMachine_regret, cumLoss_ℓbad0_zero, bestLoss_ℓbad0, sub_zero]; norm_num

example : regret (constMachine (0 : Fin 2)) (padZ ℓbad0 3) 5 = 3 := by
  rw [← regret_padZ _ _ (by norm_num : 3 ≤ 5), constMachine_regret, cumLoss_ℓbad0_zero,
    bestLoss_ℓbad0, sub_zero]; norm_num

/-- Negative control: without padding the regret over `5` rounds is `5 ≠ 3`. -/
example : regret (constMachine (0 : Fin 2)) ℓbad0 5 ≠ regret (constMachine (0 : Fin 2)) (padZ ℓbad0 3) 5 := by
  rw [← regret_padZ _ _ (by norm_num : 3 ≤ 5), constMachine_regret, constMachine_regret,
    cumLoss_ℓbad0_zero, cumLoss_ℓbad0_zero, bestLoss_ℓbad0, bestLoss_ℓbad0]; norm_num

/-- The prefix lemma: the arm-0 machine's horizon-`T` bound `T` gives the prefix bound `T`. -/
example (ℓ : LossSeq 2) (m T : ℕ) (hm : m ≤ T) : regret (constMachine (0 : Fin 2)) ℓ m ≤ T :=
  regret_prefix_le _ (fun ℓ => regret_le _ ℓ T) ℓ hm

example (M : Machine 1) (ℓ : LossSeq 1) (T : ℕ) : regret M ℓ T = 0 := regret_one M ℓ T

/-- The unconditional statement is available. -/
example : AnytimeRate := anytimeRate

end Pool.P0143
