import Pool.P0142.SubBase
import Pool.P0001.Tests

/-! # Tests for the subsampled base learner -/

open Finset

namespace Pool.P0142.Tests

open Pool.P0001 Pool.P0055 Pool.P0142

/-- Positive control for `regret_zext`: the constant machine on arm `0` (loss `1` every round under
`ℓbad0`) has regret `2` on the first two rounds, and so does the zero extension at horizon `5`. -/
theorem zext_example : regret (constMachine (0 : Fin 2)) (zext ℓbad0 2) 5 = 2 := by
  rw [regret_zext _ _ (by norm_num : 2 ≤ 5), constMachine_regret, cumLoss_ℓbad0_zero, bestLoss_ℓbad0]
  norm_num

/-- Negative control: without the zero extension, the regret at horizon `5` is `5`, not `2`
(`zext` really changes the sequence after round `2`). -/
theorem no_zext_example : regret (constMachine (0 : Fin 2)) ℓbad0 5 = 5 := by
  rw [constMachine_regret, cumLoss_ℓbad0_zero, bestLoss_ℓbad0]; norm_num

lemma constFamily_homogeneous : ∀ n T hn, (constFamily n T hn).IsHomogeneous :=
  fun _ _ _ => ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Positive control (joint satisfiability): `regret_Sub_family` applies to P0001's constant family
(regret bound `R n T = T`) with `γ = 1/2`, `T = 4`, `x = 1`, `H = 10` (`2(γT + x) = 6 ≤ 11`). -/
theorem Sub_family_instance (ℓ : LossSeq 2) :
    regret (Sub (constFamily 2 10 (by norm_num)) (1 / 2) (by norm_num) (by norm_num)) ℓ 4 ≤
      (1 / (1 / 2 : ℝ)) * (((10 : ℕ) : ℝ) + (4 : ℕ) * Real.exp (-1)) := by
  have h := regret_Sub_family constFamily constFamily_homogeneous (R := fun _ T => (T : ℝ))
    (fun _ _ _ _ _ => regret_le _ _ _) (n := 2) (H := 10) (by norm_num) (by norm_num) (by positivity)
    (γ := 1 / 2) (by norm_num) (by norm_num) ℓ 4 (x := 1) (by norm_num)
  simpa using h

end Pool.P0142.Tests
