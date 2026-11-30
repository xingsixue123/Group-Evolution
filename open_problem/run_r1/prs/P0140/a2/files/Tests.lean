import Pool.P0140.Base
import Pool.P0001.Tests

/-!
# Tests for P0140

* `zeroAfter` keeps the prefix and zeroes the rest (`zeroAfter_test_lt`, `zeroAfter_test_ge`).
* `regret_zeroAfter` on a concrete machine and sequence (an anonymous `example` below).
* **Negative control** (`fixed_seq_not_enough`): a regret bound over `H` rounds for ONE sequence does not bound the
  prefix regret on that sequence. The constant machine on arm `0` has regret `0` over 2 rounds on `ℓneg`, but regret
  `1` on its first round. So `regret_prefix_le` really needs its hypothesis for every sequence (it uses the padded
  sequence `zeroAfter ℓ m`, not `ℓ`).
* `subBase_regret`'s side condition `2(γT + x) ≤ H + 1` is satisfiable (`subBase_hyp_example`), and `subBase` is
  instantiated with all its hypotheses discharged at `n = 1, H = 3, γ = 1/2, T = 2, x = 1` (`subBase_instance`). At
  such small values the bound is NOT below the trivial `regret ≤ T` (the constant `C'` is P0121's, astronomically
  large); it is sublinear only asymptotically, e.g. `H ≈ 2(γT + x)`, `x = log T`, `T → ∞`.
-/

open Pool.P0001

namespace Pool.P0140.Tests

/-- Round 0: arm 0 loses; round 1: arm 1 loses. -/
def ℓneg : LossSeq 2 := fun t i => decide ((t = 0 ∧ i = 0) ∨ (t = 1 ∧ i = 1))

example : zeroAfter ℓneg 1 0 0 = true := by decide
example : zeroAfter ℓneg 1 1 1 = false := by decide

lemma zeroAfter_test_lt (ℓ : LossSeq 2) (t : ℕ) (ht : t < 3) (a : Fin 2) :
    zeroAfter ℓ 3 t a = ℓ t a := by simp [zeroAfter, ht]

lemma zeroAfter_test_ge (ℓ : LossSeq 2) (t : ℕ) (ht : 3 ≤ t) (a : Fin 2) :
    zeroAfter ℓ 3 t a = false := by simp [zeroAfter, show ¬ t < 3 by omega]

lemma cum_neg_two (i : Fin 2) : cumLoss ℓneg 2 i = 1 := by
  fin_cases i <;> simp [cumLoss, ℓneg, Finset.sum_range_succ]

lemma cum_neg_one_zero : cumLoss ℓneg 1 0 = 1 := by simp [cumLoss, ℓneg]
lemma cum_neg_one_one : cumLoss ℓneg 1 1 = 0 := by simp [cumLoss, ℓneg]

lemma best_neg_two : bestLoss ℓneg 2 = 1 := by
  obtain ⟨i, hi⟩ := exists_bestLoss_eq ℓneg 2
  rw [hi, cum_neg_two]

lemma best_neg_one : bestLoss ℓneg 1 = 0 :=
  le_antisymm ((bestLoss_le_cumLoss ℓneg 1 1).trans cum_neg_one_one.le) (bestLoss_nonneg _ _)

lemma regret_neg_two : regret (constMachine 0) ℓneg 2 = 0 := by
  rw [constMachine_regret, cum_neg_two, best_neg_two]; norm_num

lemma regret_neg_one : regret (constMachine 0) ℓneg 1 = 1 := by
  rw [constMachine_regret, cum_neg_one_zero, best_neg_one]; norm_num

/-- Negative control: a bound for one sequence at horizon `H = 2` does not give the prefix bound. -/
theorem fixed_seq_not_enough :
    regret (constMachine (0 : Fin 2)) ℓneg 2 ≤ 0 ∧ ¬ regret (constMachine (0 : Fin 2)) ℓneg 1 ≤ 0 := by
  rw [regret_neg_two, regret_neg_one]; norm_num

/-- `regret_zeroAfter` on a concrete case: the padded sequence has the prefix regret. -/
example : regret (constMachine (0 : Fin 2)) (zeroAfter ℓneg 1) 2 = 1 := by
  rw [regret_zeroAfter _ _ (by norm_num : 1 ≤ 2), regret_neg_one]

/-- `regret_prefix_le` applied to the constant machine with its trivial bound `regret ≤ H`. -/
example (ℓ : LossSeq 2) : regret (constMachine (0 : Fin 2)) ℓ 1 ≤ 5 :=
  regret_prefix_le _ (fun ℓ' => (regret_le _ ℓ' 5).trans (by norm_num)) ℓ (by norm_num)

/-- The side condition of `subBase_regret` is satisfiable: `γ = 1/2, T = 2, x = 1, H = 3`. -/
theorem subBase_hyp_example : 2 * ((1 / 2 : ℝ) * (2 : ℕ) + 1) ≤ (3 : ℕ) + 1 := by norm_num

/-- The memory of `Sub` is unchanged (on the constant machine: `0` bits). -/
example : (Pool.P0055.Sub (constMachine (0 : Fin 2)) (1 / 2) (by norm_num) (by norm_num)).memBits = 0 := by
  rw [memBits_Sub, constMachine_memBits]

/-- `subBase` with all hypotheses discharged: `n = 1`, `H = 3`, `γ = 1/2`, `T = 2`, `x = 1`. -/
theorem subBase_instance : ∃ (F : Family) (C : ℝ) (k : ℕ) (C' : ℝ) (k' : ℕ),
    (Pool.P0055.Sub (F 1 3 le_rfl) (1 / 2) (by norm_num) (by norm_num)).IsHomogeneous ∧
    (Pool.P0055.Sub (F 1 3 le_rfl) (1 / 2) (by norm_num) (by norm_num)).memBits ≤ C * Real.log (1 * 3) ^ k ∧
    ∀ ℓ : LossSeq 1, regret (Pool.P0055.Sub (F 1 3 le_rfl) (1 / 2) (by norm_num) (by norm_num)) ℓ 2 ≤
      (1 / (1 / 2 : ℝ)) * (max 0 (C' * (((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) +
        ((1 : ℕ) : ℝ) * Real.sqrt ((3 : ℕ) : ℝ)) * Real.log (((1 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) ^ k') +
        ((2 : ℕ) : ℝ) * Real.exp (-1)) := by
  obtain ⟨F, C, k, C', k', h⟩ := subBase
  obtain ⟨hh, hm, hr⟩ := h 1 3 le_rfl (by norm_num) (γ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨F, C, k, C', k', hh, by simpa using hm, fun ℓ => hr ℓ 2 (x := 1) ?_⟩
  norm_num

end Pool.P0140.Tests
