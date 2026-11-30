import Pool.P0161.Statement

/-!
# Tests for `DZStep`

* `not_dzstep_zero` (negative control): `DZStep 0 0` is FALSE. With `c = 0` it would give, on 2 arms and
  horizon 2, a machine with regret `≤ 0` on every loss sequence; but the round-0 arm law does not depend on the
  losses, so on one of the two sequences "only arm 0 (resp. arm 1) loses at round 0" the regret is `≥ 1/2`.
  So the interface is not vacuous and the constants matter.
* `step_hyp_satisfiable` (positive control): the side conditions `n/T ≤ q`, `q·c·Lg^k ≤ 1` hold together for an
  instance (`n = 2`, `T = 16`, `c = 1`, `k = 1`, `q = 1/5`).
* `not_dzstepAt_zero` (negative control for the weaker hypothesis): `¬ DZStepAt 0 0`, same argument at horizon 64.
* `stepAt_guard_satisfiable` (positive control): `n/T ≤ qOf c k n T` holds for an instance.
* `regret_one_example`: with one arm the regret is `0` (used for `n = 1`, where `log(nT)` can be `0`).
-/

open Pool.P0001 Real

namespace Pool.P0161.Tests

/-- Regret over two rounds is at least the round-0 probability of pulling the arm that loses at round 0. -/
lemma regret_ge_round0 (M : Machine 2) (a b : Fin 2) (hab : a ≠ b) :
    (M.armDist (fun t i => decide (t = 0 ∧ i = a)) 0 a).toReal ≤
      regret M (fun t i => decide (t = 0 ∧ i = a)) 2 := by
  set ℓ : LossSeq 2 := fun t i => decide (t = 0 ∧ i = a)
  have hE0 : (M.armDist ℓ 0 a).toReal ≤ M.expLoss ℓ 0 := by
    rw [Machine.expLoss]
    have : (M.armDist ℓ 0 a).toReal * ((ℓ 0 a).toNat : ℝ) = (M.armDist ℓ 0 a).toReal := by simp [ℓ]
    rw [← this]
    exact Finset.single_le_sum (f := fun x => (M.armDist ℓ 0 x).toReal * ((ℓ 0 x).toNat : ℝ))
      (fun x _ => by positivity) (Finset.mem_univ a)
  have hE1 : 0 ≤ M.expLoss ℓ 1 := M.expLoss_nonneg ℓ 1
  have hB : bestLoss ℓ 2 ≤ 0 := by
    calc bestLoss ℓ 2 ≤ cumLoss ℓ 2 b := bestLoss_le_cumLoss ℓ 2 b
      _ = 0 := by
        simp [cumLoss, ℓ, Finset.sum_range_succ, Ne.symm hab]
  rw [regret, Finset.sum_range_succ, Finset.sum_range_one]
  linarith

/-- **Negative control:** `DZStep 0 0` fails. -/
theorem not_dzstep_zero : ¬ DZStep 0 0 := by
  intro h
  obtain ⟨M, -, -, hM⟩ := h 2 2 (by norm_num) le_rfl 1 (by norm_num) (by norm_num)
    (triv 2 (by norm_num)) (triv_isHomogeneous 2 (by norm_num)) (⌈4 * (1 : ℝ) * 2⌉₊ : ℝ)
    (fun ℓ => regret_le _ _ _)
  have h0 := hM (fun t i => decide (t = 0 ∧ i = 0))
  have h1 := hM (fun t i => decide (t = 0 ∧ i = 1))
  simp only [zero_mul, pow_zero] at h0 h1
  have g0 := regret_ge_round0 M 0 1 (by decide)
  have g1 := regret_ge_round0 M 1 0 (by decide)
  -- the round-0 arm law is the same for both sequences
  have hsame : ∀ ℓ ℓ' : LossSeq 2, M.armDist ℓ 0 = M.armDist ℓ' 0 := fun _ _ => rfl
  have hsum : (M.armDist (fun t i => decide (t = 0 ∧ i = 0)) 0 0).toReal +
      (M.armDist (fun t i => decide (t = 0 ∧ i = 0)) 0 1).toReal = 1 := by
    have := (M.armDist (fun t i => decide (t = 0 ∧ i = 0)) 0).tsum_coe
    rw [tsum_fintype, Fin.sum_univ_two] at this
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), this]
    simp
  rw [hsame (fun t i => decide (t = 0 ∧ i = 1)) (fun t i => decide (t = 0 ∧ i = 0))] at g1
  linarith

/-- Regret over `T ≥ 1` rounds is at least the round-0 probability of pulling the arm that loses at round 0. -/
lemma regret_ge_round0' (M : Machine 2) (a b : Fin 2) (hab : a ≠ b) (T : ℕ) (hT : 1 ≤ T) :
    (M.armDist (fun t i => decide (t = 0 ∧ i = a)) 0 a).toReal ≤
      regret M (fun t i => decide (t = 0 ∧ i = a)) T := by
  set ℓ : LossSeq 2 := fun t i => decide (t = 0 ∧ i = a)
  have hE0 : (M.armDist ℓ 0 a).toReal ≤ M.expLoss ℓ 0 := by
    rw [Machine.expLoss]
    have : (M.armDist ℓ 0 a).toReal * ((ℓ 0 a).toNat : ℝ) = (M.armDist ℓ 0 a).toReal := by simp [ℓ]
    rw [← this]
    exact Finset.single_le_sum (f := fun x => (M.armDist ℓ 0 x).toReal * ((ℓ 0 x).toNat : ℝ))
      (fun x _ => by positivity) (Finset.mem_univ a)
  have hB : bestLoss ℓ T ≤ 0 := by
    calc bestLoss ℓ T ≤ cumLoss ℓ T b := bestLoss_le_cumLoss ℓ T b
      _ = 0 := by
        unfold cumLoss
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : t = 0 <;> simp [ℓ, ht, Ne.symm hab]
  have hS : M.expLoss ℓ 0 ≤ ∑ t ∈ Finset.range T, M.expLoss ℓ t :=
    Finset.single_le_sum (f := fun t => M.expLoss ℓ t) (fun t _ => M.expLoss_nonneg ℓ t)
      (Finset.mem_range.mpr (by omega))
  rw [regret]
  linarith

/-- **Negative control for `DZStepAt`:** `DZStepAt 0 0` fails (n = 2, T = 64, q = qOf 0 0 2 64 = 1/32). -/
theorem not_dzstepAt_zero : ¬ DZStepAt 0 0 := by
  intro h
  have hq : qOf 0 0 2 64 = 1 / 32 := by unfold qOf Lam; norm_num
  obtain ⟨M, -, -, hM⟩ := h 2 64 (by norm_num) (by norm_num) (by rw [hq]; norm_num)
    (triv 2 (by norm_num)) (triv_isHomogeneous 2 (by norm_num)) (⌈4 * qOf 0 0 2 64 * 64⌉₊ : ℝ)
    (fun ℓ => regret_le _ _ _)
  have h0 := hM (fun t i => decide (t = 0 ∧ i = 0))
  have h1 := hM (fun t i => decide (t = 0 ∧ i = 1))
  simp only [zero_mul, pow_zero] at h0 h1
  have g0 := regret_ge_round0' M 0 1 (by decide) 64 (by norm_num)
  have g1 := regret_ge_round0' M 1 0 (by decide) 64 (by norm_num)
  have hsame : ∀ ℓ ℓ' : LossSeq 2, M.armDist ℓ 0 = M.armDist ℓ' 0 := fun _ _ => rfl
  have hsum : (M.armDist (fun t i => decide (t = 0 ∧ i = 0)) 0 0).toReal +
      (M.armDist (fun t i => decide (t = 0 ∧ i = 0)) 0 1).toReal = 1 := by
    have := (M.armDist (fun t i => decide (t = 0 ∧ i = 0)) 0).tsum_coe
    rw [tsum_fintype, Fin.sum_univ_two] at this
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), this]
    simp
  rw [hsame (fun t i => decide (t = 0 ∧ i = 1)) (fun t i => decide (t = 0 ∧ i = 0))] at g1
  linarith

/-- Positive control: `DZStepAt`'s guard `n/T ≤ qOf` is satisfiable (`c = 1, k = 0`, `n = 2`, `T = 64`). -/
theorem stepAt_guard_satisfiable : ((2 : ℕ) : ℝ) / ((64 : ℕ) : ℝ) ≤ qOf 1 0 2 64 := by
  unfold qOf Lam; norm_num

/-- **Positive control:** the step's side conditions are jointly satisfiable. -/
theorem step_hyp_satisfiable :
    ((2 : ℕ) : ℝ) / ((16 : ℕ) : ℝ) ≤ (1 / 5 : ℝ) ∧ (1 / 5 : ℝ) * (1 * Lg 2 16 ^ 1) ≤ 1 := by
  refine ⟨by norm_num, ?_⟩
  have h32 : Real.log ((2 : ℕ) * (16 : ℕ) : ℝ) = 5 * Real.log 2 := by
    rw [show ((2 : ℕ) * (16 : ℕ) : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  unfold Lg
  rw [h32]
  nlinarith [Real.log_two_lt_d9]

example (M : Machine 1) (ℓ : LossSeq 1) (T : ℕ) : regret M ℓ T = 0 := regret_one M ℓ T

end Pool.P0161.Tests
