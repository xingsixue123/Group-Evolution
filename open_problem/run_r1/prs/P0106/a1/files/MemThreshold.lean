import Pool.Prelude
import Pool.P0001.Model

/-!
# Below `log₂ n − 1` bits of memory, the regret is linear

A machine with `|State| ≤ n / 2` states has regret at least `T / 2` on some loss sequence in
which one arm has loss `0` and every other arm has loss `1` at every round. The reason: at each
round, the chance of pulling the good arm `j` is at most `∑ s, act t s j`, and these bounds
sum to `|State|` over `j`. This holds for every machine of `P0001`, including the free clock.
-/

open scoped ENNReal

namespace Pool.P0106

open Pool.P0001

/-- The loss sequence in which arm `j` has loss `0` and every other arm loss `1`, at every round. -/
def oneGood {n : ℕ} (j : Fin n) : LossSeq n := fun _ i => decide (i ≠ j)

lemma cumLoss_oneGood_self {n : ℕ} (j : Fin n) (T : ℕ) : cumLoss (oneGood j) T j = 0 := by
  simp [cumLoss, oneGood]

lemma bestLoss_oneGood {n : ℕ} (j : Fin n) (T : ℕ) : bestLoss (oneGood j) T = 0 :=
  le_antisymm ((bestLoss_le_cumLoss _ T j).trans (cumLoss_oneGood_self j T).le)
    (bestLoss_nonneg _ T)

lemma sum_toReal_pmf {α : Type} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top _ a)]
  rw [← tsum_fintype (L := .unconditional _) (fun a => p a), PMF.tsum_coe, ENNReal.toReal_one]

/-- Expected loss at round `t` on `oneGood j`: one minus the chance of pulling `j`. -/
lemma expLoss_oneGood {n : ℕ} (M : Machine n) (j : Fin n) (t : ℕ) :
    M.expLoss (oneGood j) t = 1 - (M.armDist (oneGood j) t j).toReal := by
  have h1 := sum_toReal_pmf (M.armDist (oneGood j) t)
  rw [Machine.expLoss, ← h1, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have hj : ((oneGood j t j).toNat : ℝ) = 0 := by simp [oneGood]
  rw [hj, mul_zero, add_zero, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun a ha => ?_
  have : a ≠ j := Finset.ne_of_mem_erase ha
  simp [oneGood, this]

/-- The chance of pulling `j` is at most the total `act`-mass on `j` over all states. -/
lemma armDist_le_sum_act {n : ℕ} (M : Machine n) (ℓ : LossSeq n) (t : ℕ) (j : Fin n) :
    M.armDist ℓ t j ≤ ∑ s, M.act t s j := by
  rw [Machine.armDist, PMF.bind_apply, tsum_fintype (L := .unconditional _)]
  exact Finset.sum_le_sum fun s _ => mul_le_of_le_one_left (zero_le) (PMF.coe_le_one _ s)

/-- Summed over the good arm, the chances of pulling it are at most the number of states. -/
lemma sum_armDist_oneGood_le {n : ℕ} (M : Machine n) (t : ℕ) :
    ∑ j, (M.armDist (oneGood j) t j).toReal ≤ Fintype.card M.State := by
  have hle : ∀ j, (M.armDist (oneGood j) t j).toReal ≤ ∑ s, (M.act t s j).toReal := by
    intro j
    rw [← ENNReal.toReal_sum (fun s _ => PMF.apply_ne_top _ j)]
    exact ENNReal.toReal_mono
      (ENNReal.sum_ne_top.2 fun s _ => PMF.apply_ne_top _ j) (armDist_le_sum_act M _ t j)
  calc ∑ j, (M.armDist (oneGood j) t j).toReal ≤ ∑ j, ∑ s, (M.act t s j).toReal :=
        Finset.sum_le_sum fun j _ => hle j
    _ = ∑ s, ∑ j, (M.act t s j).toReal := Finset.sum_comm
    _ = ∑ _s : M.State, (1 : ℝ) := Finset.sum_congr rfl fun s _ => sum_toReal_pmf _
    _ = Fintype.card M.State := by simp

/-- Averaged over the good arm, the regret is at least `T·(1 − |State|/n)`. -/
lemma sum_regret_oneGood_ge {n : ℕ} (M : Machine n) (T : ℕ) :
    (T : ℝ) * (n - Fintype.card M.State) ≤ ∑ j, regret M (oneGood j) T := by
  have hreg : ∀ j : Fin n, regret M (oneGood j) T =
      ∑ t ∈ Finset.range T, (1 - (M.armDist (oneGood j) t j).toReal) := by
    intro j
    rw [regret, bestLoss_oneGood, sub_zero]
    exact Finset.sum_congr rfl fun t _ => expLoss_oneGood M j t
  simp_rw [hreg]
  rw [Finset.sum_comm]
  calc (T : ℝ) * (n - Fintype.card M.State)
      = ∑ _t ∈ Finset.range T, ((n : ℝ) - Fintype.card M.State) := by simp; ring
    _ ≤ ∑ t ∈ Finset.range T, ∑ j, (1 - (M.armDist (oneGood j) t j).toReal) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Finset.sum_sub_distrib]
        have := sum_armDist_oneGood_le M t
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        linarith

/-- **Linear regret below `log₂ n` bits.** For every machine on `n ≥ 1` arms and every horizon
`T` there is a loss sequence (one arm with loss `0`, all others with loss `1`) on which the regret
is at least `T·(1 − |State|/n)`. -/
theorem exists_regret_ge {n : ℕ} [NeZero n] (M : Machine n) (T : ℕ) :
    ∃ ℓ : LossSeq n, (T : ℝ) * (1 - Fintype.card M.State / n) ≤ regret M ℓ T := by
  by_contra h
  push Not at h
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hsum := sum_regret_oneGood_ge M T
  have hlt : ∑ j : Fin n, regret M (oneGood j) T <
      ∑ _j : Fin n, (T : ℝ) * (1 - Fintype.card M.State / n) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h (oneGood j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have : (n : ℝ) * ((T : ℝ) * (1 - Fintype.card M.State / n)) =
      (T : ℝ) * (n - Fintype.card M.State) := by
    field_simp
  linarith

/-- **Memory threshold.** A machine with at most `log₂ n − 1` bits of memory (that is, at most
`n / 2` states) has regret at least `T / 2` on some oblivious loss sequence, for every horizon `T`. -/
theorem exists_regret_ge_half {n : ℕ} [NeZero n] (M : Machine n)
    (hM : M.memBits ≤ Real.logb 2 n - 1) (T : ℕ) :
    ∃ ℓ : LossSeq n, (T : ℝ) / 2 ≤ regret M ℓ T := by
  obtain ⟨ℓ, hℓ⟩ := exists_regret_ge M T
  refine ⟨ℓ, le_trans ?_ hℓ⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hS : (0 : ℝ) < Fintype.card M.State := by
    have : Nonempty M.State := by
      obtain ⟨s, -⟩ := M.init.support_nonempty
      exact ⟨s⟩
    exact_mod_cast Fintype.card_pos
  -- `log₂ |S| ≤ log₂ n − 1 = log₂ (n/2)` gives `|S| ≤ n/2`
  have hcard : (Fintype.card M.State : ℝ) ≤ n / 2 := by
    have h2 : Real.logb 2 n - 1 = Real.logb 2 ((n : ℝ) / 2) := by
      rw [Real.logb_div hn.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
    rw [Machine.memBits, h2] at hM
    exact (Real.logb_le_logb (by norm_num) hS (by positivity)).1 hM
  have hratio : (Fintype.card M.State : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn]; linarith
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  nlinarith

end Pool.P0106
