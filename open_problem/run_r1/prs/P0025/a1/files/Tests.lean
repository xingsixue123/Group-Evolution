import Pool.P0025.FixedShare

/-!
# Sanity checks for fixed-share Hedge

* With zero losses the weights stay uniform (`fsw_zero_loss`), so `prob = 1/K` (`prob_zero_loss`).
* The hypotheses of the interval bound are satisfiable (`interval_bound_instance`: `β = 1/2`, `η = 1`, two arms,
  arbitrary nonnegative losses).
* The left-hand side is genuinely a regret on a *sub*-interval: an instance where arm `0` has loss `1` on
  `[0, 10)` and `0` on `[10, 20)`, and arm `1` the reverse; on `[10, 20)` the bound applies with comparator `0`
  (`late_interval`).
-/

open Real Finset

namespace Pool.P0025

lemma fsw_zero_loss {ι : Type*} [Fintype ι] [Nonempty ι] (β η : ℝ) :
    ∀ t i, fsw β η (fun (_ : ℕ) (_ : ι) => (0 : ℝ)) t i = 1 := by
  intro t
  induction t with
  | zero => intro i; rfl
  | succ t ih =>
    intro i
    have hK : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [fsw, ih, mul_zero, exp_zero, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
    ring

lemma prob_zero_loss {ι : Type*} [Fintype ι] [Nonempty ι] (β η : ℝ) (t : ℕ) (i : ι) :
    prob β η (fun (_ : ℕ) (_ : ι) => (0 : ℝ)) t i = 1 / Fintype.card ι := by
  simp [prob, W, fsw_zero_loss]

lemma interval_bound_instance (c : ℕ → Fin 2 → ℝ) (hc : ∀ t i, 0 ≤ c t i) (u d : ℕ) (f : Fin 2) :
    ∑ t ∈ Ico u (u + d), (∑ j, prob (1 / 2) 1 c t j * c t j - c t f) ≤
      (log (2 / (1 / 2)) + 2 * (1 / 2) * d) / 1 +
        1 / 2 * ∑ t ∈ Ico u (u + d), ∑ j, prob (1 / 2) 1 c t j * c t j ^ 2 := by
  have h := fixedShare_interval_regret' (ι := Fin 2) (β := 1 / 2) (η := 1) (by norm_num) (by norm_num)
    (by norm_num) c hc u d f
  simpa using h

/-- Arm `0` loses on `[0,10)`, arm `1` loses on `[10, 20)`. -/
def cSwitch (t : ℕ) (i : Fin 2) : ℝ := if (t < 10) = (i = 0) then 1 else 0

lemma cSwitch_nonneg (t : ℕ) (i : Fin 2) : 0 ≤ cSwitch t i := by
  unfold cSwitch; split_ifs <;> norm_num

lemma cSwitch_late (t : ℕ) (ht : 10 ≤ t) : cSwitch t 0 = 0 := by
  simp [cSwitch, show ¬ t < 10 by omega]

/-- On the late interval `[10, 20)` arm `0` has loss `0`, and the bound controls the algorithm's loss there. -/
lemma late_interval :
    ∑ t ∈ Ico 10 20, ∑ j, prob (1 / 2) 1 cSwitch t j * cSwitch t j ≤
      (log (2 / (1 / 2)) + 2 * (1 / 2) * (10 : ℕ)) / 1 +
        1 / 2 * ∑ t ∈ Ico 10 20, ∑ j, prob (1 / 2) 1 cSwitch t j * cSwitch t j ^ 2 := by
  have h := interval_bound_instance cSwitch cSwitch_nonneg 10 10 0
  have hz : ∑ t ∈ Ico 10 (10 + 10), cSwitch t 0 = 0 :=
    Finset.sum_eq_zero fun t ht => cSwitch_late t (Finset.mem_Ico.1 ht).1
  rw [Finset.sum_sub_distrib, hz, sub_zero] at h
  simpa using h

end Pool.P0025
