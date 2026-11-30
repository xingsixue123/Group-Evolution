import Pool.P0025.FixedShare

/-!
# Sanity checks for fixed-share Hedge

* With zero losses the weights stay uniform (`fsw_zero_loss`), so `prob = 1/K` (`prob_zero_loss`).
* The hypotheses of the interval bound are satisfiable (`interval_bound_instance`: `β = 1/2`, `η = 1`, two arms,
  arbitrary nonnegative losses).
* `late_interval`: a satisfiability instance only. With `β = 1/2`, `η = 1` the share term `2βd/η = d` already
  dominates the left side, so this test does not show that the bound is informative.
* `late_interval_informative`: an informative control. Arm `0` has loss `1` on `[0, 1000)` and `0` on
  `[1000, 2000)`, and arm `1` the reverse. With `β = 1/1000` and `η = 1/10`, the algorithm's own loss on the late
  interval `[1000, 2000)` is at most `150`, well below the trivial bound `d = 1000`.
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

/-- Satisfiability instance on the late interval `[10, 20)` (trivially true with these parameters, see the module
docstring). -/
lemma late_interval :
    ∑ t ∈ Ico 10 20, ∑ j, prob (1 / 2) 1 cSwitch t j * cSwitch t j ≤
      (log (2 / (1 / 2)) + 2 * (1 / 2) * (10 : ℕ)) / 1 +
        1 / 2 * ∑ t ∈ Ico 10 20, ∑ j, prob (1 / 2) 1 cSwitch t j * cSwitch t j ^ 2 := by
  have h := interval_bound_instance cSwitch cSwitch_nonneg 10 10 0
  have hz : ∑ t ∈ Ico 10 (10 + 10), cSwitch t 0 = 0 :=
    Finset.sum_eq_zero fun t ht => cSwitch_late t (Finset.mem_Ico.1 ht).1
  rw [Finset.sum_sub_distrib, hz, sub_zero] at h
  simpa using h

/-- Arm `0` loses on `[0, 1000)`, arm `1` loses on `[1000, 2000)`. -/
def cLong (t : ℕ) (i : Fin 2) : ℝ := if (t < 1000) = (i = 0) then 1 else 0

lemma log_two_thousand_lt : log (2000 : ℝ) < 8 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have h8 : exp (8 : ℝ) = exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h8]
  calc (2000 : ℝ) < 2.7182818283 ^ 8 := by norm_num
    _ < exp 1 ^ 8 := by gcongr

/-- Informative control: on `[1000, 2000)` the comparator arm `0` has loss `0`, and the fixed-share algorithm
(`β = 1/1000`, `η = 1/10`) loses at most `150 < 1000 = d` there. -/
lemma late_interval_informative :
    ∑ t ∈ Ico 1000 2000, ∑ j, prob (1 / 1000) (1 / 10) cLong t j * cLong t j ≤ 150 := by
  have h := fixedShare_interval_regret_bounded (ι := Fin 2) (β := 1 / 1000) (η := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) cLong
    (fun t i => by unfold cLong; split_ifs <;> norm_num)
    (fun t i => by unfold cLong; split_ifs <;> norm_num) 1000 1000 0
  have hz : ∑ t ∈ Ico 1000 (1000 + 1000), cLong t 0 = 0 :=
    Finset.sum_eq_zero fun t ht => by
      simp [cLong, show ¬ t < 1000 by have := (Finset.mem_Ico.1 ht).1; omega]
  rw [Finset.sum_sub_distrib, hz, sub_zero] at h
  have hl : log ((Fintype.card (Fin 2) : ℝ) / (1 / 1000)) < 8 := by
    have : (Fintype.card (Fin 2) : ℝ) / (1 / 1000) = 2000 := by simp; norm_num
    rw [this]; exact log_two_thousand_lt
  have hlt : (log ((Fintype.card (Fin 2) : ℝ) / (1 / 1000)) + 2 * (1 / 1000) * ((1000 : ℕ) : ℝ)) / (1 / 10)
      + 1 / 10 / 2 * ((1000 : ℕ) : ℝ) ≤ 150 := by
    push_cast; linarith
  have e : (1000 : ℕ) + 1000 = 2000 := rfl
  rw [e] at h
  linarith

end Pool.P0025
