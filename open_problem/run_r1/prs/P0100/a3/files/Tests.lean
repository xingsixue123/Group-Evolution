import Pool.P0100.FreedmanCoins

/-!
# Tests for the Freedman bound on coin sequences

* Positive control: the importance-weighted instance verifies all hypotheses of `freedman_coins`
  (`iwErr_mean`: conditional mean exactly `0`; `iwErr_sq`: second moment `≤ 1/r`), and the tuned bound is
  instantiated at `r = 1/4`, `δ = 1/2`.
* Negative control (`neg_control`), isolating the conditional-mean hypothesis: `D ≡ 1`, variance budget `vD ≡ 1`,
  `κ = 1/2`, `T = 4`, `x = 1`. The bound hypothesis (`κ·D = 1/2 ≤ 1`) and the variance hypothesis (second moment
  `1 ≤ 1`) hold and are proved inside the statement; only the conditional mean (`1 > 0`) violates its hypothesis.
  The tail weight is `1 > exp(−1)`, so the conclusion of `freedman_coins` fails.
* Positive control for `iw_over_tuned` at `r = 1/4`, `δ = 1/2`.
-/

open Real Pool.P0092

namespace Pool.P0100

/-- Positive control: the tuned importance-weighted bound at `r = 1/4`, `δ = 1/2`. -/
example (c : ℕ → ℝ) (hc : ∀ s, 0 ≤ c s ∧ c s ≤ 1) (T : ℕ) (hT : (1 / 4 : ℝ) * Real.log (1 / (1 / 2)) ≤ T) :
    probGe (Pool.P0016.bern (1 / 4) (by norm_num) (by norm_num)) T (runSum (iwErr (1 / 4) c) T)
      (2 * Real.sqrt (T * Real.log (1 / (1 / 2)) / (1 / 4))) ≤ 1 / 2 :=
  iw_under_tuned (by norm_num) (by norm_num) c hc T (by norm_num) (by norm_num) hT

/-- The constant increment `1`. -/
def one : (s : ℕ) → (Fin (s + 1) → Bool) → ℝ := fun _ _ => 1

lemma runSum_one : ∀ t (ω : Fin t → Bool), runSum one t ω = t := by
  intro t
  induction t with
  | zero => intro ω; simp [runSum]
  | succ t ih => intro ω; simp only [runSum, ih, one]; push_cast; ring

/-- Negative control isolating the conditional-mean hypothesis: increment `D ≡ 1`, variance budget `vD ≡ 1`,
`κ = 1/2`, `T = 4`, `x = 1`. The bound hypothesis (`κ·D = 1/2 ≤ 1`) and the variance hypothesis (second moment
`1 ≤ 1`) hold; only the conditional-mean hypothesis fails (mean `1 > 0`). The tail weight is `1 > exp(−1)`, so the
conclusion of `freedman_coins` fails. -/
theorem neg_control :
    (∀ s (ω : Fin s → Bool) z, (1 / 2 : ℝ) * one s (Fin.snoc ω z) ≤ 1) ∧
    (∀ s (ω : Fin s → Bool), ∑ z, (Pool.P0016.bern (1 / 2) (by norm_num) (by norm_num) z).toReal *
        one s (Fin.snoc ω z) ^ 2 ≤ (fun _ _ => (1 : ℝ)) s ω) ∧
    (∀ s (ω : Fin s → Bool), 0 < ∑ z, (Pool.P0016.bern (1 / 2) (by norm_num) (by norm_num) z).toReal *
        one s (Fin.snoc ω z)) ∧
    probGe (Pool.P0016.bern (1 / 2) (by norm_num) (by norm_num)) 4
      (fun ω => runSum one 4 ω - (1 / 2) * runV (fun _ _ => (1 : ℝ)) 4 ω) (1 / (1 / 2)) = 1 ∧
    exp (-1) < 1 := by
  refine ⟨fun s ω z => by simp [one]; norm_num, ?_, ?_, ?_, Real.exp_lt_one_iff.2 (by norm_num)⟩
  · intro s ω
    simp only [one, one_pow, mul_one]
    rw [sum_toReal_one]
  · intro s ω
    simp only [one, mul_one]
    rw [sum_toReal_one]; norm_num
  · unfold probGe
    have h : ∀ ω : Fin 4 → Bool, (1 / (1 / 2) : ℝ) ≤
        runSum one 4 ω - (1 / 2) * runV (fun _ _ => (1 : ℝ)) 4 ω := by
      intro ω; rw [runSum_one, runV_const]; norm_num
    simp only [h, ite_true, mul_one]
    exact sum_wgt _ 4

/-- Positive control for the tuned overestimation bound at `r = 1/4`, `δ = 1/2`. -/
example (c : ℕ → ℝ) (hc : ∀ s, 0 ≤ c s ∧ c s ≤ 1) (T : ℕ) (hT : Real.log (1 / (1 / 2)) ≤ (1 / 4 : ℝ) * T) :
    probGe (Pool.P0016.bern (1 / 4) (by norm_num) (by norm_num)) T
      (runSum (fun s ω => -iwErr (1 / 4) c s ω) T)
      (2 * Real.sqrt (T * Real.log (1 / (1 / 2)) / (1 / 4))) ≤ 1 / 2 :=
  iw_over_tuned (by norm_num) (by norm_num) c hc T (by norm_num) (by norm_num) hT

end Pool.P0100
