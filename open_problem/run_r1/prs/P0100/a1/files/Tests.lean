import Pool.P0100.FreedmanCoins

/-!
# Tests for the Freedman bound on coin sequences

* Positive control: the importance-weighted instance verifies all hypotheses of `freedman_coins`
  (`iwErr_mean`: conditional mean exactly `0`; `iwErr_sq`: second moment `≤ 1/r`), and the tuned bound is
  instantiated at `r = 1/4`, `δ = 1/2`.
* Negative control: without the conditional-mean hypothesis the conclusion fails. For the constant increment
  `D ≡ 1` (conditional mean `1 > 0`, variance budget `0`), `runSum = T` on every coin sequence, so the weight of
  `{runSum ≥ 1}` at `T = 2` is `1 > exp(−1)`, the bound that `freedman_coins` would give with `κ = x = 1`.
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

/-- Negative control: with conditional mean `1 > 0` the tail is `1 > exp(−1)`. -/
theorem neg_control :
    probGe (Pool.P0016.bern (1 / 2) (by norm_num) (by norm_num)) 2
      (fun ω => runSum one 2 ω - 1 * runV (fun _ _ => (0 : ℝ)) 2 ω) (1 / 1) = 1 ∧ exp (-1) < 1 := by
  refine ⟨?_, Real.exp_lt_one_iff.2 (by norm_num)⟩
  unfold probGe
  have h : ∀ ω : Fin 2 → Bool, (1 / 1 : ℝ) ≤ runSum one 2 ω - 1 * runV (fun _ _ => (0 : ℝ)) 2 ω := by
    intro ω; rw [runSum_one, runV_const]; norm_num
  simp only [h, ite_true, mul_one]
  exact sum_wgt _ 2

end Pool.P0100
