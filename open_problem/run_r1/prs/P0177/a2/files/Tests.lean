import Pool.P0177.Round

/-! Tests for the rounding lemma: `ι = Fin 3`, meta-arm `b = 0`, `p = (1/2, 1/3, 1/6)`, `N = 4`. -/

open Finset Pool.P0177

namespace Pool.P0177.Tests

noncomputable def p3 : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]

lemma p3_nonneg : ∀ i, 0 ≤ p3 i := by intro i; fin_cases i <;> norm_num [p3]

lemma p3_sum : ∑ i, p3 i = 1 := by simp [p3, Fin.sum_univ_three]; norm_num

lemma cnt1 : cnt p3 4 1 = 1 := by
  unfold cnt; rw [Nat.floor_eq_iff (by norm_num [p3])]; norm_num [p3]

lemma cnt2 : cnt p3 4 2 = 0 := by
  unfold cnt; rw [Nat.floor_eq_iff (by norm_num [p3])]; norm_num [p3]

lemma erase0 : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide

lemma kc0 : kc p3 4 0 0 = 3 := by
  simp only [kc, if_true, erase0]
  rw [Finset.sum_pair (by decide), cnt1, cnt2]
  rfl

/-- The rounded law is `(3/4, 1/4, 0)`. -/
theorem rnd_vals : rnd p3 4 0 0 = 3 / 4 ∧ rnd p3 4 0 1 = 1 / 4 ∧ rnd p3 4 0 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [rnd, kc0]
  · simp [rnd, kc, cnt1]
  · simp [rnd, kc, cnt2]

/-- It is a distribution (positive control of `sum_rnd`). -/
example : ∑ i, rnd p3 4 0 i = 1 := sum_rnd 0 (by norm_num) p3_nonneg p3_sum

/-- **Negative control**: plain flooring (no remainder put on the meta-arm) is not a distribution:
`(⌊4·1/2⌋ + ⌊4·1/3⌋ + ⌊4·1/6⌋)/4 = 3/4`. -/
theorem floor_only_not_dist : ∑ i, (cnt p3 4 i : ℝ) / 4 ≠ 1 := by
  have cnt0 : cnt p3 4 0 = 2 := by
    unfold cnt; rw [Nat.floor_eq_iff (by norm_num [p3])]; norm_num [p3]
  simp only [Fin.sum_univ_three, cnt0, cnt1, cnt2]
  norm_num

/-- **Negative control for the `1/N` term of `ix_bias`**: index `2` has `p = 1/6 > 0` but rounded mass `0`, so with
loss `1` its IX bias term is `1/6` for every `γ`; at `γ = 1/100` this exceeds `|ι|·γ = 3/100`. -/
theorem ix_bias_needs_N_term :
    (3 : ℝ) * (1 / 100) < ∑ i, p3 i * 1 * ((1 / 100 : ℝ) / (rnd p3 4 0 i + 1 / 100)) := by
  obtain ⟨h0, h1, h2⟩ := rnd_vals
  rw [Fin.sum_univ_three, h0, h1, h2]
  norm_num [p3]

/-- Positive instance of `ix_bias` on the same data (bound `3·(γ + 1/4)`). -/
example : ∑ i, p3 i * 1 * ((1 / 100 : ℝ) / (rnd p3 4 0 i + 1 / 100)) ≤ 3 * (1 / 100 + 1 / 4) := by
  have := ix_bias 0 (N := 4) (by norm_num) p3_nonneg p3_sum (fun _ => 1) (fun _ => by norm_num)
    (fun _ => le_rfl) (γ := 1 / 100) (by norm_num)
  simpa using this

/-- The coin realization: some map `Fin 4 → Fin 3` has fibres of sizes `3, 1, 0`. -/
example : ∃ dr : Fin 4 → Fin 3, ∀ i, (univ.filter fun c => dr c = i).card = kc p3 4 0 i :=
  exists_draw 0 p3_nonneg p3_sum

/-- Positive instance of `played_loss` on the same data (losses `ℓ = (0, 1, 1)`, bound `(3 − 1)/4`). -/
example : |∑ i, (rnd p3 4 0 i - p3 i) * (![0, 1, 1] : Fin 3 → ℝ) i| ≤ ((Fintype.card (Fin 3) : ℝ) - 1) / 4 :=
  played_loss 0 (N := 4) (by norm_num) p3_nonneg p3_sum _ (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num)

/-- Positive instance of `second_moment` on the same data (losses `1`, `γ = 1/100`). -/
example : ∑ i, p3 i * (1 : ℝ) ^ 2 * (rnd p3 4 0 i / (rnd p3 4 0 i + 1 / 100) ^ 2) ≤
    (Fintype.card (Fin 3) : ℝ) * (1 + 1 / ((4 : ℕ) * (1 / 100))) :=
  second_moment 0 (N := 4) (by norm_num) p3_nonneg p3_sum (fun _ => 1) (fun _ => by norm_num)
    (fun _ => le_rfl) (γ := 1 / 100) (by norm_num)

end Pool.P0177.Tests
