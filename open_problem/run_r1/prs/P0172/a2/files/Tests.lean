import Pool.P0172.Round

/-! Tests for `Pool.P0172.Round`: a concrete rounded law, a negative control (rounding is not exact),
and an asleep expert. -/

namespace Pool.P0172.Tests

open Finset

/-- Hedge-like law on three experts, `b = 0` is the meta-arm: `p = (0, 1/3, 2/3)`. -/
noncomputable def p3 : Fin 3 → ℝ := ![0, 1/3, 2/3]

theorem p3_nonneg : ∀ i, 0 ≤ p3 i := by
  intro i; fin_cases i <;> simp [p3] <;> norm_num

theorem p3_sum : ∑ i, p3 i = 1 := by
  simp [p3, Fin.sum_univ_succ]; norm_num

/-- With `N = 2`: `⌊2/3⌋ = 0` on expert 1 and `⌊4/3⌋ = 1` on expert 2, so the meta-arm gets `1/2`. -/
theorem pt_N2 : pt p3 2 0 1 = 0 ∧ pt p3 2 0 2 = 1 / 2 ∧ pt p3 2 0 0 = 1 / 2 := by
  have h1 : ⌊(2 : ℝ) * p3 1⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]; simp [p3]; norm_num
  have h2 : ⌊(2 : ℝ) * p3 2⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by simp [p3]; norm_num)]; simp [p3]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [pt_of_ne (by decide)]; push_cast; rw [h1]; simp
  · rw [pt_of_ne (by decide)]; push_cast; rw [h2]; norm_num
  · have hs := sum_pt (p := p3) (N := 2) (b := 0) (by norm_num) p3_nonneg p3_sum
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hs
    have e1 : pt p3 2 0 (Fin.succ 0) = 0 := by
      rw [pt_of_ne (by decide)]; push_cast; rw [h1]; simp
    have e2 : pt p3 2 0 (Fin.succ (Fin.succ 0)) = 1 / 2 := by
      rw [pt_of_ne (by decide)]; push_cast; rw [h2]; norm_num
    rw [e1, e2] at hs
    linarith

/-- Negative control: the rounded law differs from `p` (rounding is not exact), so the error terms of
`played_loss_diff`, `ix_bias_le` and `ix_second_moment_le` are needed. -/
theorem pt_ne_p : pt p3 2 0 ≠ p3 := by
  intro h
  have := congrFun h 2
  rw [pt_N2.2.1] at this
  simp [p3] at this
  norm_num at this

/-- The played-loss bound at this instance: `|∑ pt ℓ − ∑ p ℓ| ≤ (3 − 1)/2`. -/
example (ℓ : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ ℓ i) (h1 : ∀ i, ℓ i ≤ 1) :
    |∑ i, pt p3 2 0 i * ℓ i - ∑ i, p3 i * ℓ i| ≤ ((3 : ℝ) - 1) / 2 := by
  have := played_loss_diff (b := 0) (N := 2) (by norm_num) p3_nonneg p3_sum ℓ h0 h1
  simpa using this

/-- An asleep expert (`p i = 0`, `i ≠ b`) is never drawn: its rounded mass is 0 (here at `N = 7`). -/
theorem asleep_zero : pt p3 7 1 0 = 0 := pt_eq_zero_of (by decide) (by simp [p3])

/-- The law of the draw at `N = 2`: expert 2 is drawn by exactly one of the two coins. -/
theorem draw_count :
    ∑ u : Fin 2, (if draw p3 2 0 p3_nonneg p3_sum u = 2 then (1 : ℝ) else 0) = 1 := by
  rw [sum_draw_eq (b := 0) p3_nonneg p3_sum (fun j => if j = 2 then (1 : ℝ) else 0)]
  simp only [smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true, nsmul_eq_mul, mul_one]
  have h2 : ⌊(2 : ℝ) * p3 2⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by simp [p3]; norm_num)]; simp [p3]; norm_num
  simp [cnt, h2]

/-! ### Non-vacuity of the coin-model statements and instances of every bound (review issue B3) -/

/-- A uniform PMF on `Fin 2` (from review evidence `P0172_uniform`). -/
noncomputable def ν2 : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => ((2 : ℕ) : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

/-- `ν2` satisfies the uniformity hypothesis `hν`. -/
theorem hν2 : ∀ u : Fin 2, (ν2 u).toReal = 1 / ((2 : ℕ) : ℝ) := by
  intro u
  unfold ν2
  rw [PMF.ofFintype_apply]
  simp [ENNReal.toReal_inv]

example (f : Fin 3 → ℝ) :
    ∑ u : Fin 2, (ν2 u).toReal * f (draw p3 2 0 p3_nonneg p3_sum u) = ∑ i, pt p3 2 0 i * f i :=
  uniform_draw_expect p3_nonneg p3_sum _ hν2 f

/-- The observation mass of expert 2 under the uniform coin is `pt 2 = 1/2`. -/
example : ∑ u : Fin 2, (ν2 u).toReal *
    (if draw p3 2 0 p3_nonneg p3_sum u = 2 then (1 : ℝ) else 0) = 1 / 2 := by
  rw [uniform_draw_mass p3_nonneg p3_sum _ hν2 2, pt_N2.2.1]

example (ℓ : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ ℓ i) (h1 : ∀ i, ℓ i ≤ 1) :
    ∑ i, p3 i * ℓ i * (1/2) / (pt p3 2 0 i + 1/2)
      ≤ (Fintype.card (Fin 3) : ℝ) * ((1:ℝ)/2 + 1 / ((2 : ℕ) : ℝ)) :=
  ix_bias_le (b := 0) (N := 2) (by norm_num) p3_nonneg p3_sum ℓ h0 h1 (γ := 1/2) (by norm_num)

example (ℓ : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ ℓ i) (h1 : ∀ i, ℓ i ≤ 1) :
    ∑ i, p3 i * pt p3 2 0 i * ℓ i ^ 2 / (pt p3 2 0 i + 1/2) ^ 2
      ≤ (Fintype.card (Fin 3) : ℝ) * (1 + 1 / (4 * ((2 : ℕ) : ℝ) * (1/2))) :=
  ix_second_moment_le (b := 0) (N := 2) (by norm_num) p3_nonneg p3_sum ℓ h0 h1 (by norm_num)

example (ℓ : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ ℓ i) (h1 : ∀ i, ℓ i ≤ 1) :
    ∑ i, pt p3 2 0 i * ℓ i ≤ ∑ i, p3 i * (pt p3 2 0 i * ℓ i / (pt p3 2 0 i + 1/2))
      + (Fintype.card (Fin 3) : ℝ) * ((1:ℝ)/2 + 2 / ((2 : ℕ) : ℝ)) :=
  played_le_ix_mean (b := 0) (N := 2) (by norm_num) p3_nonneg p3_sum ℓ h0 h1 (by norm_num)

/-! ### The support versions (review issues B1, C1) -/

/-- With the meta-arm `b = 1`, expert 0 is asleep (`p3 0 = 0`), so `suppB p3 1 = {1, 2}` has 2 elements,
strictly fewer than `card (Fin 3) = 3`: the support bounds are sharper. -/
theorem card_suppB_p3 : (suppB p3 1).card = 2 := by
  have : suppB p3 1 = {1, 2} := by
    ext i; fin_cases i <;> simp [suppB, p3] <;> norm_num
  rw [this]; rfl

example (ℓ : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ ℓ i) (h1 : ∀ i, ℓ i ≤ 1) :
    ∑ i, p3 i * ℓ i * (1/2) / (pt p3 2 1 i + 1/2) ≤ (2 : ℝ) * ((1:ℝ)/2 + 1 / ((2 : ℕ) : ℝ)) := by
  have := ix_bias_le_supp (b := 1) (N := 2) (by norm_num) p3_nonneg p3_sum ℓ h0 h1
    (γ := 1/2) (by norm_num)
  rw [card_suppB_p3] at this; exact_mod_cast this

example (ℓ : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ ℓ i) (h1 : ∀ i, ℓ i ≤ 1) :
    ∑ i, p3 i * pt p3 2 1 i * ℓ i ^ 2 / (pt p3 2 1 i + 1/2) ^ 2
      ≤ (2 : ℝ) * (1 + 1 / (4 * ((2 : ℕ) : ℝ) * (1/2))) := by
  have := ix_second_moment_le_supp (b := 1) (N := 2) (by norm_num) p3_nonneg p3_sum ℓ h0 h1
    (γ := 1/2) (by norm_num)
  rw [card_suppB_p3] at this; exact_mod_cast this

example (ℓ : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ ℓ i) (h1 : ∀ i, ℓ i ≤ 1) :
    |∑ i, pt p3 2 1 i * ℓ i - ∑ i, p3 i * ℓ i| ≤ ((2 : ℝ) - 1) / ((2 : ℕ) : ℝ) := by
  have := played_loss_diff_supp (b := 1) (N := 2) (by norm_num) p3_nonneg p3_sum ℓ h0 h1
  rw [card_suppB_p3] at this; exact_mod_cast this

example (ℓ : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ ℓ i) (h1 : ∀ i, ℓ i ≤ 1) :
    ∑ i, pt p3 2 1 i * ℓ i ≤ ∑ i, p3 i * (pt p3 2 1 i * ℓ i / (pt p3 2 1 i + 1/2))
      + (2 : ℝ) * ((1:ℝ)/2 + 2 / ((2 : ℕ) : ℝ)) := by
  have := played_le_ix_mean_supp (b := 1) (N := 2) (by norm_num) p3_nonneg p3_sum ℓ h0 h1
    (γ := 1/2) (by norm_num)
  rw [card_suppB_p3] at this; exact_mod_cast this

/-- The second-moment identity at this instance. -/
example (ℓ : Fin 3 → ℝ) :
    ∑ u : Fin 2, (1 / ((2 : ℕ) : ℝ)) * ∑ i, p3 i *
        ((if draw p3 2 0 p3_nonneg p3_sum u = i then ℓ i / (pt p3 2 0 i + 1/2) else 0)) ^ 2
      = ∑ i, p3 i * pt p3 2 0 i * ℓ i ^ 2 / (pt p3 2 0 i + 1/2) ^ 2 :=
  ix_second_moment_eq p3_nonneg p3_sum ℓ (1/2)

end Pool.P0172.Tests
