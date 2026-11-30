-- evidence: other Pool.P0172.uniform_draw_expect
import Pool.P0172.Tests

open Pool.P0172 Pool.P0172.Tests

noncomputable def ν2 : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => ((2 : ℕ) : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

/-- A uniform PMF on `Fin 2` satisfies `hν` (so `uniform_draw_expect` is not vacuous). -/
theorem hν2 : ∀ u : Fin 2, (ν2 u).toReal = 1 / ((2 : ℕ) : ℝ) := by
  intro u
  unfold ν2
  rw [PMF.ofFintype_apply]
  simp [ENNReal.toReal_inv]

example (f : Fin 3 → ℝ) :
    ∑ u : Fin 2, (ν2 u).toReal *
      f (draw p3 2 0 p3_nonneg p3_sum u) = ∑ i, pt p3 2 0 i * f i :=
  uniform_draw_expect p3_nonneg p3_sum _ hν2 f

example (ℓ : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ ℓ i) (h1 : ∀ i, ℓ i ≤ 1) :
    ∑ i, p3 i * ℓ i * (1/2) / (pt p3 2 0 i + 1/2) ≤ (Fintype.card (Fin 3) : ℝ) * ((1:ℝ)/2 + 1 / ((2 : ℕ) : ℝ)) :=
  ix_bias_le (b := 0) (N := 2) (by norm_num) p3_nonneg p3_sum ℓ h0 h1 (γ := 1/2) (by norm_num)
