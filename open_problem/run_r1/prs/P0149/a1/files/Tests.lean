import Pool.P0149.IXValue

/-! Tests for the random-value IX lemma: a BASE-meta-arm-shaped instance (selection coin × draw coin, value = the
drawn arm's loss, comparator = the policy loss) satisfies the hypotheses; negative control: without the mean
condition the one-step bound fails; bridge: constant values give P0146's increment. -/

open Real Pool.P0092 Pool.P0092.Tests Pool.P0139 Pool.P0146 Pool.P0149

namespace Pool.P0149.Tests

/-- Two fair coins: the first selects the meta-arm, the second draws one of two arms (losses 1 and 0). -/
noncomputable def ν4 : PMF (Bool × Bool) :=
  PMF.ofFintype (fun _ => (1 : ENNReal) / 4) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    norm_num [ENNReal.div_eq_inv_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

theorem ν4_apply (z : Bool × Bool) : (ν4 z).toReal = 1 / 4 := by
  simp [ν4, PMF.ofFintype_apply]

/-- Selection: the first coin. -/
def obsSel : (s : ℕ) → (Fin s → Bool × Bool) → Bool × Bool → Bool := fun _ _ z => z.1

/-- Observed value: the drawn arm's loss (arm `true` has loss 1, arm `false` loss 0). -/
noncomputable def Ydraw : (s : ℕ) → (Fin s → Bool × Bool) → Bool × Bool → ℝ := fun _ _ z => if z.2 then 1 else 0

/-- Comparator: the policy loss of the uniform draw, `1/2`. -/
noncomputable def ℓpol : (s : ℕ) → (Fin s → Bool × Bool) → ℝ := fun _ _ => 1 / 2

theorem obsMass_sel (s : ℕ) (ω' : Fin s → Bool × Bool) : obsMass ν4 obsSel s ω' = 1 / 2 := by
  simp only [obsMass, ν4_apply, obsSel, Fintype.sum_prod_type, Fintype.sum_bool]; norm_num

/-- The mean condition holds (with equality): `E[1[sel]·Y] = 1/4 = ℓ·P(sel)`. -/
theorem hmean_draw (s : ℕ) (ω' : Fin s → Bool × Bool) :
    ∑ z, (ν4 z).toReal * (if obsSel s ω' z then Ydraw s ω' z else 0) ≤ ℓpol s ω' * obsMass ν4 obsSel s ω' := by
  rw [obsMass_sel]
  simp only [ν4_apply, obsSel, Ydraw, ℓpol, Fintype.sum_prod_type, Fintype.sum_bool]; norm_num

/-- Non-vacuity: the main bound applies to the meta-arm instance. -/
theorem draw_bound (γ L : ℝ) (hγ : 0 < γ) (gate : (s : ℕ) → (Fin s → Bool × Bool) → Bool) (T : ℕ) :
    (∑ ω : Fin T → Bool × Bool, wgt ν4 ω *
        @ite ℝ (StepGood (ixErrV ν4 Ydraw ℓpol obsSel γ) gate (L / (2 * γ)) T ω) (Classical.dec _) 0 1) ≤
      ((T : ℝ) + 1) ^ 2 * exp (-L) := by
  convert prob_not_ixGoodV ν4 Ydraw ℓpol obsSel hγ (fun _ _ z => by unfold Ydraw; split_ifs <;> norm_num)
    (fun _ _ z => by unfold Ydraw; split_ifs <;> norm_num) (fun _ _ => by unfold ℓpol; norm_num)
    hmean_draw gate L T

/-- **Negative control: the mean condition is needed.** Always observed (`p = 1`), value `1`, comparator `0`:
`E[1[obs]·Y] = 1 > 0 = ℓ·p`, and the one-step exponential moment is `exp(2γ/(1+γ)) > 1` (here `γ = 1`). -/
theorem step_fails_without_mean :
    1 < ∑ z, (fair z).toReal *
      exp (2 * 1 * ixErrV fair (fun _ _ _ => (1 : ℝ)) (fun _ _ => 0) (fun _ _ _ => true) 1 0 (Fin.snoc Fin.elim0 z)) := by
  have h1 : (fair true).toReal + (fair false).toReal = 1 := by
    have := sum_toReal_one fair; rwa [Fintype.sum_bool] at this
  have hm : ∀ (s : ℕ) (ω' : Fin s → Bool), obsMass fair (fun _ _ _ => true) s ω' = 1 := by
    intro s ω'; simp only [obsMass, ite_true, mul_one, Fintype.sum_bool]; exact h1
  simp only [ixErrV, ixEstV, Fin.init_snoc, Fin.snoc_last, ite_true, hm, Fintype.sum_bool]
  rw [← add_mul, h1]
  norm_num

/-- Bridge control: constant values reproduce P0146's `ixErr` on the selection instance. -/
theorem bridge_example (γ : ℝ) :
    ixErrV ν4 (fun _ _ _ => (1 / 2 : ℝ)) ℓpol obsSel γ = ixErr ν4 ℓpol obsSel γ :=
  ixErrV_const ν4 ℓpol obsSel γ

end Pool.P0149.Tests
