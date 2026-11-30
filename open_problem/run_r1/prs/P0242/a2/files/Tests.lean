import Pool.P0242.ActOcc
import Pool.P0240.Tests
import Pool.P0225.Rho
import Pool.P0226.Tests

/-!
# Tests (P0194's instance `par` with P0225's self-rounding ALG `ρ⋆` (`ε = 1/2`): `η = 1`, `L = 1`, `N = 2`, `G = 1`, `γ = 1`, `wE = 1/4`)
-/

namespace Pool.P0242.Tests

open Pool.P0194 Pool.P0194.Tests Pool.P0212 Pool.P0242

/-- **Instantiation check of `htrue_sl`** with P0240's good-event path as witness, on an interval running past the
horizon (`T = 2`, `[0, 5)`, `κ = 1/2`, `Lt = 5`). At these numbers the inequality holds on every path
(`Σ aPt ≤ 2 < 10 = Lt/κ`), so this checks only that the hypotheses can be supplied and the truncation step runs. -/
theorem htrue_past_T (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))).K → Fin 1 → Bool)
    (rc0 : RC (Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)))) :
    ∃ ω : ℕ → RC (Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))),
      ∑ u ∈ Finset.Ico 0 5, Pool.P0242.aPt par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ ω ωs φ 2 u ≤
        ∑ u ∈ Finset.Ico 0 5, (Pool.P0225.AR par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ ω ωs φ 2 u +
          slT par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ ω ωs φ 2 rc0 (1 / 2) u) + 5 / (1 / 2) := by
  obtain ⟨ω', hω'⟩ := Pool.P0240.Tests.good_nonempty ℓ ωs φ rc0
  refine ⟨Pool.P0203.extD _ rc0 ω', ?_⟩
  have hpre : Pool.P0203.pre _ (Pool.P0203.extD _ rc0 ω') 2 = ω' := by
    funext i; simp [Pool.P0203.pre, Pool.P0203.extD]; intro h; omega
  exact htrue_sl par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ (Pool.P0203.extD _ rc0 ω') ωs φ 2 rc0 (by norm_num)
    (by norm_num) (by norm_num) (by rw [hpre]; exact hω') 0 5 (by norm_num)

/-- The slack term vanishes after the horizon (truncation) and is nonnegative. -/
theorem slT_after (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))).K → Fin 1 → Bool)
    (rc0 : RC (Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))))
    (ω : ℕ → RC (Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)))) :
    slT par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ ω ωs φ 2 rc0 (1 / 2) 3 = 0 ∧
      0 ≤ slT par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ ω ωs φ 2 rc0 (1 / 2) 0 := by
  refine ⟨by unfold slT; simp, slT_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0⟩


open Pool.P0050 Pool.P0203.Tests in
/-- **Joint satisfiability of `actHyp_occ`'s non-event hypotheses** on P0203's `parL` (`η = 1`, `L = 1`, `N = 2`,
`G = 1`, `γ = 1`, `wE = 1/4`, `T = 2`), with the occupancy parameters of P0222's tests (`xmin = 1/2`, `M = 2`,
`ρ = n = T' = 1`, `Θ = 0`) and `κ = 1/2`: every hypothesis except the good events and `Fits` is discharged (the good
events are hypotheses here, as in P0226's test of `actHyp_alg`; their probabilities are bounded by P0203, P0216, P0220
and P0227). The conclusion is used through its `hlo` field (`lo_occ_all`) and its `hL` field (`learner_sl`). -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (Pool.P0225.withAlgG parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))).K → Fin 1 → Bool)
    (rc0 : RC (Pool.P0225.withAlgG parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))))
    (ω : ℕ → RC (Pool.P0225.withAlgG parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))))
    (hS : ∀ f, Pool.P0158.GoodV (Pool.P0203.DS (Pool.P0225.withAlgG parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))) ℓ ωs φ rc0 f)
      (Pool.P0203.gateS (Pool.P0225.withAlgG parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))) ℓ ωs φ rc0 f)
      (Pool.P0203.rS (Pool.P0225.withAlgG parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))) f)
      (Pool.P0158.rmax1 (Pool.P0203.rS (Pool.P0225.withAlgG parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))) f)) 1 2
      (Pool.P0203.pre _ ω 2))
    (hfit : ∀ u, u < 2 → Pool.P0176.Fits (Pool.P0225.withAlgG parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))).Lv
      (Pool.P0225.withAlgG parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))).sl (sp (Pool.P0225.withAlgG parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))) ℓ ω ωs φ u))
    (hB : Pool.P0158.GoodV (Pool.P0216.DB (Pool.P0225.withAlgG parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))) ℓ rc0) (fun _ _ => true)
      (fun _ => (Pool.P0225.withAlgG parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))).cB)
      (Pool.P0158.rmax1 (fun _ => (Pool.P0225.withAlgG parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))).cB)) 1 2 (Pool.P0203.pre _ ω 2))
    (hX : ∀ x, Pool.P0146.IXGood (Pool.P0203.nuD (Pool.P0225.withAlgG parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))) isLaw_parL
      (by decide)) (Pool.P0231.lossX parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ x)
      (Pool.P0231.obsX parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ ωs φ rc0 (some x)) (1 / 4 * 1)
      (Pool.P0231.gateX parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ ωs φ rc0 x) 1 2 (Pool.P0203.pre _ ω 2))
    (hXm : Pool.P0149.StepGood (Pool.P0149.ixErrV (Pool.P0203.nuD (Pool.P0225.withAlgG parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)))
      isLaw_parL (by decide)) (Pool.P0231.YB parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ rc0)
      (Pool.P0231.bPolX parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ rc0)
      (Pool.P0231.obsX parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ ωs φ rc0 none) (1 / 4 * 1)) (fun _ _ => true)
      (1 / (2 * (1 / 4 * 1))) 2 (Pool.P0203.pre _ ω 2))
    (hA : Pool.P0149.StepGood (Pool.P0240.DT parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ ωs φ rc0 (1 / 2))
      (fun _ _ => true) (1 / (1 / 2)) 2 (Pool.P0203.pre _ ω 2)) : True := by
  have H := actHyp_occ parL 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ ω ωs φ 2 rc0 (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) isLaw_parL (by decide) one_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun σ V ch bit => Pool.P0225.abs_ρStar_le 1 1 2 1 1 (1 / 4) (1 / 2) (by norm_num) (by norm_num) σ V ch bit) one_pos (by norm_num) (by norm_num)
    (by norm_num) (show (0 : ℝ) ≤ 4 by norm_num)
    (Ls := 1) (Lb := 1) (Lc := 1) (Lt := 1) (κ := 1 / 2) (xmin := 1 / 2) (M := 2) (ρ := 1) (nn := 1) (TT := 1)
    (Θ := 0) zero_le_one zero_le_one zero_le_one zero_le_one (by norm_num) (by norm_num) (by norm_num)
    (fun _ => show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by simp [Pool.P0225.withAlgG]) (fun i _ => by simp [Pool.P0225.withAlgG]) (by simp [Pool.P0191.xrN, Pool.P0225.withAlgG])
    (fun i hi => by
      have : ¬ i < 1 := by omega
      simp [Pool.P0191.xrN, Pool.P0225.withAlgG, this])
    (fun _ => by simp [Pool.P0225.withAlgG]) hS hfit hB hX hXm hA
  have _hlo := H.hlo
  have _hL := H.hL
  trivial

end Pool.P0242.Tests
