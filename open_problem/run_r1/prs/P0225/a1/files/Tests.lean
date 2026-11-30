import Pool.P0225.Rho
import Pool.P0194.Tests
import Pool.P0212.Tests

namespace Pool.P0225.Tests

open Pool.P0225 Pool.P0212 Pool.P0194 Pool.P0194.Tests Pool.P0019 Pool.P0089

/-- Bridge (positive control): P0212's concrete instance `parA` is `withAlgG` with the draw-blind rule. -/
example : Pool.P0212.Tests.parA = withAlgG par 1 1 1 1 1 (1 / 4) (fun _ _ _ _ => 0) := rfl

/-- The instance with the concrete self-rounding rule (`η = 1`, `L = 1`, `N = G = 1`, `γ = 1`, `wE = 1/4 = par.wE`,
grid `ε = 1/8`). -/
noncomputable abbrev parS : ParD 2 (Fin 1) :=
  withAlgG par 1 1 1 1 1 (1 / 4) (ρStar 1 1 1 1 1 (1 / 4) (1 / 8))

/-- Copy `0` (sampled) is active at round 0 of the run with the self-rounding ALG. -/
theorem active0S (ℓ : Pool.P0001.LossSeq 2) (ω : ℕ → RC parS) (φ : ℕ → ℕ → ℕ → Fin parS.K → Fin 1 → Bool) :
    (0 : Fin 1) ∈ active parS ℓ ω (fun _ => true) φ 0 := by
  simp [active, sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit,
    Pool.P0065.newAtT, Pool.P0095.members, withAlgG]

/-- **`learner_hyp` with the self-rounding rule, copy expert, `L = 1`, horizon 2.** Round 0 is an exploitation round
(copy 0 active), round 1 a BASE round; the rule's bound `|ρ⋆| ≤ ε` discharges the perturbation hypothesis. -/
example (ℓ : Pool.P0001.LossSeq 2) (ω : ℕ → RC parS) (φ : ℕ → ℕ → ℕ → Fin parS.K → Fin 1 → Bool)
    (h1 : (ω 1).1 = none) :=
  learner_hyp par 1 1 1 1 1 (1 / 4) (ρStar 1 1 1 1 1 (1 / 4) (1 / 8)) ℓ ω (fun _ => true) φ 2 one_pos
    (δ := 1 / 8) (by norm_num) (fun σ V ch bit => abs_ρStar_le 1 1 1 1 1 (1 / 4) (1 / 8) (by norm_num)
      (by norm_num) σ V ch bit)
    (by norm_num) (some 0) 0 2 (by norm_num) le_rfl (fun u _ hu hg => by
      interval_cases u
      · simpa [presOf] using active0S ℓ ω φ
      · simp [gE, h1, isE] at hg)

/-- What an exploitation round writes as perturbation is the rule's value on the round's draw and loss bit. -/
example (ℓ : Pool.P0001.LossSeq 2) (ω : ℕ → RC parS) (φ : ℕ → ℕ → ℕ → Fin parS.K → Fin 1 → Bool)
    (h0 : (ω 0).1 = some none) :=
  (sA_written par 1 1 1 1 1 (1 / 4) (ρStar 1 1 1 1 1 (1 / 4) (1 / 8)) ℓ ω (fun _ => true) φ (u := 0)
    (by simp [h0, isE])).2.2.2

/-- Negative control: with nobody awake the self-rounding perturbation is `0` (no grid correction is needed). -/
theorem selfRho_asleep (ε η : ℝ) (w c' : Fin 2 → ℝ) : selfRho ε w (fun _ => false) η c' = 0 := by
  have h0 : awakeMass w (fun _ : Fin 2 => false) = 0 := by simp [awakeMass]
  simp [selfRho, logFac, h0]

/-- Positive control of the grid identity: one awake expert of weight 1 with loss 1, `η = log 2` (factor `2`),
grid `ε = log 2`: the perturbed factor is exactly `exp(log 2) = 2` (no correction). -/
example : awakeMass (fun _ : Fin 1 => (1 : ℝ)) (fun _ => true) /
      expMass (fun _ : Fin 1 => (1 : ℝ)) (fun _ => true) (Real.log 2) (fun _ => 1) *
      Real.exp (selfRho (Real.log 2) (fun _ : Fin 1 => (1 : ℝ)) (fun _ => true) (Real.log 2) (fun _ => 1)) =
    Real.exp (Real.log 2 * (⌊logFac (fun _ : Fin 1 => (1 : ℝ)) (fun _ => true) (Real.log 2) (fun _ => 1) /
      Real.log 2⌋₊ : ℝ)) :=
  fac_mul_exp_selfRho _ (fun _ => one_pos) (i := 0) rfl _ _

end Pool.P0225.Tests
