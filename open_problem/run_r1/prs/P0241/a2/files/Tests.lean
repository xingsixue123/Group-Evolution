import Pool.P0241.AlgBridge
import Pool.P0232.Inst
import Pool.P0226.Tests

/-! Tests: the bridge composes with P0232's shifted `ActHyp` (whose `WD` is `0`). -/

open Finset Pool.P0089 Pool.P0194 Pool.P0001 Pool.P0050 Pool.P0212 Pool.P0226 Pool.P0203.Tests

namespace Pool.P0241.Tests

/-- P0226's/P0232's `WD = fun _ => 0` satisfies the bridge's `hWD`. -/
theorem hWD_zero : ∀ m : ℕ, (fun _ : ℕ => (0 : ℝ)) m ≤ 0 := fun _ => le_rfl

/-- `alg_vs_base` on an `ActHyp` with `WD = 0` gives ALG ≤ BASE + (Ψ + α + Γ) + Σ V on every interval: the chain
needs only the `ActHyp` fields. -/
example {ι : Type} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {θ : ℝ} {R K D Lv : ℕ} {Bt : ℕ → ℕ}
    {lev : ℕ → ℕ → ℕ} {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι}
    {aux0 : Finset ι} {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool} {ℓ cI : ℕ → ι → ℝ}
    {A Atrue V cB drawn bpol Bhat : ℕ → ℝ} {α Γ Ψ : ℝ} {W WB : ℕ → ℝ}
    (H : Pool.P0186.ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W
      (fun _ => 0) WB) (s s' : ℕ) (hss : s ≤ s') :
    ∑ u ∈ Ico s s', Atrue u ≤ ∑ u ∈ Ico s s', bpol u + (Ψ + α + Γ) + ∑ u ∈ Ico s s', V u := by
  have := alg_vs_base H s s' hss
  simp only [add_zero] at this
  linarith

/-- **The bridge applies to P0226's `ActHyp`.** On P0226's test instance (`parL`, `η = 1`, `L = 1`, `N = 2`, `G = 1`,
`γ = 1`, `wE = 1/4`, `T = 2`, `xmin = 1/2`; good events assumed, as in P0226's own test), the conclusion of
`Pool.P0226.actHyp_alg` is an `ActHypD` with `WD = 0`, and `hint_of_actHyp`, `hA_of_actHyp` and `psi_nonneg` apply to
it. -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).K → Fin 1 → Bool)
    (rc0 : RC (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)))
    (ω : ℕ → RC (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)))
    (hS : ∀ f, Pool.P0158.GoodV (Pool.P0203.DS (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ ωs φ rc0 f)
      (Pool.P0203.gateS (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ ωs φ rc0 f)
      (Pool.P0203.rS (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) f)
      (Pool.P0158.rmax1 (Pool.P0203.rS (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) f)) 1 2
      (Pool.P0203.pre _ ω 2))
    (hfit : ∀ u, u < 2 → Pool.P0176.Fits (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).Lv
      (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).sl (sp (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ ω ωs φ u))
    (hB : Pool.P0158.GoodV (Pool.P0216.DB (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ rc0) (fun _ _ => true)
      (fun _ => (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).cB)
      (Pool.P0158.rmax1 (fun _ => (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).cB)) 1 2 (Pool.P0203.pre _ ω 2))
    (hX : ∀ x, Pool.P0146.IXGood (Pool.P0203.nuD (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) isLaw_parL
      (by decide)) (Pool.P0220.lossX parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ x)
      (Pool.P0220.obsX parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 (some x)) (1 / 4 * 1)
      (Pool.P0220.gateX parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 x) 1 2 (Pool.P0203.pre _ ω 2))
    (hXm : Pool.P0149.StepGood (Pool.P0149.ixErrV (Pool.P0203.nuD (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0))
      isLaw_parL (by decide)) (Pool.P0220.YB parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ rc0)
      (Pool.P0220.bPolX parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ rc0)
      (Pool.P0220.obsX parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 none) (1 / 4 * 1)) (fun _ _ => true)
      (1 / (2 * (1 / 4 * 1))) 2 (Pool.P0203.pre _ ω 2))
    (hA : Pool.P0158.GoodV (Pool.P0224.DA parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 isLaw_parL (by decide))
      (fun _ _ => true) (fun _ => (1 + 1 / ((2 : ℕ) * 1)) / (1 / 4)) (fun _ _ => (1 + 1 / ((2 : ℕ) * 1)) / (1 / 4)) 1 2
      (Pool.P0203.pre _ ω 2))
    (hbmax : ∀ u, u < 2 → Pool.P0224.biasR parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ ω u ≤ 10) : True := by
  have H := actHyp_alg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ω ωs φ 2 rc0 (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) isLaw_parL (by decide) one_pos le_rfl (by simp) one_pos (by norm_num) (by norm_num) le_rfl
    (by norm_num) (show (0 : ℝ) ≤ 4 by norm_num) zero_le_one zero_le_one zero_le_one (xmin := 1 / 2) (by norm_num) (by norm_num)
    (fun _ => show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl) hS hfit hB hX hXm hA 10 (by norm_num) hbmax
  have h1 := hint_of_actHyp parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ω ωs φ 2 H (fun _ => le_rfl)
  have h2 := hA_of_actHyp parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ω ωs φ 2 (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) H
  have h3 := psi_nonneg H
  trivial

end Pool.P0241.Tests
