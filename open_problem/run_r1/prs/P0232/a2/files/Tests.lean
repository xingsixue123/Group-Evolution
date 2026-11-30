import Pool.P0232.Shift
import Pool.P0232.Inst
import Pool.P0226.Tests

/-! Tests for the AM-GM split. -/

namespace Pool.P0232.Tests

/-- Positive control: `widV(4·1, 1, 1) = 2√4 + 2 = 6 ≤ 1·4 + 1·1/1 + 2·1·1 = 7`. -/
theorem amgm_instance : Pool.P0158.widV ((4 : ℝ) * 1) 1 1 ≤ 1 * 4 + 1 * 1 / 1 + 2 * 1 * 1 :=
  widV_le_amgm (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The split is tight at `ε = √(L·ρ/len)`: with `len = 4`, `ρ = L = 1`, `ε = 1/2`, the right-hand side is
`2 + 2 + 2 = 6 = widV(4, 1, 1)`. -/
theorem amgm_tight : Pool.P0158.widV ((4 : ℝ) * 1) 1 1 = (1 / 2) * 4 + 1 * 1 / (1 / 2) + 2 * 1 * 1 := by
  unfold Pool.P0158.widV
  rw [show (4 : ℝ) * 1 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Why the shift matters (numbers): with `ρ = L = 1` and horizon `T = 10⁶`, P0226's constant
`widV(T·ρ, ρ, L) = 2002`, while the shifted constant with `ε = 10⁻²` is `L·ρ/ε + 2ρL = 102` (and the price
`ε·T = 10⁴` is paid once, not per record). -/
theorem horizon_vs_shift :
    Pool.P0158.widV ((10 ^ 6 : ℝ) * 1) 1 1 = 2002 ∧ (1 : ℝ) * 1 / (1 / 100) + 2 * 1 * 1 = 102 := by
  refine ⟨?_, by norm_num⟩
  unfold Pool.P0158.widV
  rw [show (10 ^ 6 : ℝ) * 1 * 1 = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num


open Pool.P0050 Pool.P0194 Pool.P0212 Pool.P0226 Pool.P0203.Tests in
/-- Joint satisfiability of `actHyp_alg_shift`'s non-event hypotheses (P0226's instance, `ε = 1`) on `parL` (`η = 1`, `L = 1`, `N = 2`, `G = 1`,
`γ = 1`, `wE = 1/4`, `T = 2`, `xmin = 1/2`). The good events are hypotheses here; their probabilities are bounded by
P0203, P0216, P0220 and P0224. -/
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
  have := Pool.P0232.actHyp_alg_shift parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ω ωs φ 2 rc0 (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) isLaw_parL (by decide) one_pos le_rfl (by simp) one_pos (by norm_num) (by norm_num) le_rfl
    (by norm_num) (show (0 : ℝ) ≤ 4 by norm_num) zero_le_one zero_le_one zero_le_one (xmin := 1 / 2) (by norm_num) (by norm_num)
    (fun _ => show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl) hS hfit hB hX hXm hA 10 (by norm_num) hbmax (ε := 1) one_pos
  trivial


section Abstract

variable {ι : Type} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {θ : ℝ} {R K D Lv : ℕ} {Bt : ℕ → ℕ}
  {lev : ℕ → ℕ → ℕ} {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι}
  {aux0 : Finset ι} {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool}

/-- `actHyp_shift` on an arbitrary `ActHyp`: the shifted structure's `htrue` holds with the constant `L·ρ/ε + 2ρL`
(here `ρ = L = 1`, `ε = 1/100`: `102`) whatever the original `Ψ`, e.g. P0226's horizon-scale one. -/
theorem shift_htrue {ℓ cI : ℕ → ι → ℝ} {A Atrue V cB drawn bpol Bhat : ℕ → ℝ} {α Γ Ψ : ℝ} {W WD WB : ℕ → ℝ}
    (H : Pool.P0186.ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W WD WB)
    (bias : ℕ → ℝ)
    (htrueW : ∀ s s', s ≤ s' → ∑ u ∈ Finset.Ico s s', Atrue u ≤
      ∑ u ∈ Finset.Ico s s', A u + Pool.P0158.widV (((s' - s : ℕ) : ℝ) * 1) 1 1 + ∑ u ∈ Finset.Ico s s', bias u)
    (s s' : ℕ) (hss : s ≤ s') :
    ∑ u ∈ Finset.Ico s s', Atrue u ≤ ∑ u ∈ Finset.Ico s s', (A u + (1 / 100 + bias u)) + 102 := by
  have h := (actHyp_shift H bias (ρ := 1) (L := 1) (ε := 1 / 100) zero_le_one zero_le_one (by norm_num) htrueW).htrue
    s s' hss
  norm_num at h ⊢
  linarith

/-- `actHyp_shift_lin` with `α0 = α`, `κ = 0` recovers the learner inequalities of the original `ActHyp`, so it
applies to every `ActHyp` (here: the shifted constant is `α`). -/
theorem shift_lin_of_actHyp {ℓ cI : ℕ → ι → ℝ} {A Atrue V cB drawn bpol Bhat : ℕ → ℝ} {α Γ Ψ : ℝ} {W WD WB : ℕ → ℝ}
    (H : Pool.P0186.ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W WD WB)
    (bias : ℕ → ℝ)
    (htrueW : ∀ s s', s ≤ s' → ∑ u ∈ Finset.Ico s s', Atrue u ≤
      ∑ u ∈ Finset.Ico s s', A u + Pool.P0158.widV (((s' - s : ℕ) : ℝ) * 1) 1 1 + ∑ u ∈ Finset.Ico s s', bias u) :
    Pool.P0186.ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI (fun u => A u + (1 + bias u)) Atrue
      (fun u => V u + (1 + bias u) + 0) cB drawn bpol Bhat α Γ (1 * 1 / 1 + 2 * 1 * 1) W WD WB :=
  actHyp_shift_lin H bias (ρ := 1) (L := 1) (ε := 1) (α0 := α) (κ := 0) zero_le_one zero_le_one one_pos le_rfl
    (fun f s s' hss hP => by have := H.hL f s s' hss hP; simp only [zero_mul, add_zero]; exact this)
    (fun s s' hss => by have := H.hLB s s' hss; simp only [zero_mul, add_zero]; exact this) htrueW

end Abstract

end Pool.P0232.Tests
