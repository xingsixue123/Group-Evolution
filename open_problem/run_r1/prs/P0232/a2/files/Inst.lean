import Pool.P0232.Shift
import Pool.P0226.Act

/-!
# The AM-GM shift for P0226's ActHyp instance (P0194's process with P0212's ALG)
-/

open Finset Pool.P0089 Pool.P0194 Pool.P0001 Pool.P0050 Pool.P0212 Pool.P0220 Pool.P0224 Pool.P0226

namespace Pool.P0232

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι]
  (P : ParD n ι) (η : ℝ) (L N G : ℕ) (γ wE : ℝ) (ρr : AState ι → Finset ι → ℝ) (ℓ : LossSeq n)
  (ω : ℕ → RC (withAlg P η L N G γ wE ρr)) (ωs : ι → Bool)
  (φ : ℕ → ℕ → ℕ → Fin (withAlg P η L N G γ wE ρr).K → ι → Bool) (T : ℕ)
  (rc0 : RC (withAlg P η L N G γ wE ρr))

/-- P0224's per-round bias, truncated at `T`. -/
noncomputable def biasT (u : ℕ) : ℝ := if u < T then biasR P η L N G γ wE ρr ℓ ωs φ ω u else 0

/-- **`htrue` at the interval scale** for P0226's truncated sequences: on P0224's good event,
`Σ_{[s,s')} aPt ≤ Σ_{[s,s')} AR + widV((s'−s)·Rm, Rm, Lc) + Σ_{[s,s')} biasT` (no coarsening to the horizon). -/
theorem htrueW_all (hL : (withAlg P η L N G γ wE ρr).IsLaw) (hN : 0 < (withAlg P η L N G γ wE ρr).N)
    (hγ : 0 < γ) (hwE0 : 0 < wE) (hwE : P.wE = wE) (hG : 1 ≤ G) (hTL : T ≤ 2 ^ L) {Lc : ℝ} (hLc : 0 ≤ Lc)
    (hgood : Pool.P0158.GoodV (DA P η L N G γ wE ρr ℓ ωs φ rc0 hL hN) (fun _ _ => true)
      (fun _ => (1 + 1 / (N * γ)) / wE) (fun _ _ => (1 + 1 / (N * γ)) / wE) Lc T (Pool.P0203.pre _ ω T))
    (s s' : ℕ) (hss : s ≤ s') :
    ∑ u ∈ Ico s s', aPt P η L N G γ wE ρr ℓ ω ωs φ T u ≤ ∑ u ∈ Ico s s', AR P η L N G γ wE ρr ℓ ω ωs φ T u +
      Pool.P0158.widV (((s' - s : ℕ) : ℝ) * ((1 + 1 / (N * γ)) / wE)) ((1 + 1 / (N * γ)) / wE) Lc +
      ∑ u ∈ Ico s s', biasT P η L N G γ wE ρr ℓ ω ωs φ T u := by
  have hN0 : 0 < N := hN
  have hRm : 0 ≤ (1 + 1 / ((N : ℝ) * γ)) / wE := by positivity
  rw [sum_trunc T _ (fun u hu => by unfold aPt; rw [if_neg (by omega)]) s s',
    sum_trunc T _ (fun u hu => AR_zero_ge P η L N G γ wE ρr ℓ ω ωs φ T hu) s s',
    sum_trunc T _ (fun u hu => by unfold biasT; rw [if_neg (by omega)]) s s']
  have hw0 := widV_nonneg (V := ((s' - s : ℕ) : ℝ) * ((1 + 1 / (N * γ)) / wE)) hRm hLc
  by_cases hsm : s ≤ min s' T
  · have h := htrue_run P η L N G γ wE ρr ℓ ωs φ rc0 hL hN hγ hwE0 hwE hG T hTL ω hgood s (min s' T) hsm
      (min_le_right _ _)
    have e1 : ∑ u ∈ Ico s (min s' T), aPt P η L N G γ wE ρr ℓ ω ωs φ T u =
        ∑ u ∈ Ico s (min s' T), aPol (withAlg P η L N G γ wE ρr) ℓ ωs φ ω u :=
      Finset.sum_congr rfl fun u hu => by
        simp only [Finset.mem_Ico] at hu; unfold aPt; rw [if_pos (by omega)]
    have e2 : ∑ u ∈ Ico s (min s' T), biasT P η L N G γ wE ρr ℓ ω ωs φ T u =
        ∑ u ∈ Ico s (min s' T), biasR P η L N G γ wE ρr ℓ ωs φ ω u :=
      Finset.sum_congr rfl fun u hu => by
        simp only [Finset.mem_Ico] at hu; unfold biasT; rw [if_pos (by omega)]
    have hlen : ((min s' T - s : ℕ) : ℝ) ≤ ((s' - s : ℕ) : ℝ) := by
      have : min s' T - s ≤ s' - s := by omega
      exact_mod_cast this
    have hw : Pool.P0158.widV (∑ _s ∈ Ico s (min s' T), (1 + 1 / (N * γ)) / wE) ((1 + 1 / (N * γ)) / wE) Lc ≤
        Pool.P0158.widV (((s' - s : ℕ) : ℝ) * ((1 + 1 / (N * γ)) / wE)) ((1 + 1 / (N * γ)) / wE) Lc := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact widV_mono2 (by positivity) (mul_le_mul_of_nonneg_right hlen hRm) le_rfl hLc
    rw [e1, e2]
    linarith
  · rw [Finset.Ico_eq_empty_of_le (by omega)]
    simp only [Finset.sum_empty, zero_add]
    linarith

/-- **P0226's ActHyp with an interval-scale-derived constant `Ψ'`.** From `Pool.P0226.actHyp_alg` (whose `Ψ` is
horizon-scale) and `htrueW_all`, for any `ε > 0`: an `ActHyp` with ALG's loss `AR + ε + biasT`, variance term
`η/2·VR + ε + biasT` and `Ψ' = Lc·Rm/ε + 2·Rm·Lc` (`Rm = (1 + 1/(Nγ))/wE`), all other data as in P0226. -/
theorem actHyp_alg_shift (hD : 0 < P.D) (hLv : 0 < P.Lv) (hlev : ∀ r a, P.lev r a + 1 < P.Lv)
    (hL : (withAlg P η L N G γ wE ρr).IsLaw) (hN : 0 < (withAlg P η L N G γ wE ρr).N) (hη : 0 < η) {δ : ℝ}
    (hδ : 0 ≤ δ) (hρr : ∀ σ V, |ρr σ V| ≤ δ) (hγ : 0 < γ) (hwE0 : 0 < wE) (hwE : P.wE = wE) (hG : 1 ≤ G)
    (hTL : T ≤ 2 ^ L) (hcB0 : 0 ≤ (withAlg P η L N G γ wE ρr).cB)
    {Ls Lb Lc xmin : ℝ} (hLs : 0 ≤ Ls) (hLb : 0 ≤ Lb) (hLc : 0 ≤ Lc) (hxm : 0 < xmin) (hxm1 : xmin ≤ 1)
    (hxr : ∀ j, xmin ≤ (withAlg P η L N G γ wE ρr).xr j)
    (hS : ∀ f, Pool.P0158.GoodV (Pool.P0203.DS (withAlg P η L N G γ wE ρr) ℓ ωs φ rc0 f)
      (Pool.P0203.gateS (withAlg P η L N G γ wE ρr) ℓ ωs φ rc0 f) (Pool.P0203.rS (withAlg P η L N G γ wE ρr) f)
      (Pool.P0158.rmax1 (Pool.P0203.rS (withAlg P η L N G γ wE ρr) f)) Ls T (Pool.P0203.pre _ ω T))
    (hfit : ∀ u, u < T → Pool.P0176.Fits (withAlg P η L N G γ wE ρr).Lv (withAlg P η L N G γ wE ρr).sl
      (sp (withAlg P η L N G γ wE ρr) ℓ ω ωs φ u))
    (hB : Pool.P0158.GoodV (Pool.P0216.DB (withAlg P η L N G γ wE ρr) ℓ rc0) (fun _ _ => true)
      (fun _ => (withAlg P η L N G γ wE ρr).cB) (Pool.P0158.rmax1 (fun _ => (withAlg P η L N G γ wE ρr).cB)) Lb T
      (Pool.P0203.pre _ ω T))
    (hX : ∀ x, Pool.P0146.IXGood (Pool.P0203.nuD (withAlg P η L N G γ wE ρr) hL hN) (lossX P η L N G γ wE ρr ℓ x)
      (obsX P η L N G γ wE ρr ℓ ωs φ rc0 (some x)) (wE * γ) (gateX P η L N G γ wE ρr ℓ ωs φ rc0 x) Lc T
      (Pool.P0203.pre _ ω T))
    (hXm : Pool.P0149.StepGood (Pool.P0149.ixErrV (Pool.P0203.nuD (withAlg P η L N G γ wE ρr) hL hN)
      (YB P η L N G γ wE ρr ℓ rc0) (bPolX P η L N G γ wE ρr ℓ rc0) (obsX P η L N G γ wE ρr ℓ ωs φ rc0 none)
      (wE * γ)) (fun _ _ => true) (Lc / (2 * (wE * γ))) T (Pool.P0203.pre _ ω T))
    (hA : Pool.P0158.GoodV (DA P η L N G γ wE ρr ℓ ωs φ rc0 hL hN) (fun _ _ => true)
      (fun _ => (1 + 1 / (N * γ)) / wE) (fun _ _ => (1 + 1 / (N * γ)) / wE) Lc T (Pool.P0203.pre _ ω T))
    (bmax : ℝ) (hb0 : 0 ≤ bmax) (hbmax : ∀ u, u < T → biasR P η L N G γ wE ρr ℓ ωs φ ω u ≤ bmax)
    {ε : ℝ} (hε : 0 < ε) :
    Pool.P0186.ActHyp (withAlg P η L N G γ wE ρr).E (withAlg P η L N G γ wE ρr).thr0 (withAlg P η L N G γ wE ρr).θ
      (withAlg P η L N G γ wE ρr).R (withAlg P η L N G γ wE ρr).K (withAlg P η L N G γ wE ρr).D
      (withAlg P η L N G γ wE ρr).Lv (withAlg P η L N G γ wE ρr).Bt (withAlg P η L N G γ wE ρr).lev
      (Pool.P0176.dzUpd (withAlg P η L N G γ wE ρr).D (withAlg P η L N G γ wE ρr).Lv (withAlg P η L N G γ wE ρr).sl 1 1
        (withAlg P η L N G γ wE ρr).xr (ℓr (withAlg P η L N G γ wE ρr) ℓ) (rhD (withAlg P η L N G γ wE ρr) ℓ ω)
        (withAlg P η L N G γ wE ρr).lay (zc (withAlg P η L N G γ wE ρr) ω)) ∅ ωs φ
      (ℓt P η L N G γ wE ρr ℓ T) (fun u x => cuR P η L N G γ wE ρr ℓ ω ωs φ T u (some x))
      (fun u => AR P η L N G γ wE ρr ℓ ω ωs φ T u + (ε + biasT P η L N G γ wE ρr ℓ ω ωs φ T u))
      (aPt P η L N G γ wE ρr ℓ ω ωs φ T)
      (fun u => η / 2 * VR P η L N G γ wE ρr ℓ ω ωs φ T u + (ε + biasT P η L N G γ wE ρr ℓ ω ωs φ T u))
      (fun u => cuR P η L N G γ wE ρr ℓ ω ωs φ T u none)
      (bPt P η L N G γ wE ρr ℓ ω T) (bPt P η L N G γ wE ρr ℓ ω T) (Pool.P0216.incBD (withAlg P η L N G γ wE ρr) ℓ ω)
      (αT (ι := ι) η L T δ) (Lc / (2 * (wE * γ)))
      (Lc * ((1 + 1 / (N * γ)) / wE) / ε + 2 * ((1 + 1 / (N * γ)) / wE) * Lc)
      (fun m : ℕ => 2 * √(Ls * ((m : ℝ) / xmin)) + 2 * Ls / xmin) (fun _ => 0)
      (fun m : ℕ => Pool.P0158.widV (m * (withAlg P η L N G γ wE ρr).cB) (max 1 (withAlg P η L N G γ wE ρr).cB) Lb) := by
  have hN0 : 0 < N := hN
  have hRm : 0 ≤ (1 + 1 / ((N : ℝ) * γ)) / wE := by positivity
  exact Pool.P0232.actHyp_shift
    (actHyp_alg P η L N G γ wE ρr ℓ ω ωs φ T rc0 hD hLv hlev hL hN hη hδ hρr hγ hwE0 hwE hG hTL hcB0 hLs hLb hLc hxm
      hxm1 hxr hS hfit hB hX hXm hA bmax hb0 hbmax)
    (biasT P η L N G γ wE ρr ℓ ω ωs φ T) hRm hLc hε
    (htrueW_all P η L N G γ wE ρr ℓ ω ωs φ T rc0 hL hN hγ hwE0 hwE hG hTL hLc hA)

end Pool.P0232
