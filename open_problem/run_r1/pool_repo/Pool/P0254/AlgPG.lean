import Pool.P0254.AlgE
import Pool.P0243.Budget
import Pool.P0242.ActOcc

/-!
# ALG's term for P0225's `withAlgG` in expectation, with the variance budget paid by P0243's `budget_sum`
-/

namespace Pool.P0254

open Finset Pool.P0089 Pool.P0194 Pool.P0001 Pool.P0050 Pool.P0212 Pool.P0231 Pool.P0210

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι]
  (P : ParD n ι) (η : ℝ) (L N G : ℕ) (γ wE : ℝ) (ρG : AState ι → Finset ι → Option ι → Bool → ℝ) (ℓ : LossSeq n)
  (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin (Pool.P0225.withAlgG P η L N G γ wE ρG).K → ι → Bool)
  (rc0 : RC (Pool.P0225.withAlgG P η L N G γ wE ρG)) (T : ℕ)

local notation "PA" => Pool.P0225.withAlgG P η L N G γ wE ρG

/-- **From P0242's walk form to the budget form.** P0242's `run_bound_occ` bounds
`Σ_{u<T} (aPt − gT − ((η/2)·VR + slT))`; before `T` these are ALG's policy loss, arm `i`'s loss and P0243's budget
`vOK`, so `Σ_{u<T} (aPol − ℓ_u(i)) ≤ RHS + Σ_{u<T} vOK`. Here `κ` is P0240's `htrue` trade-off parameter (inside `slT` and
`vOK`), NOT P0234/P0228's absorption multiplier `(Σ_j sl_j)(Σ_j x_j)`. -/
theorem walk_to_vOK (ω : ℕ → RC PA) (κ : ℝ) (i : Fin n) (RHS : ℝ)
    (h : ∑ u ∈ range T, (Pool.P0242.aPt P η L N G γ wE ρG ℓ ω ωs φ T u - Pool.P0226.gT ℓ T i u -
        (η / 2 * Pool.P0225.VR P η L N G γ wE ρG ℓ ω ωs φ T u + Pool.P0242.slT P η L N G γ wE ρG ℓ ω ωs φ T rc0 κ u))
      ≤ RHS) :
    ∑ u ∈ range T, (aPol PA ℓ ωs φ ω u - ((ℓ u i).toNat : ℝ)) ≤
      RHS + ∑ u ∈ range T, Pool.P0243.vOK P η L N G γ wE ρG ℓ ωs φ rc0 T κ ω u := by
  have e : ∀ u ∈ range T, Pool.P0242.aPt P η L N G γ wE ρG ℓ ω ωs φ T u - Pool.P0226.gT ℓ T i u -
      (η / 2 * Pool.P0225.VR P η L N G γ wE ρG ℓ ω ωs φ T u + Pool.P0242.slT P η L N G γ wE ρG ℓ ω ωs φ T rc0 κ u) =
      (aPol PA ℓ ωs φ ω u - ((ℓ u i).toNat : ℝ)) - Pool.P0243.vOK P η L N G γ wE ρG ℓ ωs φ rc0 T κ ω u := by
    intro u hu
    have hu' : u < T := Finset.mem_range.1 hu
    unfold Pool.P0242.aPt Pool.P0226.gT Pool.P0242.slT Pool.P0243.vOK
    rw [if_pos hu', if_pos hu', if_pos hu', max_comm]
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib] at h
  linarith

open Classical in
/-- **ALG's term (P0234's `algTerm`, P0217's `algT` integrand) for `withAlgG`, in expectation.** If on an event `GE`
of the coin path that implies that every thread fits before `T ≤ 2^L`, ALG's excess over arm `i` is at most
`R + Σ_{u<T} vOK` (e.g. via `walk_to_vOK` from P0242's per-run walk bound), then
`algTerm ≤ wE·(E_T[[GE]·R] + T·Cb(Σ_j sl_j) + T·P(¬GE))`. Here `κ` is P0240's `htrue` trade-off parameter (inside
`vOK` and `Cb`), NOT the absorption multiplier `(Σ_j sl_j)(Σ_j x_j)` that P0234/P0228 call `κ` (which multiplies
`algTerm` in P0234's `absorb_le`); the two are unrelated. -/
theorem algTerm_alg_le (hL : (PA).IsLaw) (hN : 0 < (PA).N) (hη : 0 ≤ η) (hwE : P.wE = wE) (hwE0 : 0 < wE)
    (hγ : 0 < γ) (hG : 1 ≤ G) {κ : ℝ} (hκ : 0 ≤ κ) (hTL : T ≤ 2 ^ L) (i : Fin n)
    (GE : (Fin T → RC PA) → Prop)
    (hGfit : ∀ ω, GE ω → ∀ t < T, Pool.P0176.Fits (PA).Lv (PA).sl (sp PA ℓ (extR PA rc0 ω) ωs φ t))
    (R : (Fin T → RC PA) → ℝ)
    (hR : ∀ ω, GE ω → ∑ u ∈ range T, (aPol PA ℓ ωs φ (extR PA rc0 ω) u - ((ℓ u i).toNat : ℝ)) ≤
      R ω + ∑ u ∈ range T, Pool.P0243.vOK P η L N G γ wE ρG ℓ ωs φ rc0 T κ (extR PA rc0 ω) u) :
    Pool.P0234.algTerm PA ℓ ωs φ rc0 T i ≤
      wE * (∑ ω : Fin T → RC PA, Pool.P0202.pw (wR PA) ω * (if GE ω then R ω else 0)
        + T * Pool.P0243.Cb η N G γ wE (∑ j : Fin (PA).D, ((PA).sl j : ℝ)) κ
        + T * ∑ ω : Fin T → RC PA, Pool.P0202.pw (wR PA) ω * (if GE ω then 0 else 1)) := by
  have h := algTerm_le PA ℓ ωs φ rc0 hL hN T i GE R
    (fun ω u => Pool.P0243.vOK P η L N G γ wE ρG ℓ ωs φ rc0 T κ (extR PA rc0 ω) u) hR
  have hwE' : (PA).wE = wE := hwE
  rw [hwE'] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hwE0.le)
  -- the budget term
  have hb := Pool.P0243.budget_sum P η L N G γ wE ρG ℓ ωs φ rc0 T hL hN hη hwE hwE0 hγ hG hκ hTL
    (a := 0) (b := T) (Nat.zero_le T) le_rfl
  have hle : ∑ ω : Fin T → RC PA, Pool.P0202.pw (wR PA) ω *
      (if GE ω then ∑ u ∈ range T, Pool.P0243.vOK P η L N G γ wE ρG ℓ ωs φ rc0 T κ (extR PA rc0 ω) u else 0) ≤
      ∑ ω : Fin T → RC PA, Pool.P0202.pw (wR PA) ω *
      (if ∀ t < T, Pool.P0176.Fits (PA).Lv (PA).sl (sp PA ℓ (extR PA rc0 ω) ωs φ t)
        then Pool.P0154.isum (Pool.P0243.vOK P η L N G γ wE ρG ℓ ωs φ rc0 T κ (extR PA rc0 ω)) 0 T else 0) := by
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (Pool.P0228.pw_nonneg PA hL ω)
    have hI : Pool.P0154.isum (Pool.P0243.vOK P η L N G γ wE ρG ℓ ωs φ rc0 T κ (extR PA rc0 ω)) 0 T =
        ∑ u ∈ range T, Pool.P0243.vOK P η L N G γ wE ρG ℓ ωs φ rc0 T κ (extR PA rc0 ω) u := by
      unfold Pool.P0154.isum; rw [Finset.range_eq_Ico]
    by_cases hg : GE ω
    · rw [if_pos hg, if_pos (hGfit ω hg), hI]
    · rw [if_neg hg]
      split_ifs
      · rw [hI]
        exact Finset.sum_nonneg fun u _ => Pool.P0243.vOK_nonneg P η L N G γ wE ρG ℓ ωs φ rc0 T hη κ _ u
      · exact le_rfl
  have : ((T : ℝ) - ((0 : ℕ) : ℝ)) = T := by simp
  rw [this] at hb
  linarith

end Pool.P0254
