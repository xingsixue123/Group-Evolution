import Pool.P0233.AlgOK
import Pool.P0233.Path

/-!
# P0194's probing term in expectation for P0212's ALG, with `P(¬AlgOK)` bounded

`slot_expect_path` with ALG's budgets `v = vOK`, `ρ₀ = ρOK`, `c = 0`, `r = rOK`, and `prob_not_algOK` for the
`AlgOK` failure term.

The binder `κ` (`0 < κ ≤ 1`) is P0227's `htrue` constant. The coefficient `(Σ_j sl_j)·(Σ_j x_j)` of
`Σ E[bPol − aPol]` in the conclusion is P0228's (there called `κ`); it is a different quantity and is written out.
-/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0212 Pool.P0210

namespace Pool.P0233

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι]
  (P : ParD n ι) (η : ℝ) (L N G : ℕ) (γ wE : ℝ) (ρr : AState ι → Finset ι → ℝ) (ℓ : LossSeq n)
  (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin (withAlg P η L N G γ wE ρr).K → ι → Bool)
  (rc0 : RC (withAlg P η L N G γ wE ρr))

local notation "PA" => withAlg P η L N G γ wE ρr

open Classical in
/-- **P0194's probing term in expectation for P0212's ALG** (P0217's `slotT` per-round form, fixed sampling/filter
bits): P0228's bound with ALG's interval guarantees supplied on P0220/P0227's good events, so the `P(¬AlgOK)` term is
`(|ι| + 2)(T+1)²e^{−Lc}`. The slot/B̂ concentration level is `Ls`; ALG's is `Lc`. The binder `κ` is P0227's
`htrue` constant; the first coefficient `(Σ_j sl_j)(Σ_j x_j)` is P0228's (unrelated) coefficient. -/
theorem slot_expect_alg (hD : 0 < (PA).D) (hLv : 0 < (PA).Lv) (hlev : ∀ r a, (PA).lev r a + 1 < (PA).Lv)
    (hL : (PA).IsLaw) (hN : 0 < (PA).N) (T : ℕ) (hT : 1 ≤ T) {Ls : ℝ} (hLp : 0 < Ls)
    (hB : 0 < (PA).Bmin) (hlay : Pool.P0191.LayOK (PA).sl (PA).lay) (hxr : ∀ j, 0 < (PA).xr j)
    (hxr1 : ∀ j, (PA).xr j ≤ 1) (hanti : ∀ i j : Fin (PA).D, i ≤ j → (PA).xr j ≤ (PA).xr i)
    (hcw : (PA).cB * (PA).wB = 1) (hΛ0 : ∀ x c, 0 ≤ (PA).Λ x c)
    (hη : 0 < η) {δ : ℝ} (hδ : 0 ≤ δ) (hρr : ∀ σ V, |ρr σ V| ≤ δ) (hγ : 0 < γ) (hwE0 : 0 < wE)
    (hwE : P.wE = wE) (hTL : T ≤ 2 ^ L) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) {Lc : ℝ} (hLc : 0 ≤ Lc) :
    ∑ u ∈ range T, ∑ ω' : Fin u → RC PA, Pool.P0202.pw (wR PA) ω' *
        Pool.P0228.probeU PA ℓ ωs φ (extR PA rc0 ω') u ≤
      ((∑ j : Fin (PA).D, ((PA).sl j : ℝ)) * ∑ j : Fin (PA).D, (PA).xr j) *
          ∑ u ∈ range T, ∑ ω' : Fin u → RC PA, Pool.P0202.pw (wR PA) ω' *
            (bPol PA ℓ (extR PA rc0 ω') u - aPol PA ℓ ωs φ (extR PA rc0 ω') u)
        + ∑ ω : Fin T → RC PA, Pool.P0202.pw (wR PA) ω *
            (if (∀ t < T, Pool.P0176.Fits (PA).Lv (PA).sl (sp PA ℓ (extR PA rc0 ω) ωs φ t)) ∧
                (∀ x, Pool.P0158.GoodV (Pool.P0203.DS PA ℓ ωs φ rc0 x) (Pool.P0203.gateS PA ℓ ωs φ rc0 x)
                  (Pool.P0203.rS PA x) (Pool.P0158.rmax1 (Pool.P0203.rS PA x)) Ls T ω) ∧
                Pool.P0158.GoodV (Pool.P0216.DB PA ℓ rc0) (fun _ _ => true) (fun _ => (PA).cB)
                  (Pool.P0158.rmax1 (fun _ => (PA).cB)) Ls T ω ∧
                Pool.P0228.AlgOK PA ℓ ωs φ T (vOK P η L N G γ wE ρr ℓ ωs φ rc0 T κ (extR PA rc0 ω))
                  (ρOK η L γ wE (ι := ι) T δ κ Lc) 0
                  (rOK P η L N G γ wE ρr ℓ ωs φ rc0 T δ κ Lc (extR PA rc0 ω)) (extR PA rc0 ω)
              then Pool.P0228.restD PA ℓ ωs φ hD hLv hlev T Ls
                  (vOK P η L N G γ wE ρr ℓ ωs φ rc0 T κ (extR PA rc0 ω)) (ρOK η L γ wE (ι := ι) T δ κ Lc) 0
                  (rOK P η L N G γ wE ρr ℓ ωs φ rc0 T δ κ Lc (extR PA rc0 ω)) (extR PA rc0 ω) else 0)
        + ((∑ s : (Σ j : Fin (PA).D, Fin ((PA).sl j)), (PA).xr s.1) +
              (∑ j : Fin (PA).D, ((PA).sl j : ℝ)) * ∑ j : Fin (PA).D, (PA).xr j)
            * T * ((∑ ω : Fin T → RC PA, Pool.P0202.pw (wR PA) ω *
                (if ∀ t < T, Pool.P0176.Fits (PA).Lv (PA).sl (sp PA ℓ (extR PA rc0 ω) ωs φ t) then 0 else 1))
              + Fintype.card ι * (2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-Ls))
              + 2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-Ls)
              + ((Fintype.card ι : ℝ) + 2) * (((T : ℝ) + 1) ^ 2 * Real.exp (-Lc))) := by
  have h := slot_expect_path PA ℓ ωs φ hD hLv hlev rc0 hL hN T hT hLp hB hlay hxr hxr1 hanti hcw hΛ0
    (vOK P η L N G γ wE ρr ℓ ωs φ rc0 T κ) (ρOK η L γ wE (ι := ι) T δ κ Lc) 0
    (fun ω u => vOK_nonneg P η L N G γ wE ρr ℓ ωs φ rc0 T hη.le κ ω u)
    (ρOK_nonneg η L γ wE T hη hδ hκ0 hLc hγ hwE0) le_rfl (rOK P η L N G γ wE ρr ℓ ωs φ rc0 T δ κ Lc)
  have hA := prob_not_algOK P η L N G γ wE ρr ℓ ωs φ rc0 T hL hN hη hδ hρr hγ hwE0 hwE hTL hκ0 hκ1 Lc
  have hX : 0 ≤ ((∑ s : (Σ j : Fin (PA).D, Fin ((PA).sl j)), (PA).xr s.1) +
      (∑ j : Fin (PA).D, ((PA).sl j : ℝ)) * ∑ j : Fin (PA).D, (PA).xr j) * T :=
    mul_nonneg (add_nonneg (Finset.sum_nonneg fun s _ => (hxr s.1).le)
      (mul_nonneg (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => (hxr j).le)))
      (Nat.cast_nonneg _)
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_left hA hX
  linarith

end Pool.P0233
