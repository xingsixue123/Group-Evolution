import Pool.P0233.Slot
import Pool.P0248.Window

/-!
# The good-event term of P0233's `slot_expect_alg`, split
-/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0212 Pool.P0210 Pool.P0233

namespace Pool.P0248

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι]
  (P : ParD n ι) (η : ℝ) (L N G : ℕ) (γ wE : ℝ) (ρr : AState ι → Finset ι → ℝ) (ℓ : LossSeq n)
  (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin (withAlg P η L N G γ wE ρr).K → ι → Bool)
  (rc0 : RC (withAlg P η L N G γ wE ρr))

local notation "PA" => withAlg P η L N G γ wE ρr

open Classical in
/-- **P0233's good-event term, split.** The term `E[[G]·restD(vOK, ρOK, 0, rOK)]` of `slot_expect_alg` is at most
`E[[G]·(restD(0, ρOK, 0, 0) + Σ_j x_j·|Wj|·ρOK)] + 2κ'·E[Σ_{u<T} vOK_u]`, `κ' = (Σ_j sl_j)(Σ_j x_j)`: the copy
budgets `rOK = ρOK + vOK[E x, t)` are summed over P0223's jump windows by multiplicity. -/
theorem good_alg (hD : 0 < (PA).D) (hLv : 0 < (PA).Lv) (hlev : ∀ r a, (PA).lev r a + 1 < (PA).Lv)
    (hL : (PA).IsLaw) (T : ℕ) {Ls : ℝ} (hlay : Pool.P0191.LayOK (PA).sl (PA).lay) (hxr : ∀ j, 0 ≤ (PA).xr j)
    (hη : 0 < η) {δ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 < γ) (hwE0 : 0 < wE) {κ : ℝ} (hκ0 : 0 < κ) {Lc : ℝ}
    (hLc : 0 ≤ Lc) :
    ∑ ω : Fin T → RC PA, Pool.P0202.pw (wR PA) ω *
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
              (rOK P η L N G γ wE ρr ℓ ωs φ rc0 T δ κ Lc (extR PA rc0 ω)) (extR PA rc0 ω) else 0) ≤
      ∑ ω : Fin T → RC PA, Pool.P0202.pw (wR PA) ω *
          (if (∀ t < T, Pool.P0176.Fits (PA).Lv (PA).sl (sp PA ℓ (extR PA rc0 ω) ωs φ t)) ∧
              (∀ x, Pool.P0158.GoodV (Pool.P0203.DS PA ℓ ωs φ rc0 x) (Pool.P0203.gateS PA ℓ ωs φ rc0 x)
                (Pool.P0203.rS PA x) (Pool.P0158.rmax1 (Pool.P0203.rS PA x)) Ls T ω) ∧
              Pool.P0158.GoodV (Pool.P0216.DB PA ℓ rc0) (fun _ _ => true) (fun _ => (PA).cB)
                (Pool.P0158.rmax1 (fun _ => (PA).cB)) Ls T ω ∧
              Pool.P0228.AlgOK PA ℓ ωs φ T (vOK P η L N G γ wE ρr ℓ ωs φ rc0 T κ (extR PA rc0 ω))
                (ρOK η L γ wE (ι := ι) T δ κ Lc) 0
                (rOK P η L N G γ wE ρr ℓ ωs φ rc0 T δ κ Lc (extR PA rc0 ω)) (extR PA rc0 ω)
            then Pool.P0228.restD PA ℓ ωs φ hD hLv hlev T Ls (fun _ => 0) (ρOK η L γ wE (ι := ι) T δ κ Lc) 0
                (fun _ _ => 0) (extR PA rc0 ω) +
              ∑ j : Fin (PA).D, (PA).xr j *
                ((Pool.P0223.Wj PA ℓ ωs φ hD hLv hlev (extR PA rc0 ω) T j).card * ρOK η L γ wE (ι := ι) T δ κ Lc)
            else 0) +
        2 * ((∑ j : Fin (PA).D, ((PA).sl j : ℝ)) * ∑ j : Fin (PA).D, (PA).xr j) *
          ∑ ω : Fin T → RC PA, Pool.P0202.pw (wR PA) ω *
            Pool.P0154.isum (vOK P η L N G γ wE ρr ℓ ωs φ rc0 T κ (extR PA rc0 ω)) 0 T := by
  have h := Pool.P0248.good_split PA ℓ ωs φ hD hLv hlev rc0 hL T hlay hxr Ls
    (fun ω => (∀ t < T, Pool.P0176.Fits (PA).Lv (PA).sl (sp PA ℓ (extR PA rc0 ω) ωs φ t)) ∧
            (∀ x, Pool.P0158.GoodV (Pool.P0203.DS PA ℓ ωs φ rc0 x) (Pool.P0203.gateS PA ℓ ωs φ rc0 x)
              (Pool.P0203.rS PA x) (Pool.P0158.rmax1 (Pool.P0203.rS PA x)) Ls T ω) ∧
            Pool.P0158.GoodV (Pool.P0216.DB PA ℓ rc0) (fun _ _ => true) (fun _ => (PA).cB)
              (Pool.P0158.rmax1 (fun _ => (PA).cB)) Ls T ω ∧
            Pool.P0228.AlgOK PA ℓ ωs φ T (vOK P η L N G γ wE ρr ℓ ωs φ rc0 T κ (extR PA rc0 ω))
              (ρOK η L γ wE (ι := ι) T δ κ Lc) 0
              (rOK P η L N G γ wE ρr ℓ ωs φ rc0 T δ κ Lc (extR PA rc0 ω)) (extR PA rc0 ω))
    (fun _ hg => hg.1)
    (fun ω => vOK P η L N G γ wE ρr ℓ ωs φ rc0 T κ (extR PA rc0 ω))
    (fun ω u => vOK_nonneg P η L N G γ wE ρr ℓ ωs φ rc0 T hη.le κ _ u)
    (ρOK η L γ wE (ι := ι) T δ κ Lc) 0 (ρOK η L γ wE (ι := ι) T δ κ Lc)
    (ρOK_nonneg η L γ wE T hη hδ hκ0 hLc hγ hwE0)
  convert h using 6
  rfl

end Pool.P0248
