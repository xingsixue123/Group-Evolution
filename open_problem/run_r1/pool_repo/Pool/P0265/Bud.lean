import Pool.P0250.WalkParam
import Pool.P0243.Budget

/-!
# P0250's open variance term `E[[G]·Σ_{u<T} ((η/2)·VR + slT)]`, bounded by P0243's budget
-/

namespace Pool.P0265

open Finset Real Pool.P0089 Pool.P0194 Pool.P0001 Pool.P0050 Pool.P0212 Pool.P0231 Pool.P0242 Pool.P0210

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι]
  (P : ParD n ι) (η : ℝ) (L N G : ℕ) (γ wE : ℝ) (ρG : AState ι → Finset ι → Option ι → Bool → ℝ) (ℓ : LossSeq n)
  (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin (Pool.P0225.withAlgG P η L N G γ wE ρG).K → ι → Bool) (T : ℕ)
  (rc0 : RC (Pool.P0225.withAlgG P η L N G γ wE ρG))

local notation "QQ" => Pool.P0225.withAlgG P η L N G γ wE ρG

open Classical in
/-- **P0250's variance term is at most `T·Cb`.** On P0250's good event `GoodAll` (which contains "every thread fits
before `T`"), P0242's per-round term `(η/2)·VR + slT` is P0243's budget `vOK` before `T`, so P0243's `budget_sum`
gives `E_T[[GoodAll]·Σ_{u<T}((η/2)·VR + slT)] ≤ T·Cb(Σ_j sl_j)`. -/
theorem budget_goodAll (hL : (QQ).IsLaw) (hN : 0 < (QQ).N) (hη : 0 ≤ η) (hwE : P.wE = wE) (hwE0 : 0 < wE)
    (hγ : 0 < γ) (hG : 1 ≤ G) {κ : ℝ} (hκ : 0 ≤ κ) (hTL : T ≤ 2 ^ L) (Ls Lb Lc Lt : ℝ) (cstar : ℕ → ℕ → ι) :
    ∑ ω : Fin T → RC (QQ), Pool.P0202.pw (wR (QQ)) ω *
      (if Pool.P0250.GoodAll P η L N G γ wE ρG ℓ ωs φ T rc0 hL hN Ls Lb Lc Lt κ cstar (extR (QQ) rc0 ω) then
        ∑ u ∈ Finset.range T, (η / 2 * Pool.P0225.VR P η L N G γ wE ρG ℓ (extR (QQ) rc0 ω) ωs φ T u +
          slT P η L N G γ wE ρG ℓ (extR (QQ) rc0 ω) ωs φ T rc0 κ u) else 0) ≤
      T * Pool.P0243.Cb η N G γ wE (∑ j : Fin (QQ).D, ((QQ).sl j : ℝ)) κ := by
  have hb := Pool.P0243.budget_sum P η L N G γ wE ρG ℓ ωs φ rc0 T hL hN hη hwE hwE0 hγ hG hκ hTL
    (a := 0) (b := T) (Nat.zero_le T) le_rfl
  have e0 : ((T : ℝ) - ((0 : ℕ) : ℝ)) = T := by simp
  rw [e0] at hb
  refine le_trans (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (Pool.P0228.pw_nonneg (QQ) hL ω)) hb
  have hI : ∑ u ∈ Finset.range T, (η / 2 * Pool.P0225.VR P η L N G γ wE ρG ℓ (extR (QQ) rc0 ω) ωs φ T u +
        slT P η L N G γ wE ρG ℓ (extR (QQ) rc0 ω) ωs φ T rc0 κ u) =
      Pool.P0154.isum (Pool.P0243.vOK P η L N G γ wE ρG ℓ ωs φ rc0 T κ (extR (QQ) rc0 ω)) 0 T := by
    unfold Pool.P0154.isum
    rw [← Finset.range_eq_Ico]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' : u < T := Finset.mem_range.1 hu
    unfold slT Pool.P0243.vOK
    rw [if_pos hu', max_comm]
  by_cases hg : Pool.P0250.GoodAll P η L N G γ wE ρG ℓ ωs φ T rc0 hL hN Ls Lb Lc Lt κ cstar (extR (QQ) rc0 ω)
  · rw [if_pos hg, if_pos hg.2.1, hI]
  · rw [if_neg hg]
    split_ifs
    · exact Pool.P0154.isum_nonneg _ (fun u => Pool.P0243.vOK_nonneg P η L N G γ wE ρG ℓ ωs φ rc0 T hη κ _ u) 0 T
    · exact le_rfl

open Classical in
/-- **P0250's `alg_expect_final` with the variance term paid** (`budget_goodAll`): ALG's term (P0234's `algTerm`,
fixed sampling/filter bits) is at most
`wE·(T·(A/Bt 0 + B/√(Bt 0)) + E[walkW(nBad)] + T·Cb(Σ_j sl_j)) + wE·T·(P(¬FitA) + P(¬FitF) + 4|ι|(T+1)²e^{−Ls}
+ 2(T+1)²e^{−Lb} + (|ι|+1)(T+1)²e^{−Lc} + (T+1)²e^{−Lt})`, with `G ≥ 1` (P0243's grid). -/
theorem alg_expect_budget (hD : 0 < P.D) (hLv : 0 < P.Lv) (hlev : ∀ r a, P.lev r a + 1 < P.Lv)
    (hL : (Pool.P0225.withAlgG P η L N G γ wE ρG).IsLaw) (hN : 0 < (Pool.P0225.withAlgG P η L N G γ wE ρG).N) (hη : 0 < η) {δ : ℝ}
    (hδ : 0 ≤ δ) (hρG : ∀ σ V ch bit, |ρG σ V ch bit| ≤ δ) (hγ : 0 < γ) (hwE0 : 0 < wE) (hwE : P.wE = wE)
    (hTL : T ≤ 2 ^ L) (hcB0 : 0 ≤ (Pool.P0225.withAlgG P η L N G γ wE ρG).cB)
    {Ls Lb Lc Lt κ xmin M ρ nn TT Θ : ℝ} (hLs : 0 ≤ Ls) (hLb : 0 ≤ Lb) (hLc : 0 ≤ Lc) (hLt : 0 ≤ Lt) (hκ : 0 < κ)
    (hxm : 0 < xmin) (hxm1 : xmin ≤ 1) (hxr : ∀ j, xmin ≤ (Pool.P0225.withAlgG P η L N G γ wE ρG).xr j)
    (hn : 0 < nn) (hTT : 0 ≤ TT) (hM : 0 ≤ M) (hρ0 : 0 ≤ ρ) (hBt0 : ∀ i, 0 < (QQ).Bt i)
    (hρ : ∀ i, 1 ≤ i → ((QQ).Bt (i - 1) : ℝ) ≤ ρ * (QQ).Bt i) (hx0 : 1 / Pool.P0191.xrN (QQ).xr 0 ≤ M)
    (hx : ∀ i, 1 ≤ i → 1 / Pool.P0191.xrN (QQ).xr i ≤ max M (TT / (nn * (QQ).Bt i)))
    (hΘ : ∀ f, ((QQ).thr0 f : ℝ) ≤ Θ)
    (hlay : (Pool.P0225.withAlgG P η L N G γ wE ρG).lay = Pool.P0176.sortLay (Pool.P0225.withAlgG P η L N G γ wE ρG).sl)
    (hθ : 0 ≤ (QQ).θ) (hR1 : 1 ≤ (QQ).R) (hBt : Pool.P0065.BtHyp (QQ).D (QQ).Bt) (hT : (QQ).Bt 0 ∣ T) (cstar : ℕ → ℕ → ι)
    (hE : ∀ j a, j < (QQ).D → (QQ).Bt j ∣ a → a < T → (QQ).E (cstar j a) = a)
    (hthr : ∀ j a, j < (QQ).D → (QQ).Bt j ∣ a → a < T → (QQ).thr0 (cstar j a) = j)
    (i : Fin n) (harm : ∀ j a, j < (QQ).D → (QQ).Bt j ∣ a → a < T → (QQ).arm (cstar j a) = i)
    (hΛ' : ∀ c u, Pool.P0250.ΛP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ
        (min (Pool.P0065.curT (QQ).E (QQ).thr0 (QQ).D (QQ).Bt c (u + 1)) ((QQ).D - 1)) (u + 1 - (QQ).E c) ≤ (QQ).Λ c u)
    (hTΘ : 0 ≤ Θ * (ρ * TT / nn))
    (h1 : 1 ≤ Pool.P0250.AP P η L N G γ wE ρG T δ Ls Lc Lt κ xmin M ρ nn TT Θ + Pool.P0250.BP P η L N G γ wE ρG Ls M)
    (hlayOK : Pool.P0191.LayOK (QQ).sl (QQ).lay) (hxr0 : ∀ j, 0 < (QQ).xr j) (hxr1 : ∀ j, (QQ).xr j ≤ 1)
    (hcw : (QQ).cB * (QQ).wB = 1) (hLs0 : 0 < Ls) (hLb0 : 0 < Lb) (hκ1 : κ ≤ 1) (hG1 : 1 ≤ G) :
    Pool.P0234.algTerm (QQ) ℓ ωs φ rc0 T i ≤
      wE * (T * (Pool.P0250.AP P η L N G γ wE ρG T δ Ls Lc Lt κ xmin M ρ nn TT Θ / (QQ).Bt 0 +
          Pool.P0250.BP P η L N G γ wE ρG Ls M / √((QQ).Bt 0 : ℝ)) +
        ∑ ω : Fin T → RC (QQ), Pool.P0202.pw (wR (QQ)) ω *
            Pool.P0250.walkW (Pool.P0250.AP P η L N G γ wE ρG T δ Ls Lc Lt κ xmin M ρ nn TT Θ) (Pool.P0250.BP P η L N G γ wE ρG Ls M) (QQ).Bt (QQ).D ρ (fun j => Pool.P0250.nbad P η L N G γ wE ρG ℓ (Pool.P0210.extR (QQ) rc0 ω) ωs φ T cstar j) +
        T * Pool.P0243.Cb η N G γ wE (∑ j : Fin (QQ).D, ((QQ).sl j : ℝ)) κ) +
      wE * T * (∑ ω : Fin T → RC (QQ), Pool.P0202.pw (wR (QQ)) ω *
            (if Pool.P0250.FitA P η L N G γ wE ρG ℓ ωs φ T (Pool.P0210.extR (QQ) rc0 ω) then 0 else 1) +
          ∑ ω : Fin T → RC (QQ), Pool.P0202.pw (wR (QQ)) ω *
            (if Pool.P0250.FitF P η L N G γ wE ρG ℓ ωs φ T cstar (Pool.P0210.extR (QQ) rc0 ω) then 0 else 1) +
          2 * (Fintype.card ι * (2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-Ls))) + 2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-Lb) +
          Fintype.card ι * (((T : ℝ) + 1) ^ 2 * Real.exp (-Lc)) + ((T : ℝ) + 1) ^ 2 * Real.exp (-Lc) +
          ((T : ℝ) + 1) ^ 2 * Real.exp (-Lt)) := by
  have h := Pool.P0250.alg_expect_final P η L N G γ wE ρG ℓ ωs φ T rc0 hD hLv hlev hL hN hη hδ hρG hγ hwE0 hwE hTL
    hcB0 hLs hLb hLc hLt hκ hxm hxm1 hxr hn hTT hM hρ0 hBt0 hρ hx0 hx hΘ hlay hθ hR1 hBt hT cstar hE hthr i harm hΛ'
    hTΘ h1 hlayOK hxr0 hxr1 hcw hLs0 hLb0 hκ1
  have hb := budget_goodAll P η L N G γ wE ρG ℓ ωs φ T rc0 hL hN hη.le hwE hwE0 hγ hG1 hκ.le hTL Ls Lb Lc Lt cstar
  have := mul_le_mul_of_nonneg_left hb hwE0.le
  nlinarith

end Pool.P0265
