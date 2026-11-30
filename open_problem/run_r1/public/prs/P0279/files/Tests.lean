import Pool.P0279.ArrAge
import Pool.P0275.Margins
import Pool.P0249.Tests

/-!
# Tests for `algT_arr_age`

`algT_arr_age` is at least as general as P0266's `algT_arr`: P0266's theorem is recovered from it through P0268's
`hΛ'_of_P0250` (unrestricted margins dominate the age-capped ones), with `Θn` the largest starting thread.
-/

namespace Pool.P0279.Tests

open Pool.P0279

set_option maxHeartbeats 4000000 in
/-- **P0266's `algT_arr` follows from `algT_arr_age`** (same statement, checked with `type_of%`). -/
theorem algT_arr_recovered : type_of% @Pool.P0266.algT_arr := by
  intro n ι _ _ P η L N G γ wE ρG ℓ T rc0 hD hL hN hη δ hδ hρG hγ hwE0 hwE hTL hcB0 Ls Lb Lc Lt κ xmin M ρ nn TT Θ
    hLs hLb hLc hLt hκ hxm hxm1 hxr hn hTT hM hρ0 hBt0 hρ hx0 hx hΘ hlay hθ hR1 hBt hT cstar hE hthr i harm hΛ' hTΘ
    h1 hlayOK hxr0 hxr1 hcw hLs0 hLb0 hκ1 Ld Lf hlevT hLv2 hLdf ps q hps0 hps1 hq0 hq1 hEm hBm hTθ M0 kk hM0 hk hp
    s0 δs hs S' hM0S hρS hsl hG1 Mw hMw cz _ hMa hMc
  classical
  exact algT_arr_age P η L N G γ wE ρG ℓ T rc0
    (Finset.univ.sup (Pool.P0225.withAlgG P η L N G γ wE ρG).thr0)
    (fun c => Finset.le_sup (Finset.mem_univ c)) hD hL hN hη hδ hρG hγ hwE0 hwE hTL hcB0 hLs hLb hLc hLt hκ hxm
    hxm1 hxr hn hTT hM hρ0 hBt0 hρ hx0 hx hΘ hlay hθ hR1 hBt hT cstar hE hthr i harm
    (Pool.P0268.hΛ'_of_P0250 P η L N G γ wE ρG T _ hcB0 hLb hLs hM hΛ') hTΘ h1 hlayOK hxr0 hxr1 hcw hLs0 hLb0 hκ1
    hlevT hLv2 hLdf hps0 hps1 hq0 hq1 hEm hBm hTθ M0 kk hM0 hk hp s0 δs hs S' hM0S hρS hsl hG1 Mw hMw cz hMa hMc

section MargP

open Pool.P0194

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι]
  (P : ParD n ι) (η : ℝ) (L N G : ℕ) (γ wE : ℝ) (ρG : Pool.P0212.AState ι → Finset ι → Option ι → Bool → ℝ)

/-- **Per thread, the age-capped margin is eventually strictly below the unrestricted one** (at EVERY large age, not
only at one age as in P0268's `ΛPc_lt_ΛP`). -/
theorem ΛPc_lt_ΛP_eventually (T : ℕ) {δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ : ℝ} (Θn j : ℕ)
    (hcB : 0 ≤ (Pool.P0225.withAlgG P η L N G γ wE ρG).cB) (hLb : 0 ≤ Lb) (hLs : 0 < Ls) (hM : 0 < M) (hρ : 0 ≤ ρ)
    (hn : 0 < nn) (hT : 0 ≤ TT) (hΘ : 0 ≤ Θ) :
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → Pool.P0268.ΛPc P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn j m <
      Pool.P0250.ΛP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ j m := by
  set K := Pool.P0250.ΛP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ j
    (Pool.P0238.lenOf Θn T (Pool.P0225.withAlgG P η L N G γ wE ρG).Bt j) with hK
  obtain ⟨m0, hm0⟩ := Pool.P0249.Tests.Wocc_unbounded (xmin := xmin) hLs hM hρ hn hT hΘ
    (K - (Lt / κ + Pool.P0226.αT (ι := ι) η L T δ + Lc / (2 * (wE * γ)) + 0 +
      Pool.P0250.wP (Pool.P0250.AP P η L N G γ wE ρG T δ Ls Lc Lt κ xmin M ρ nn TT Θ) (Pool.P0250.BP P η L N G γ wE ρG Ls M)
        (Pool.P0225.withAlgG P η L N G γ wE ρG).Bt (Pool.P0225.withAlgG P η L N G γ wE ρG).D j))
  refine ⟨m0, fun m hm => lt_of_le_of_lt (Pool.P0268.ΛPc_le P η L N G γ wE ρG T Θn j m hcB hLb hLs.le hM.le) ?_⟩
  have hw : 0 ≤ Pool.P0158.widV (m * (Pool.P0225.withAlgG P η L N G γ wE ρG).cB)
      (max 1 (Pool.P0225.withAlgG P η L N G γ wE ρG).cB) Lb :=
    Pool.P0226.widV_nonneg (le_trans zero_le_one (le_max_left _ _)) hLb
  have hmono := Pool.P0222.Wocc_mono (L := Ls) (xmin := xmin) (M := M) (ρ := ρ) (nn := nn) (TT := TT) (Θ := Θ)
    hLs.le hM.le hm
  rw [← hK]
  unfold Pool.P0250.ΛP
  linarith

/-- **P0275's `margP` satisfies the age-restricted link of `algT_arr_age` but NOT P0266's unrestricted link**
(negative control for the generality of this PR): on any process with a copy and `D ≥ 1`, the unrestricted
condition `ΛP(thread, age) ≤ Λ c u` of P0266's `algT_arr` fails for `margP` (at a large age), while
`Pool.P0275.margP_hΛ'` gives the hypothesis `hΛ'` of `algT_arr_age` for it (see `algT_arr_age_margP_link`). -/
theorem margP_not_unrestricted [Nonempty ι] (T : ℕ) {δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ : ℝ} (Θn : ℕ)
    (hcB : 0 ≤ (Pool.P0225.withAlgG P η L N G γ wE ρG).cB) (hLb : 0 ≤ Lb) (hLs : 0 < Ls) (hM : 0 < M) (hρ : 0 ≤ ρ)
    (hn : 0 < nn) (hT : 0 ≤ TT) (hΘ : 0 ≤ Θ) (hD : 0 < P.D) :
    ¬ ∀ c u, Pool.P0250.ΛP (Pool.P0275.margP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn) η L N G γ wE ρG
        T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ
        (min (Pool.P0065.curT
          (Pool.P0225.withAlgG (Pool.P0275.margP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn) η L N G γ wE ρG).E
          (Pool.P0225.withAlgG (Pool.P0275.margP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn) η L N G γ wE ρG).thr0
          (Pool.P0225.withAlgG (Pool.P0275.margP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn) η L N G γ wE ρG).D
          (Pool.P0225.withAlgG (Pool.P0275.margP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn) η L N G γ wE ρG).Bt
          c (u + 1))
          ((Pool.P0225.withAlgG (Pool.P0275.margP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn) η L N G γ wE ρG).D - 1))
        (u + 1 - (Pool.P0225.withAlgG (Pool.P0275.margP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn) η L N G γ wE ρG).E c) ≤
      (Pool.P0225.withAlgG (Pool.P0275.margP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn) η L N G γ wE ρG).Λ c u := by
  intro h
  choose f hf using fun j => ΛPc_lt_ΛP_eventually P η L N G γ wE ρG T (δ := δ) (Lc := Lc) (Lt := Lt) (κ := κ)
    Θn j hcB hLb hLs hM hρ hn hT hΘ
  set mm := ∑ j ∈ Finset.range P.D, f j with hmm
  let c : ι := Classical.arbitrary ι
  have h1 := h c (P.E c + mm)
  set j0 := min (Pool.P0065.curT P.E P.thr0 P.D P.Bt c (P.E c + mm + 1)) (P.D - 1) with hj0
  have hj0D : j0 < P.D := by omega
  have hage : P.E c + mm + 1 - P.E c = mm + 1 := by omega
  have hfj : f j0 ≤ mm + 1 := by
    have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj0D)
    omega
  have hlt := hf j0 (mm + 1) hfj
  change Pool.P0250.ΛP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ j0 (P.E c + mm + 1 - P.E c) ≤
    Pool.P0268.ΛPc P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn j0 (P.E c + mm + 1 - P.E c) at h1
  rw [hage] at h1
  linarith

/-- **`algT_arr_age` applies to `margP` with its margin hypothesis discharged by `Pool.P0275.margP_hΛ'`**: the
hypothesis `hΛ'` of `algT_arr_age` at `P := margP …` is exactly `margP_hΛ'` (the remaining hypotheses are those of
`algT_arr_age` for the process `margP …`, which differs from `P` only in its margins `Λ`). -/
theorem algT_arr_age_margP_link (T : ℕ) (δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ : ℝ) (Θn : ℕ) :
    ∀ c u, Pool.P0268.ΛPc (Pool.P0275.margP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn) η L N G γ wE ρG T δ
        Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn
        (min (Pool.P0065.curT
          (Pool.P0225.withAlgG (Pool.P0275.margP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn) η L N G γ wE ρG).E
          (Pool.P0225.withAlgG (Pool.P0275.margP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn) η L N G γ wE ρG).thr0
          (Pool.P0225.withAlgG (Pool.P0275.margP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn) η L N G γ wE ρG).D
          (Pool.P0225.withAlgG (Pool.P0275.margP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn) η L N G γ wE ρG).Bt
          c (u + 1))
          ((Pool.P0225.withAlgG (Pool.P0275.margP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn) η L N G γ wE ρG).D - 1))
        (u + 1 - (Pool.P0225.withAlgG (Pool.P0275.margP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn) η L N G γ wE ρG).E c) ≤
      (Pool.P0225.withAlgG (Pool.P0275.margP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn) η L N G γ wE ρG).Λ c u :=
  Pool.P0275.margP_hΛ' P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn

end MargP

end Pool.P0279.Tests
