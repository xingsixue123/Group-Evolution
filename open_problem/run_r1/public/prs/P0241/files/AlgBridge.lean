import Pool.P0226.Act
import Pool.P0223.CreditD

/-!
# ALG's interval guarantees for P0223's credit term, from P0186's `ActHyp`

P0223's `credit_D` needs `hint` (ALG within `ρ₀ + V[a,b)` of BASE on every interval) and `hA` (ALG within `r x t` of
copy `x` on every window where `x` is active). Both follow from P0186's per-run hypotheses by chaining `htrue`, the
learner inequalities `hLB`/`hL`, the IX tails `hIXB`/`hIX` and the draw tail `hDr`.
-/

open Finset Pool.P0089 Pool.P0194 Pool.P0001 Pool.P0050 Pool.P0212 Pool.P0220 Pool.P0224 Pool.P0226

namespace Pool.P0241

section Generic

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {E : ι → ℕ} {thr0 : ι → ℕ} {θ : ℝ}
  {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}
  {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {aux0 : Finset ι}
  {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool}
  {ℓ cI : ℕ → ι → ℝ} {A Atrue V cB drawn bpol Bhat : ℕ → ℝ} {α Γ Ψ : ℝ} {W WD WB : ℕ → ℝ}

/-- **ALG against BASE on every interval** (chain `htrue`, `hLB`, `hIXB`, `hDr`). -/
theorem alg_vs_base
    (H : Pool.P0186.ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W WD WB)
    (s s' : ℕ) (hss : s ≤ s') :
    ∑ u ∈ Ico s s', Atrue u ≤ ∑ u ∈ Ico s s', bpol u + (Ψ + α + Γ) + WD (s' - s) + ∑ u ∈ Ico s s', V u := by
  have h1 := H.htrue s s' hss
  have h2 := H.hLB s s' hss
  have h3 := H.hIXB s s' hss
  have h4 := H.hDr s s' hss
  linarith

/-- **ALG against an actively present copy** (chain `htrue`, `hL`, `hIX`). -/
theorem alg_vs_copy
    (H : Pool.P0186.ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W WD WB)
    (f : ι) (s s' : ℕ) (hss : s ≤ s') (hP : Pool.P0186.PresAct E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s') :
    ∑ u ∈ Ico s s', Atrue u ≤ ∑ u ∈ Ico s s', ℓ u f + (Ψ + α + Γ) + ∑ u ∈ Ico s s', V u := by
  have h1 := H.htrue s s' hss
  have h2 := H.hL f s s' hss hP
  have h3 := H.hIX f s s' hss hP
  linarith

/-- `Ψ + α + Γ ≥ 0` for any `ActHyp` (its interval inequalities on an empty interval). -/
theorem psi_nonneg
    (H : Pool.P0186.ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W WD WB) :
    0 ≤ Ψ + α + Γ := by
  have h1 := H.htrue 0 0 le_rfl
  have h2 := H.hLB 0 0 le_rfl
  have h3 := H.hIXB 0 0 le_rfl
  simp at h1 h2 h3
  linarith

end Generic

section Inst

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι]
  (P : ParD n ι) (η : ℝ) (L N G : ℕ) (γ wE : ℝ) (ρr : AState ι → Finset ι → ℝ) (ℓ : LossSeq n)
  (ω : ℕ → RC (withAlg P η L N G γ wE ρr)) (ωs : ι → Bool)
  (φ : ℕ → ℕ → ℕ → Fin (withAlg P η L N G γ wE ρr).K → ι → Bool) (T : ℕ)

/-- P0226's `ActHyp` data for P0194's process with P0212's ALG (any `A`, `V`, `α`, `Γ`, `Ψ` and tails; the true,
draw and comparator sequences are P0226's truncated ones). -/
abbrev ActHypD (cI : ℕ → ι → ℝ) (A V cB drawn Bhat : ℕ → ℝ) (α Γ Ψ : ℝ) (W WD WB : ℕ → ℝ) : Prop :=
  Pool.P0186.ActHyp (withAlg P η L N G γ wE ρr).E (withAlg P η L N G γ wE ρr).thr0 (withAlg P η L N G γ wE ρr).θ
    (withAlg P η L N G γ wE ρr).R (withAlg P η L N G γ wE ρr).K (withAlg P η L N G γ wE ρr).D
    (withAlg P η L N G γ wE ρr).Lv (withAlg P η L N G γ wE ρr).Bt (withAlg P η L N G γ wE ρr).lev
    (Pool.P0176.dzUpd (withAlg P η L N G γ wE ρr).D (withAlg P η L N G γ wE ρr).Lv (withAlg P η L N G γ wE ρr).sl 1 1
      (withAlg P η L N G γ wE ρr).xr (ℓr (withAlg P η L N G γ wE ρr) ℓ) (rhD (withAlg P η L N G γ wE ρr) ℓ ω)
      (withAlg P η L N G γ wE ρr).lay (zc (withAlg P η L N G γ wE ρr) ω)) ∅ ωs φ
    (ℓt P η L N G γ wE ρr ℓ T) cI A (aPt P η L N G γ wE ρr ℓ ω ωs φ T) V cB drawn
    (bPt P η L N G γ wE ρr ℓ ω T) Bhat α Γ Ψ W WD WB

/-- **P0223's `hint` for P0194/P0212** from P0226's `ActHyp` data (with `WD ≤ 0`, as in P0226): ALG within
`(Ψ + α + Γ) + V[a,b)` of BASE on every `[a,b) ⊆ [0,T)` (`c = 0`). -/
theorem hint_of_actHyp {cI : ℕ → ι → ℝ} {A V cB drawn Bhat : ℕ → ℝ} {α Γ Ψ : ℝ} {W WD WB : ℕ → ℝ}
    (H : ActHypD P η L N G γ wE ρr ℓ ω ωs φ T cI A V cB drawn Bhat α Γ Ψ W WD WB) (hWD : ∀ m, WD m ≤ 0) :
    ∀ a b, a ≤ b → b ≤ T →
      -Pool.P0154.isum (fun u => bPol (withAlg P η L N G γ wE ρr) ℓ ω u -
          aPol (withAlg P η L N G γ wE ρr) ℓ ωs φ ω u) a b ≤
        (Ψ + α + Γ) + Pool.P0154.isum V a b + 0 * Real.sqrt ((b : ℝ) - a) := by
  intro a b hab hbT
  have h := alg_vs_base H a b hab
  have ea : ∑ u ∈ Ico a b, aPt P η L N G γ wE ρr ℓ ω ωs φ T u =
      ∑ u ∈ Ico a b, aPol (withAlg P η L N G γ wE ρr) ℓ ωs φ ω u :=
    Finset.sum_congr rfl fun u hu => by
      simp only [Finset.mem_Ico] at hu; unfold aPt; rw [if_pos (by omega)]
  have eb : ∑ u ∈ Ico a b, bPt P η L N G γ wE ρr ℓ ω T u =
      ∑ u ∈ Ico a b, bPol (withAlg P η L N G γ wE ρr) ℓ ω u :=
    Finset.sum_congr rfl fun u hu => by
      simp only [Finset.mem_Ico] at hu; unfold bPt; rw [if_pos (by omega)]
  rw [ea, eb] at h
  have hw := hWD (b - a)
  unfold Pool.P0154.isum
  rw [Finset.sum_sub_distrib]
  linarith

/-- **P0223's `hA` for P0194/P0212** from P0226's `ActHyp` data: ALG within `r x t = (Ψ + α + Γ) + V[E x, t)` of
copy `x` over every window `[E x, t) ⊆ [0,T)` on which `x` is active. -/
theorem hA_of_actHyp (hD : 0 < P.D) (hLv : 0 < P.Lv) (hlev : ∀ r a, P.lev r a + 1 < P.Lv)
    {cI : ℕ → ι → ℝ} {A V cB drawn Bhat : ℕ → ℝ} {α Γ Ψ : ℝ} {W WD WB : ℕ → ℝ}
    (H : ActHypD P η L N G γ wE ρr ℓ ω ωs φ T cI A V cB drawn Bhat α Γ Ψ W WD WB) :
    ∀ x t, t ≤ T → (withAlg P η L N G γ wE ρr).E x < t →
      (∀ u, (withAlg P η L N G γ wE ρr).E x ≤ u → u < t → x ∈ active (withAlg P η L N G γ wE ρr) ℓ ω ωs φ u) →
      Pool.P0154.isum (fun u => aPol (withAlg P η L N G γ wE ρr) ℓ ωs φ ω u) ((withAlg P η L N G γ wE ρr).E x) t ≤
        Pool.P0154.isum (fun u => ℓr (withAlg P η L N G γ wE ρr) ℓ u x) ((withAlg P η L N G γ wE ρr).E x) t +
          ((Ψ + α + Γ) + Pool.P0154.isum V ((withAlg P η L N G γ wE ρr).E x) t) := by
  intro x t htT hEt hact
  have hP := (Pool.P0208.presAct_iff (withAlg P η L N G γ wE ρr) ℓ ω ωs φ hD hLv hlev x _ t).2 hact
  have h := alg_vs_copy H x _ t hEt.le hP
  have ea : ∑ u ∈ Ico ((withAlg P η L N G γ wE ρr).E x) t, aPt P η L N G γ wE ρr ℓ ω ωs φ T u =
      ∑ u ∈ Ico ((withAlg P η L N G γ wE ρr).E x) t, aPol (withAlg P η L N G γ wE ρr) ℓ ωs φ ω u :=
    Finset.sum_congr rfl fun u hu => by
      simp only [Finset.mem_Ico] at hu; unfold aPt; rw [if_pos (by omega)]
  have el : ∑ u ∈ Ico ((withAlg P η L N G γ wE ρr).E x) t, ℓt P η L N G γ wE ρr ℓ T u x =
      ∑ u ∈ Ico ((withAlg P η L N G γ wE ρr).E x) t, ℓr (withAlg P η L N G γ wE ρr) ℓ u x :=
    Finset.sum_congr rfl fun u hu => by
      simp only [Finset.mem_Ico] at hu; unfold ℓt; rw [if_pos (by omega)]
  rw [ea, el] at h
  unfold Pool.P0154.isum
  linarith

/-- **P0194's probing term with P0212's ALG, pathwise, from P0226's `ActHyp` data** (P0223's `probe_credit_pathD`
with `hint`/`hA` discharged): `ρ₀ = Ψ + α + Γ`, `v = V` (ALG's per-round variance/slack term of this path), `c = 0`,
`r x t = (Ψ + α + Γ) + V[E x, t)`. -/
theorem probe_credit_actHyp (hD : 0 < P.D) (hLv : 0 < P.Lv) (hlev : ∀ r a, P.lev r a + 1 < P.Lv)
    {cI : ℕ → ι → ℝ} {A V cB drawn Bhat : ℕ → ℝ} {α Γ Ψ : ℝ} {W WD WB : ℕ → ℝ}
    (H : ActHypD P η L N G γ wE ρr ℓ ω ωs φ T cI A V cB drawn Bhat α Γ Ψ W WD WB) (hWD : ∀ m, WD m ≤ 0)
    (hV : ∀ u, 0 ≤ V u)
    (rc0 : RC (withAlg P η L N G γ wE ρr)) (hT : 1 ≤ T) {Lw : ℝ} (hLw : 0 < Lw)
    (hB : 0 < (withAlg P η L N G γ wE ρr).Bmin) (hlay : Pool.P0191.LayOK (withAlg P η L N G γ wE ρr).sl
      (withAlg P η L N G γ wE ρr).lay)
    (hxr : ∀ j, 0 < (withAlg P η L N G γ wE ρr).xr j)
    (hanti : ∀ i j : Fin (withAlg P η L N G γ wE ρr).D, i ≤ j →
      (withAlg P η L N G γ wE ρr).xr j ≤ (withAlg P η L N G γ wE ρr).xr i)
    (hcB : 0 ≤ (withAlg P η L N G γ wE ρr).cB) (hΛ0 : ∀ x c, 0 ≤ (withAlg P η L N G γ wE ρr).Λ x c)
    (hfit : ∀ t < T, Pool.P0176.Fits (withAlg P η L N G γ wE ρr).Lv (withAlg P η L N G γ wE ρr).sl
      (sp (withAlg P η L N G γ wE ρr) ℓ ω ωs φ t))
    (hgS : ∀ x, Pool.P0158.GoodV (Pool.P0203.DS (withAlg P η L N G γ wE ρr) ℓ ωs φ rc0 x)
      (Pool.P0203.gateS (withAlg P η L N G γ wE ρr) ℓ ωs φ rc0 x) (Pool.P0203.rS (withAlg P η L N G γ wE ρr) x)
      (Pool.P0158.rmax1 (Pool.P0203.rS (withAlg P η L N G γ wE ρr) x)) Lw T (Pool.P0203.pre _ ω T))
    (hgB : Pool.P0158.GoodV (Pool.P0216.DB (withAlg P η L N G γ wE ρr) ℓ rc0) (fun _ _ => true)
      (fun _ => (withAlg P η L N G γ wE ρr).cB) (Pool.P0158.rmax1 (fun _ => (withAlg P η L N G γ wE ρr).cB)) Lw T
      (Pool.P0203.pre _ ω T)) :
    ∑ u ∈ range T, ∑ s : (Σ j : Fin (withAlg P η L N G γ wE ρr).D, Fin ((withAlg P η L N G γ wE ρr).sl j)),
        (withAlg P η L N G γ wE ρr).xr s.1 * (slotVal (withAlg P η L N G γ wE ρr) ℓ ωs φ ω u s -
          bPol (withAlg P η L N G γ wE ρr) ℓ ω u) ≤
      ∑ x ∈ univ.filter (fun x => (withAlg P η L N G γ wE ρr).E x < T),
          Pool.P0209.rateD (withAlg P η L N G γ wE ρr) ℓ ωs φ ω
              (Pool.P0223.bOf (withAlg P η L N G γ wE ρr) ℓ ωs φ hD hLv hlev ω T x - 1) x *
            (Pool.P0223.MOfW (withAlg P η L N G γ wE ρr) Lw
              (Pool.P0223.bOf (withAlg P η L N G γ wE ρr) ℓ ωs φ hD hLv hlev ω T x) x +
              (withAlg P η L N G γ wE ρr).Bmin)
        + (((∑ j : Fin (withAlg P η L N G γ wE ρr).D, ((withAlg P η L N G γ wE ρr).sl j : ℝ)) *
            ∑ j : Fin (withAlg P η L N G γ wE ρr).D, (withAlg P η L N G γ wE ρr).xr j) *
          Pool.P0154.isum (fun u => bPol (withAlg P η L N G γ wE ρr) ℓ ω u -
            aPol (withAlg P η L N G γ wE ρr) ℓ ωs φ ω u) 0 T
        + ∑ j : Fin (withAlg P η L N G γ wE ρr).D, (withAlg P η L N G γ wE ρr).xr j *
          ((∑ j : Fin (withAlg P η L N G γ wE ρr).D, ((withAlg P η L N G γ wE ρr).sl j : ℝ)) * (Ψ + α + Γ) *
            (2 * (Pool.P0223.Wj (withAlg P η L N G γ wE ρr) ℓ ωs φ hD hLv hlev ω T j).card + 1)
          + (∑ j : Fin (withAlg P η L N G γ wE ρr).D, ((withAlg P η L N G γ wE ρr).sl j : ℝ)) *
            Pool.P0154.isum V 0 T
          + (∑ j : Fin (withAlg P η L N G γ wE ρr).D, ((withAlg P η L N G γ wE ρr).sl j : ℝ)) * 0 *
            (Real.sqrt T * Real.sqrt (2 * (Pool.P0223.Wj (withAlg P η L N G γ wE ρr) ℓ ωs φ hD hLv hlev ω T j).card + 1))
          + ∑ i ∈ Pool.P0223.Wj (withAlg P η L N G γ wE ρr) ℓ ωs φ hD hLv hlev ω T j,
              max 0 ((Ψ + α + Γ) + Pool.P0154.isum V ((withAlg P η L N G γ wE ρr).E i.1) i.2))) :=
  Pool.P0223.probe_credit_pathD (withAlg P η L N G γ wE ρr) ℓ ωs φ hD hLv hlev rc0 ω T hT hLw hB hlay hxr hanti hcB
    hΛ0 hfit hgS hgB V (Ψ + α + Γ) 0 hV (psi_nonneg H) le_rfl (hint_of_actHyp P η L N G γ wE ρr ℓ ω ωs φ T H hWD)
    (fun x t => (Ψ + α + Γ) + Pool.P0154.isum V ((withAlg P η L N G γ wE ρr).E x) t)
    (hA_of_actHyp P η L N G γ wE ρr ℓ ω ωs φ T hD hLv hlev H)

end Inst

end Pool.P0241
