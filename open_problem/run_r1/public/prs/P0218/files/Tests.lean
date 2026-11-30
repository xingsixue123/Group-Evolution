import Pool.P0218.RecUp
import Pool.P0208.Tests

/-! Tests for the record upper tail, on P0203's instance `parL` and P0194's instance `par`. -/

open Finset Pool.P0001 Pool.P0194 Pool.P0203 Pool.P0203.Tests Pool.P0208.Tests Pool.P0218

open Pool.P0050

namespace Pool.P0218.Tests

/-- **Positive control for `hup_rec`** (sampled branch, all hypotheses discharged): on `parL` with the copy sampled,
horizon `T = 1`, `L = 2`, record `[0, 1)`: the record's data gain at most the loss plus the width. -/
theorem hup_rec_parL (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool)
    (rc0 : RC parL) :
    ∑ u ∈ Ico (parL.E 0) 1, Pool.P0105.incrOf (Pool.P0186.recD parL.E parL.thr0 parL.θ parL.R parL.K parL.D parL.Lv
      parL.Bt parL.lev
      (Pool.P0176.dzUpd parL.D parL.Lv parL.sl 1 1 parL.xr (ℓr parL ℓ) (rhD parL ℓ ω) parL.lay (zc parL ω)) ∅
      (fun c' => Pool.P0176.dzUpd parL.D parL.Lv parL.sl 1 1 parL.xr (ℓr parL ℓ) (rhD parL ℓ ω)
        (Pool.P0176.lastLay parL.sl c') (zc parL ω)) (fun _ => ∅) (fun _ => true) φ 0) u 0 ≤
      ∑ u ∈ Ico (parL.E 0) 1, ℓr parL ℓ u 0 +
      Pool.P0158.widV (∑ u ∈ Ico (parL.E 0) 1, rS parL 0 u) (Pool.P0158.rmax1 (rS parL 0) (parL.E 0) 1) 2 :=
  hup_rec parL ℓ ω (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) rc0 0 1
    (fun _ => goodV_parL ℓ φ rc0 0 1 (by norm_num) _) (fun _ u _ => fits_parL _)
    (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) 1 (by norm_num) le_rfl
    (fun u h1 h2 => absurd h2 (by show ¬ u < 1; simp at h1; omega))

open Classical in
/-- `prob_not_goodRec` instantiates on `parL`. -/
theorem goodRec_parL (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) (rc0 : RC parL) {L : ℝ}
    (hL : 0 < L) (T : ℕ) :
    (∑ ω : Fin T → RC parL, Pool.P0092.wgt (nuD parL isLaw_parL (by norm_num)) ω *
      if (∀ c, Pool.P0158.GoodV (DS parL ℓ (fun _ => true) φ rc0 c) (gateS parL ℓ (fun _ => true) φ rc0 c)
            (rS parL c) (Pool.P0158.rmax1 (rS parL c)) L T ω) ∧
          (∀ c, Pool.P0158.GoodV (DS (PL parL c) ℓ (Pool.P0065.forceS (fun _ => true) c)
              (Pool.P0065.forceF parL.K φ c) rc0 c)
            (gateS (PL parL c) ℓ (Pool.P0065.forceS (fun _ => true) c) (Pool.P0065.forceF parL.K φ c) rc0 c)
            (rS parL c) (Pool.P0158.rmax1 (rS parL c)) L T ω)
      then (0 : ℝ) else 1) ≤
      2 * (Fintype.card (Fin 1) * (2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-L))) := by
  have h := prob_not_goodRec parL ℓ (fun _ => true) φ isLaw_parL (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) layOK_parL (fun _ => by norm_num) (fun _ => by norm_num) rc0 hL T
  convert h

/-- **Negative control for `incr_zero`'s hypothesis `c ∉ aux`**: on P0194's instance, after a slot round 0 the copy
is retired at round 1, and a retired copy's data then grow by the fake increment `1`, not `0`. -/
theorem retired_gains (ℓ : LossSeq 2) (ω : ℕ → RC Pool.P0194.Tests.par) (φ : ℕ → ℕ → ℕ → Fin Pool.P0194.Tests.par.K → Fin 1 → Bool)
    (h : (ω 0).1 = some (some ⟨0, 0⟩)) :
    Pool.P0105.incrOf (datOf Pool.P0194.Tests.par ℓ ω (fun _ => true) φ) 1 0 = 1 :=
  Pool.P0207.dz_incr_retired Pool.P0194.Tests.par.Lv Pool.P0194.Tests.par.sl 1 1 Pool.P0194.Tests.par.xr (ℓr Pool.P0194.Tests.par ℓ) (rhD Pool.P0194.Tests.par ℓ ω) Pool.P0194.Tests.par.E Pool.P0194.Tests.par.thr0 Pool.P0194.Tests.par.θ Pool.P0194.Tests.par.R Pool.P0194.Tests.par.K
    Pool.P0194.Tests.par.Bt Pool.P0194.Tests.par.lev Pool.P0194.Tests.par.lay (zc Pool.P0194.Tests.par ω) (fun _ => true) φ (Pool.P0194.Tests.retire_fires ℓ ω φ h)

/-! ### The forced-run (unsampled) branch on `parL` -/

/-- On `parL`'s forced parameters (layout `lastLay 0`, forced bits) every gated slot error is in `[−2, 2]`. -/
theorem abs_DS_le_PL (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) (rc0 : RC (PL parL 0))
    (c : Fin 1) (u : ℕ) (ω : Fin (u + 1) → RC (PL parL 0)) :
    |DS (PL parL 0) ℓ (Pool.P0065.forceS (fun _ => false) 0) (Pool.P0065.forceF parL.K φ 0) rc0 c u ω| ≤ 2 := by
  have hc : c = 0 := Subsingleton.elim _ _
  subst hc
  obtain ⟨hI, hlow⟩ := incrV_DS (PL parL 0) ℓ (Pool.P0065.forceS (fun _ => false) 0)
    (Pool.P0065.forceF parL.K φ 0) rc0 isLaw_parL (by show 0 < parL.N; norm_num) (by show 0 < parL.D; norm_num)
    (by show 0 < parL.Lv; norm_num) (fun r a => by show parL.lev r a + 1 < parL.Lv; norm_num)
    (Pool.P0191.layOK_last parL.sl 0) (fun j => by show 0 < parL.xr j; norm_num)
    (fun j => by show parL.xr j ≤ 1; norm_num) 0
  have e : ω = Fin.snoc (Fin.init ω) (ω (Fin.last u)) := (Fin.snoc_init_self ω).symm
  rw [e]
  have h1 := hI.up u (Fin.init ω) (ω (Fin.last u))
  have h2 := hlow u (Fin.init ω) (ω (Fin.last u))
  have hr : rS (PL parL 0) 0 u = 2 := rS_parL u
  rw [hr] at h1 h2
  exact abs_le.2 ⟨h2, h1⟩

/-- The forced run's good event holds deterministically on `parL` when `L > T`. -/
theorem goodV_PL (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) (rc0 : RC (PL parL 0)) (c : Fin 1)
    {L : ℝ} (T : ℕ) (hLT : (T : ℝ) < L) (ω : Fin T → RC (PL parL 0)) :
    Pool.P0158.GoodV (DS (PL parL 0) ℓ (Pool.P0065.forceS (fun _ => false) 0) (Pool.P0065.forceF parL.K φ 0) rc0 c)
      (gateS (PL parL 0) ℓ (Pool.P0065.forceS (fun _ => false) 0) (Pool.P0065.forceF parL.K φ 0) rc0 c)
      (rS parL c) (Pool.P0158.rmax1 (rS parL c)) L T ω := by
  intro a b _ _
  have h := abs_runSum_gD_le
    (DS (PL parL 0) ℓ (Pool.P0065.forceS (fun _ => false) 0) (Pool.P0065.forceF parL.K φ 0) rc0 c)
    (gateS (PL parL 0) ℓ (Pool.P0065.forceS (fun _ => false) 0) (Pool.P0065.forceF parL.K φ 0) rc0 c)
    (by norm_num) (abs_DS_le_PL ℓ φ rc0 c) a b T ω
  have hL0 : 0 < L := lt_of_le_of_lt (Nat.cast_nonneg T) hLT
  have hρ : 1 ≤ Pool.P0158.rmax1 (rS parL c) a b := le_max_left _ _
  have hs : 0 ≤ √((∑ s ∈ Ico a b, rS parL c s) * L) := Real.sqrt_nonneg _
  unfold Pool.P0158.widV
  nlinarith

/-- **Positive control for `hup_rec`'s forced-run branch** (copy UNSAMPLED, `ωs = false`): on `parL`, horizon
`T = 1`, `L = 2`, record `[0, 1)`; the forced run's good event (`goodV_PL`) and fit (`fits_parL`) discharge `hgF`,
`hfF`; the actual-run hypotheses are vacuous. -/
theorem hup_rec_forced (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool)
    (rc0 : RC parL) :
    ∑ u ∈ Ico (parL.E 0) 1, Pool.P0105.incrOf (Pool.P0186.recD parL.E parL.thr0 parL.θ parL.R parL.K parL.D parL.Lv
      parL.Bt parL.lev
      (Pool.P0176.dzUpd parL.D parL.Lv parL.sl 1 1 parL.xr (ℓr parL ℓ) (rhD parL ℓ ω) parL.lay (zc parL ω)) ∅
      (fun c' => Pool.P0176.dzUpd parL.D parL.Lv parL.sl 1 1 parL.xr (ℓr parL ℓ) (rhD parL ℓ ω)
        (Pool.P0176.lastLay parL.sl c') (zc parL ω)) (fun _ => ∅) (fun _ => false) φ 0) u 0 ≤
      ∑ u ∈ Ico (parL.E 0) 1, ℓr parL ℓ u 0 +
      Pool.P0158.widV (∑ u ∈ Ico (parL.E 0) 1, rS parL 0 u) (Pool.P0158.rmax1 (rS parL 0) (parL.E 0) 1) 2 :=
  hup_rec parL ℓ ω (fun _ => false) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) rc0 0 1
    (fun h => absurd h (by simp)) (fun h => absurd h (by simp))
    (fun _ => goodV_PL ℓ φ rc0 0 1 (by norm_num) _) (fun _ u _ => fits_parL _) 1 (by norm_num) le_rfl
    (fun u h1 h2 => absurd h2 (by show ¬ u < 1; simp at h1; omega))

/-- **`hup_len` instantiates** (P0186's exact length-only form) on the forced branch, with the floor `xmin = 1/2`. -/
theorem hup_len_forced (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool)
    (rc0 : RC parL) :
    ∑ u ∈ Ico (parL.E 0) 1, Pool.P0105.incrOf (Pool.P0186.recD parL.E parL.thr0 parL.θ parL.R parL.K parL.D parL.Lv
      parL.Bt parL.lev
      (Pool.P0176.dzUpd parL.D parL.Lv parL.sl 1 1 parL.xr (ℓr parL ℓ) (rhD parL ℓ ω) parL.lay (zc parL ω)) ∅
      (fun c' => Pool.P0176.dzUpd parL.D parL.Lv parL.sl 1 1 parL.xr (ℓr parL ℓ) (rhD parL ℓ ω)
        (Pool.P0176.lastLay parL.sl c') (zc parL ω)) (fun _ => ∅) (fun _ => false) φ 0) u 0 ≤
      ∑ u ∈ Ico (parL.E 0) 1, ℓr parL ℓ u 0 +
      (fun m : ℕ => 2 * √(2 * ((m : ℝ) / (1 / 2))) + 2 * 2 / (1 / 2)) (1 - parL.E 0) :=
  hup_len parL ℓ ω (fun _ => false) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) rc0 0 (L := 2)
    (xmin := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (fun _ => le_rfl) 1
    (fun h => absurd h (by simp)) (fun h => absurd h (by simp))
    (fun _ => goodV_PL ℓ φ rc0 0 1 (by norm_num) _) (fun _ u _ => fits_parL _) 1 (by norm_num) le_rfl
    (fun u h1 h2 => absurd h2 (by show ¬ u < 1; simp at h1; omega))

end Pool.P0218.Tests
