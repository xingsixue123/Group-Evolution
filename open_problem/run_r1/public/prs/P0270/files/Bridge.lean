import Pool.P0270.Congr
import Pool.P0207.Assemble
import Pool.P0210.Split

/-!
# The bad-start counts of P0242/P0250's walk are P0207's prefix-driven counts
-/

namespace Pool.P0270

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0176 Pool.P0200 Pool.P0207

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : ParD n ι) (ℓ : LossSeq n)

/-- `dzUpd` at unit `a` reads the rule and the slot coins only at `a`. -/
theorem dzUpd_congr_at (Lv : ℕ) (sl : Fin P.D → ℕ) (B : ℕ) (Bm : ℝ) (xr : Fin P.D → ℝ) (ℓr : ℕ → ι → ℝ)
    {rh rh' : ℕ → ι → (ℕ → ℝ) → Bool} (lay : (j : Fin P.D) → Finset ι → Fin (sl j) → Option ι)
    {z z' : ℕ → Fin B → RT P.D sl} {a : ℕ} (hrh : rh a = rh' a) (hz : z a = z' a) :
    dzUpd P.D Lv sl B Bm xr ℓr rh lay z a = dzUpd P.D Lv sl B Bm xr ℓr rh' lay z' a := by
  unfold dzUpd dzUpdO
  rw [hrh, hz]

variable (rc0 : RC P)

/-- On a coin prefix `yy` of length `T`, P0194's rule and slot coins (on `yy` extended by `rc0`) agree before `T` with
the prefix rule `rhXR` and the prefix slot coins `zE` (the ingredients of P0207's `dzRun_eq`). -/
theorem upd_agree {T : ℕ} (yy : Fin T → RC P) (lay : (j : Fin P.D) → Finset ι → Fin (P.sl j) → Option ι) :
    ∀ a < T, dzUpd P.D P.Lv P.sl 1 1 P.xr (ℓr P ℓ) (rhD P ℓ (Pool.P0210.extR P rc0 yy)) lay
        (zc P (Pool.P0210.extR P rc0 yy)) a =
      dzUpd P.D P.Lv P.sl 1 1 P.xr (ℓr P ℓ) (rhXR P ℓ (extE (Pool.P0207.extR P) none yy)) lay
        (zE P.sl 1 (zOfR P) yy) a := by
  intro a ha
  refine dzUpd_congr_at P P.Lv P.sl 1 1 P.xr (ℓr P ℓ) lay ?_ ?_
  · rw [rhD_eq]
    exact causal_rhXR P ℓ _ _ a fun v hv => by
      simp only [extE, Pool.P0210.extR, dif_pos (show v < T by omega)]
  · funext t
    simp only [zc, zE, extZ, Pool.P0210.extR, dif_pos ha, zOfR]

open Classical in
/-- **Bridge.** For P0194's process with the entry-order layout and P0085's schedule `levTh Ld`, the bad epoch-start
count of thread `j` of P0242/P0250's walk (mixed outcomes of the actual run and the forced copy-last runs, read on
the round-coin prefix `yy` extended by `rc0`, horizon `T`) is the count of P0207's prefix-driven runs (rule `rhXR` of
the prefix's external history, prefix slot coins `zE`), the one `exp_walkRHS_round` averages. -/
theorem nBad_eq (hlay : P.lay = sortLay P.sl) {Ld : ℕ} (hlev : P.lev = Pool.P0085.levTh Ld P.Bt) {T : ℕ}
    (yy : Fin T → RC P) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool) (cstar : ℕ → ℕ → ι) (j : ℕ) :
    Pool.P0135.nBadB T P.Bt (fun τ r => Pool.P0186.outMix P.E P.thr0 P.θ P.R P.K P.D P.Lv P.Bt P.lev
      (dzUpd P.D P.Lv P.sl 1 1 P.xr (ℓr P ℓ) (rhD P ℓ (Pool.P0210.extR P rc0 yy)) P.lay
        (zc P (Pool.P0210.extR P rc0 yy))) ∅
      (fun c' => dzUpd P.D P.Lv P.sl 1 1 P.xr (ℓr P ℓ) (rhD P ℓ (Pool.P0210.extR P rc0 yy)) (lastLay P.sl c')
        (zc P (Pool.P0210.extR P rc0 yy)))
      (fun _ => ∅) (P.D - 1) T ωs φ (cstar r τ)) j =
    Pool.P0135.nBadB T P.Bt (fun τ r => Pool.P0186.outMix P.E P.thr0 P.θ P.R P.K P.D P.Lv P.Bt
      (Pool.P0085.levTh Ld P.Bt)
      (dzUpd P.D P.Lv P.sl 1 1 P.xr (ℓr P ℓ) (rhXR P ℓ (extE (Pool.P0207.extR P) none yy)) (sortLay P.sl)
        (zE P.sl 1 (zOfR P) yy)) ∅
      (fun c' => dzUpd P.D P.Lv P.sl 1 1 P.xr (ℓr P ℓ) (rhXR P ℓ (extE (Pool.P0207.extR P) none yy))
        (lastLay P.sl c') (zE P.sl 1 (zOfR P) yy))
      (fun _ => ∅) (P.D - 1) T ωs φ (cstar r τ)) j := by
  rw [hlay, hlev]
  unfold Pool.P0135.nBadB
  congr 1
  refine Finset.filter_congr fun s _ => ?_
  beta_reduce
  rw [outMix_congr P.E P.thr0 P.θ P.R P.K P.D P.Lv P.Bt (Pool.P0085.levTh Ld P.Bt) ∅ (fun _ => ∅) (P.D - 1) T ωs φ
    (upd_agree P ℓ rc0 yy (sortLay P.sl)) (fun c' => upd_agree P ℓ rc0 yy (lastLay P.sl c')) (cstar j s)]

end Pool.P0270
