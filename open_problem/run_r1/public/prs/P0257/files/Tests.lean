import Pool.P0257.Fit
import Pool.P0207.Tests

/-! # Tests for `Pool.P0257` on P0207's entry-order instance `parBig` (horizon `2`). -/

open Finset Pool.P0257 Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0176 Pool.P0065 Pool.P0207.Tests2

namespace Pool.P0257.Tests

/-- A `GoodAD` witness on `parBig` (horizon `2`, size bound `3`): two copies, `53` slots. -/
theorem goodAD_big (ℓ : LossSeq 2) (rc : Fin 2 → RC parBig) (ωs : Fin 2 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin parBig.K → Fin 2 → Bool) :
    Pool.P0185.GoodAD parBig.E parBig.thr0 parBig.θ parBig.R parBig.K parBig.D parBig.Lv parBig.Bt parBig.lev
      parBig.sl 1 1 parBig.xr (ℓr parBig ℓ)
      (Pool.P0207.rhXR parBig ℓ (Pool.P0200.extE (Pool.P0207.extR parBig) none rc)) 2 3 ωs φ
      (Pool.P0200.zE parBig.sl 1 (Pool.P0207.zOfR parBig) rc) := by
  refine ⟨fun u _ j => ?_, fun r _ l _ => ?_⟩
  · exact le_trans (Nat.succ_le_succ ((Finset.card_le_univ _).trans (by simp : Fintype.card (Fin 2) ≤ 2)))
      (by show 2 + 1 ≤ 53; norm_num)
  · exact le_trans (Nat.succ_le_succ ((Finset.card_le_univ _).trans (by simp : Fintype.card (Fin 2) ≤ 2))) le_rfl

/-- **Positive control of `fitAll_of_goodAD`**: on `parBig`, the actual run and the forced run of every unsampled
copy fit at every round before `2`, on every run. -/
theorem fitAll_big (ℓ : LossSeq 2) (rc₀ : RC parBig) (rc : Fin 2 → RC parBig) (ωs : Fin 2 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin parBig.K → Fin 2 → Bool) :
    FitAll parBig 2 ℓ rc₀ ωs φ rc :=
  fitAll_of_goodAD parBig rfl ℓ rc₀ rc ωs φ 3 (goodAD_big ℓ rc ωs φ)

attribute [local instance] Pool.P0082.coinFintype

open Classical in
/-- **`sum_not_fitAll_le` instantiated** on `parBig` at horizon `2` with every hypothesis discharged (P0221's
choices). Joint satisfiability only: with `q = 0`, `kk = 0` the right-hand side is above `1`. -/
theorem fitAll_instance (ℓ : LossSeq 2) (rc₀ : RC parBig) :
    ∑ ω2, Pool.P0048.wtv (Pool.P0091.pC (NE := 2) (D := parBig.D) (Lt := 0) (K := parBig.K) (1 : ℝ) 0) ω2 *
      ∑ rc : Fin 2 → RC parBig, Pool.P0202.pw (wR parBig) rc *
        (if FitAll parBig 2 ℓ rc₀ (Pool.P0082.ωsC parBig.E 2 parBig.D 0 parBig.K ω2)
            (Pool.P0082.φC 2 parBig.D 0 parBig.K ω2) rc then 0 else 1) ≤
      (2 : ℕ) * parBig.D * 0 + (2 : ℕ) * parBig.D * ((0 : ℕ) + 1) * parBig.K *
        Pool.P0042.delta (Fintype.card (Fin 2)) 0 parBig.R 0 16 :=
  sum_not_fitAll_le parBig rfl parBig_isLaw (by norm_num) ℓ rc₀ (by norm_num) le_rfl (by norm_num)
    (fun a b h => by simpa using h) parBig_bt (by norm_num) (fun r a => by
      have := Pool.P0062.levPR_le 0 ((a + 1) / 1 - 1)
      show Pool.P0085.levTh 0 (fun _ => 1) r a + 1 < 2
      unfold Pool.P0085.levTh; simp only at this ⊢; omega)
    (xmin := 1 / 106) (by norm_num) (fun _ => le_rfl) (by norm_num) le_rfl (by norm_num) 16 0 (by norm_num)
    (by norm_num) (by norm_num)
    (fun a _ r _ => by
      have := Pool.P0062.levPR_le 0 ((a + 1) / 1 - 1)
      show Pool.P0085.levTh 0 (fun _ => 1) r a ≤ 0
      unfold Pool.P0085.levTh; simp only at this ⊢; omega)
    2 0
    (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F _ => ?_)
      have hF : F.card ≤ 2 := by
        have := Finset.card_le_univ F; simpa using this
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero])
    16 (by norm_num) (by norm_num) (fun _ => by norm_num)

/-! ## Tight instances at round `0`: a negative control and a tight positive control of `fits_forced` -/

/-- `parBig` with `s` slots in its single thread. -/
noncomputable abbrev parS (s : ℕ) : ParD 2 (Fin 2) :=
  { parBig with sl := fun _ => s, lay := sortLay (fun _ => s), lay_mem := fun _ _ _ _ h => occSort_mem' h }

theorem pool0 (s : ℕ) (Q : ParD 2 (Fin 2)) (ℓ : LossSeq 2) (ω : ℕ → RC Q) (ωs : Fin 2 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin Q.K → Fin 2 → Bool) : (pool Q ℓ ω ωs φ 0).pools = fun _ _ => ∅ := rfl

theorem block0 (s : ℕ) (ℓ : LossSeq 2) (ω : ℕ → RC (parS s)) (ωs : Fin 2 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (parS s).K → Fin 2 → Bool) :
    blockMem (parS s).Lv (sp (parS s) ℓ ω ωs φ 0) 0 = univ.filter fun c : Fin 2 => c.val = 0 ∧ ωs c = true := by
  unfold sp
  rw [pool0 s]
  ext c
  have hI : Finset.Ioo (0 : ℕ) 1 = ∅ := by decide
  simp [blockMem, startPools, sample, inherit, newAtT, canonT, hI]
  constructor
  · rintro ⟨a, -, ha⟩
    split_ifs at ha <;> simp_all
    obtain ⟨rfl, h⟩ := ha; exact h
  · intro h; obtain ⟨rfl, h2⟩ := h; exact ⟨0, by norm_num, by simp [h2]⟩

theorem blockF0 (s : ℕ) (c : Fin 2) (ℓ : LossSeq 2) (ω : ℕ → RC (parS s)) (ωs : Fin 2 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (parS s).K → Fin 2 → Bool) :
    blockMem (parS s).Lv (sp (Pool.P0218.PL (parS s) c) ℓ ω ωs φ 0) 0 =
      univ.filter fun c : Fin 2 => c.val = 0 ∧ ωs c = true := by
  have h : sp (Pool.P0218.PL (parS s) c) ℓ ω ωs φ 0 = sp (parS s) ℓ ω ωs φ 0 := rfl
  rw [h, block0]

/-- `forceS (fun _ => false) 0` samples exactly copy `0`. -/
theorem forced_block (s : ℕ) (ℓ : LossSeq 2) (ω : ℕ → RC (parS s))
    (φ : ℕ → ℕ → ℕ → Fin (parS s).K → Fin 2 → Bool) :
    (blockMem (parS s).Lv (sp (Pool.P0218.PL (parS s) 0) ℓ ω (forceS (fun _ => false) 0)
      (forceF (parS s).K φ 0) 0) 0).card = 1 := by
  rw [blockF0]
  decide

theorem actual_block (s : ℕ) (ℓ : LossSeq 2) (ω : ℕ → RC (parS s))
    (φ : ℕ → ℕ → ℕ → Fin (parS s).K → Fin 2 → Bool) :
    (blockMem (parS s).Lv (sp (parS s) ℓ ω (fun _ => false) φ 0) 0).card = 0 := by
  rw [block0]
  decide

/-- **Negative control.** With `0` slots: at round `0` the actual run (nothing sampled) FITS, but the forced run of the
unsampled copy `0` does NOT fit. So `fits_forced`'s free-slot hypothesis `|block| + 1 ≤ sl` cannot be weakened to
`Fits` of the actual run. -/
theorem free_slot_needed (ℓ : LossSeq 2) (ω : ℕ → RC (parS 0))
    (φ : ℕ → ℕ → ℕ → Fin (parS 0).K → Fin 2 → Bool) :
    Fits (parS 0).Lv (parS 0).sl (sp (parS 0) ℓ ω (fun _ => false) φ 0) ∧
      ¬ Fits (parS 0).Lv (parS 0).sl (sp (Pool.P0218.PL (parS 0) 0) ℓ ω (forceS (fun _ => false) 0)
        (forceF (parS 0).K φ 0) 0) := by
  refine ⟨fun j => ?_, fun h => ?_⟩
  · have hj : (j : ℕ) = 0 := by have := j.2; change (j : ℕ) < 1 at this; omega
    rw [hj, actual_block]
  · have := h ⟨0, by norm_num⟩
    rw [forced_block] at this
    simp at this

/-- **Tight positive control.** With `1` slot: the actual run's block is empty, so the free-slot hypothesis
`0 + 1 ≤ 1` holds with equality, `fits_forced` applies, and the forced copy uses the free slot (its block has
`1 = sl` member). -/
theorem tight_forced (ℓ : LossSeq 2) (ω : ℕ → RC (parS 1))
    (φ : ℕ → ℕ → ℕ → Fin (parS 1).K → Fin 2 → Bool) :
    Fits (parS 1).Lv (parS 1).sl (sp (Pool.P0218.PL (parS 1) 0) ℓ ω (forceS (fun _ => false) 0)
        (forceF (parS 1).K φ 0) 0) ∧
      (blockMem (parS 1).Lv (sp (Pool.P0218.PL (parS 1) 0) ℓ ω (forceS (fun _ => false) 0)
        (forceF (parS 1).K φ 0) 0) 0).card = (parS 1).sl ⟨0, by norm_num⟩ := by
  refine ⟨fits_forced (parS 1) rfl ℓ ω (fun _ => false) φ rfl 0 (fun j => ?_), ?_⟩
  · have hj : (j : ℕ) = 0 := by have := j.2; change (j : ℕ) < 1 at this; omega
    rw [hj, actual_block]
  · rw [forced_block]

end Pool.P0257.Tests
