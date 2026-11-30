import Pool.P0252.Fits
import Pool.P0221.Tests

/-! # Tests: P0252's fit lemmas on P0221's instance `mB` (horizon `2`). -/

open Finset Pool.P0001 Pool.P0194 Pool.P0201 Pool.P0207.Tests2 Pool.P0221.Tests

namespace Pool.P0252.Tests

attribute [local instance] Pool.P0082.coinFintype

/-- `GoodR` is P0221's `GoodAD` form: P0221's witness `goodAD_mB` is a `GoodR` witness. -/
theorem goodR_mB (ℓ : LossSeq 2) (rc : Fin 2 → RC mB.P) (arr : Pool.P0116.Arr (pp mB) 2 → Bool) :
    GoodR mB.P (Pool.P0206.sh ℓ) 2 3 rc (Pool.P0082.ωsC mB.P.E 2 mB.P.D mB.Lf mB.P.K arr)
      (Pool.P0082.φC 2 mB.P.D mB.Lf mB.P.K arr) :=
  goodAD_mB ℓ rc arr

/-- **`fits_forced` instantiated**: on `mB`, every unsampled copy's forced copy-last run fits before `2`. -/
theorem fits_forced_mB (ℓ : LossSeq 2) (rc₀ : RC mB.P) (rc : Fin 2 → RC mB.P) (arr : Pool.P0116.Arr (pp mB) 2 → Bool) (c : Fin 2)
    (hc : Pool.P0082.ωsC mB.P.E 2 mB.P.D mB.Lf mB.P.K arr c = false) :
    ∀ u < 2, Pool.P0176.Fits (Pool.P0218.PL mB.P c).Lv (Pool.P0218.PL mB.P c).sl
      (sp (Pool.P0218.PL mB.P c) (Pool.P0206.sh ℓ) (Pool.P0207.extω (Pool.P0218.PL mB.P c) rc₀ rc)
        (Pool.P0065.forceS (Pool.P0082.ωsC mB.P.E 2 mB.P.D mB.Lf mB.P.K arr) c)
        (Pool.P0065.forceF (Pool.P0218.PL mB.P c).K (Pool.P0082.φC 2 mB.P.D mB.Lf mB.P.K arr) c) u) :=
  fits_forced mB.P (Pool.P0206.sh ℓ) rc₀ rc _ _ (goodR_mB ℓ rc arr) c hc

/-- **`fits_actual` instantiated** (`mB`'s layout is `sortLay`). -/
theorem fits_actual_mB (ℓ : LossSeq 2) (rc₀ : RC mB.P) (rc : Fin 2 → RC mB.P) (arr : Pool.P0116.Arr (pp mB) 2 → Bool) :
    ∀ u < 2, Pool.P0176.Fits mB.P.Lv mB.P.sl (sp mB.P (Pool.P0206.sh ℓ) (Pool.P0207.extω mB.P rc₀ rc)
      (Pool.P0082.ωsC mB.P.E 2 mB.P.D mB.Lf mB.P.K arr) (Pool.P0082.φC 2 mB.P.D mB.Lf mB.P.K arr) u) :=
  fits_actual mB.P rfl (Pool.P0206.sh ℓ) rc₀ rc _ _ (goodR_mB ℓ rc arr)

open Classical in
/-- **`prob_not_fitsAll` instantiated** on `mB` at horizon `2` with P0221's choices: every hypothesis discharged.
Satisfiability only (the bound is not informative at this size). -/
theorem prob_not_fitsAll_mB (ℓ : LossSeq 2) (rc₀ : RC mB.P) (rc : Fin 2 → RC mB.P) :
    ∑ arr, Pool.P0048.wtv (Pool.P0091.pC mB.ps mB.q) arr *
        (if FitsAll mB 2 (Pool.P0206.sh ℓ) rc₀ rc arr then 0 else 1) ≤
      (2 : ℕ) * mB.P.D * 0 + (2 : ℕ) * mB.P.D * (mB.Lf + 1) * mB.P.K *
        Pool.P0042.delta (Fintype.card (Fin 2)) mB.q mB.P.R 0 16 :=
  prob_not_fitsAll (m := mB) rfl (Pool.P0206.sh ℓ) rc₀ (fun a b h => by simpa using h)
    parBig_bt (by norm_num) (fun r a => by
      show Pool.P0085.levTh 0 (fun _ => 1) r a + 1 < 2; rw [levB]; norm_num)
    (xmin := 1 / 106) (by norm_num) (fun _ => le_rfl) (by norm_num) le_rfl (by norm_num) 16 0 (by norm_num)
    (by norm_num) (by norm_num)
    (fun a _ r _ => by show Pool.P0085.levTh 0 (fun _ => 1) r a ≤ 0; rw [levB])
    2 0
    (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F _ => ?_)
      have hF : F.card ≤ 2 := by
        have := Finset.card_le_univ F; simpa using this
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero])
    16 (by norm_num) (by norm_num) (fun _ => by norm_num) rc

/-- **Negative control**: with sub-pool bound `S = 0`, `GoodR` is false (its second clause needs `card + 1 ≤ 0`). -/
theorem not_goodR_zero (ℓ : LossSeq 2) (rc : Fin 2 → RC mB.P) (arr : Pool.P0116.Arr (pp mB) 2 → Bool) :
    ¬ GoodR mB.P (Pool.P0206.sh ℓ) 2 0 rc (Pool.P0082.ωsC mB.P.E 2 mB.P.D mB.Lf mB.P.K arr)
      (Pool.P0082.φC 2 mB.P.D mB.Lf mB.P.K arr) := by
  intro h
  have := h.2 0 (by norm_num) 0 (by norm_num)
  omega

/-! ### The `+1` of the forced copy is attained, so `GoodAD`'s free slot is needed

`fits_forced` rests on `blockMem_subset_insert`: if the forced pools minus `c` are the actual pools, the forced block
has at most one more member. Here the actual block `{1}` fits one slot EXACTLY, and the forced block `{0, 1}`
(the actual block plus the forced copy `c = 0`) has one more member and does NOT fit. So without a free slot in the
actual run (GoodAD's `card + 1 ≤ sl j`), the forced run can overflow. -/

/-- Actual pools: copy `1` at thread `0`, level `0`. -/
def Bact : ℕ → ℕ → Finset (Fin 3) := fun r l => if r = 0 ∧ l = 0 then {1} else ∅

/-- Forced pools: the actual pools plus the forced copy `0`. -/
def Afor : ℕ → ℕ → Finset (Fin 3) := fun r l => if r = 0 ∧ l = 0 then {0, 1} else ∅

theorem Afor_erase : ∀ r l, (Afor r l).erase 0 = Bact r l := by
  intro r l; unfold Afor Bact; split_ifs <;> decide

/-- The inclusion of `blockMem_subset_insert` on this instance. -/
theorem tight_subset : Pool.P0176.blockMem 1 Afor 0 ⊆ insert 0 (Pool.P0176.blockMem 1 Bact 0) :=
  Pool.P0252.blockMem_subset_insert 0 Afor Bact Afor_erase 0

/-- The bound is attained: the forced block has exactly one more member. -/
theorem tight_card : (Pool.P0176.blockMem 1 Afor 0).card = (Pool.P0176.blockMem 1 Bact 0).card + 1 := by
  decide

/-- **Positive control**: the actual pools fit one slot per thread (exactly full, no free slot). -/
theorem actual_fits_one : Pool.P0176.Fits 1 (fun _ : Fin 1 => 1) Bact := by
  intro j; fin_cases j; decide

/-- **Negative control**: the forced pools do NOT fit, because the actual run had no free slot. -/
theorem forced_not_fits_one : ¬ Pool.P0176.Fits 1 (fun _ : Fin 1 => 1) Afor := by
  intro h; have := h 0; revert this; decide

/-- With one free slot (`sl = 2`, GoodAD's `card + 1 ≤ sl`), the forced pools fit. -/
theorem forced_fits_two : Pool.P0176.Fits 1 (fun _ : Fin 1 => 2) Afor := by
  intro j; fin_cases j; decide

end Pool.P0252.Tests
