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
example (ℓ : LossSeq 2) (rc₀ : RC mB.P) (rc : Fin 2 → RC mB.P) (arr : Pool.P0116.Arr (pp mB) 2 → Bool) (c : Fin 2)
    (hc : Pool.P0082.ωsC mB.P.E 2 mB.P.D mB.Lf mB.P.K arr c = false) :=
  fits_forced mB.P (Pool.P0206.sh ℓ) rc₀ rc _ _ (goodR_mB ℓ rc arr) c hc

/-- **`fits_actual` instantiated** (`mB`'s layout is `sortLay`). -/
example (ℓ : LossSeq 2) (rc₀ : RC mB.P) (rc : Fin 2 → RC mB.P) (arr : Pool.P0116.Arr (pp mB) 2 → Bool) :=
  fits_actual mB.P rfl (Pool.P0206.sh ℓ) rc₀ rc _ _ (goodR_mB ℓ rc arr)

/-- **`prob_not_fitsAll` instantiated** on `mB` at horizon `2` with P0221's choices: every hypothesis discharged.
Satisfiability only (the bound is not informative at this size). -/
example (ℓ : LossSeq 2) (rc₀ : RC mB.P) (rc : Fin 2 → RC mB.P) :=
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

end Pool.P0252.Tests
