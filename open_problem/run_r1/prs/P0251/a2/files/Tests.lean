import Pool.P0251.Fits
import Pool.P0221.Tests

/-! Tests for the fit probability of P0234's `badTerm`. -/

open Finset Pool.P0001 Pool.P0194 Pool.P0201 Pool.P0207.Tests2 Pool.P0221.Tests

namespace Pool.P0251.Tests

attribute [local instance] Pool.P0082.coinFintype

/-- **`fits_of_goodAD` with P0221's `GoodAD` witness**: on `mB` every thread fits at every round before `2`, on every
run and array. -/
theorem fits_mB (ℓ : LossSeq 2) (rc₀ : RC mB.P) (rc : Fin 2 → RC mB.P) (arr : Pool.P0116.Arr (pp mB) 2 → Bool) :
    ∀ t < 2, Pool.P0176.Fits mB.P.Lv mB.P.sl (sp mB.P (Pool.P0206.sh ℓ) (Pool.P0210.extR mB.P rc₀ rc)
      (Pool.P0082.ωsC mB.P.E 2 mB.P.D mB.Lf mB.P.K arr) (Pool.P0082.φC 2 mB.P.D mB.Lf mB.P.K arr) t) := by
  have h := Pool.P0251.fits_of_goodAD (m := mB) rfl ℓ rc₀ rc arr 3 (goodAD_mB ℓ rc arr)
  exact h

/-- **`sum_notFits_le` instantiated** on `mB` at horizon `2` with P0221's choices: every hypothesis is discharged
(satisfiability only; the right-hand side is not small here). -/
example (ℓ : LossSeq 2) (rc₀ : RC mB.P) :=
  Pool.P0251.sum_notFits_le (m := mB) (T := 2) rfl ℓ rc₀ parBig_isLaw (by norm_num) (fun a b h => by simpa using h)
    parBig_bt (by norm_num) (fun r a => by
      show Pool.P0085.levTh 0 (fun _ => 1) r a + 1 < 2
      rw [levB]; norm_num)
    (xmin := 1 / 106) (by norm_num) (fun _ => le_rfl) (by norm_num) le_rfl (by norm_num) 16 0 (by norm_num)
    (by norm_num) (by norm_num)
    (fun a _ r _ => by
      show Pool.P0085.levTh 0 (fun _ => 1) r a ≤ 0
      rw [levB])
    2 0
    (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F _ => ?_)
      have hF : F.card ≤ 2 := by
        have := Finset.card_le_univ F; simpa using this
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero])
    16 (by norm_num) (by norm_num) (fun _ => by norm_num)

/-- **`Fits` is a nontrivial predicate.** With one thread of `0` slots and a hand-made start-pool family holding a
copy, P0176's `Fits` fails. (This family is not P0194's `sp` along a run.) -/
theorem not_fits_toy :
    ¬ Pool.P0176.Fits (D := 1) 1 (fun _ => 0) (fun _ _ => ({0} : Finset (Fin 2))) := by
  intro h
  have := h 0
  simp [Pool.P0176.blockMem] at this

end Pool.P0251.Tests
