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

end Pool.P0257.Tests
