import Pool.P0221.Overflow
import Pool.P0207.Tests

/-! # Tests: `sum_ovf_le` instantiated on P0207's entry-order instance `parBig` (horizon `2`). -/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0201 Pool.P0207.Tests2

namespace Pool.P0221.Tests

theorem wKB_nonneg (κ : Kd parBig) : 0 ≤ wK parBig κ := by
  rcases κ with _ | _ | s <;> simp [wK] <;> norm_num

theorem sum_wKB : ∑ κ : Kd parBig, wK parBig κ = 1 := by
  have h := parBig_isLaw.2.2.2
  rw [Pool.P0194.sum_wK]; exact h

theorem sum_wKEB : ∑ κ, ENNReal.ofReal (wK parBig κ) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun κ _ => wKB_nonneg κ), sum_wKB]; simp

/-- `parBig` wrapped as a machine parameter: kind law `wK`, `kx = 106`, capacity `Ns = 53`, `ps = 1`, `q = 0`. -/
noncomputable abbrev mB : MPar 2 (Fin 2) :=
  { P := parBig, kx := fun _ => 106,
    κl := PMF.ofFintype (fun κ => ENNReal.ofReal (wK parBig κ)) sum_wKEB,
    Lf := 0, Ns := 53, TT := 1000, TB := 10, Tc := 10, ps := 1, q := 0,
    hps := by norm_num, hq := by norm_num, fA := inferInstance, nN := ⟨by norm_num⟩ }

attribute [local instance] Pool.P0082.coinFintype

/-- **`sum_ovf_le` instantiated** on `mB` at horizon `2`: every hypothesis is discharged (P0207's choices).
Satisfiability only: with `q = 0`, `kk = 0` the right-hand side is about `304`, above the trivial bound `1`. -/
theorem ovf_instance (ℓ : LossSeq 2) (rc₀ : RC mB.P) :
    ∑ arr, Pool.P0048.wtv (Pool.P0091.pC mB.ps mB.q) arr * Pool.P0217.ovf mB 2 ℓ rc₀ arr ≤
      (2 : ℕ) * mB.P.D * 0 + (2 : ℕ) * mB.P.D * (mB.Lf + 1) * mB.P.K *
        Pool.P0042.delta (Fintype.card (Fin 2)) mB.q mB.P.R 0 16 :=
  Pool.P0221.sum_ovf_le rfl (by simp) ℓ rc₀ parBig_isLaw (by norm_num) (fun a b h => by simpa using h)
    parBig_bt (by norm_num) (fun r a => by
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

theorem levB (r a : ℕ) : Pool.P0085.levTh 0 (fun _ => 1) r a = 0 := by
  have := Pool.P0062.levPR_le 0 ((a + 1) / 1 - 1)
  unfold Pool.P0085.levTh; simp only at this ⊢; omega

/-- `mB` is in P0201's intended regime at horizon `2` (joint satisfiability with `sortLay` and P0185's conditions). -/
theorem intended_mB : mB.Intended 2 where
  kx_pos _ := by norm_num
  kx_xr _ := by simp
  κl_eq κ := by
    simp only [PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (wKB_nonneg κ)
  hD := by norm_num
  hLv := by norm_num
  hlev r a := by show Pool.P0085.levTh 0 (fun _ => 1) r a + 1 < 2; rw [levB]; norm_num
  hLf r a := by show Pool.P0085.levTh 0 (fun _ => 1) r a ≤ 0; rw [levB]
  hTc := by norm_num
  hTB := by norm_num
  hTT _ := by norm_num

/-- **`regret_le_ovf` instantiated** on `mB` at horizon `2`: all hypotheses are discharged jointly. -/
example (ℓ : LossSeq 2) (ω₀ : Yc mB × Zc mB) (rc₀ : RC mB.P) :=
  Pool.P0221.regret_le_ovf (m := mB) rfl (by simp) intended_mB parBig_isLaw (by norm_num) ℓ ω₀ rc₀
    (fun a b h => by simpa using h) parBig_bt
    (xmin := 1 / 106) (by norm_num) (fun _ => le_rfl) (by norm_num) le_rfl (by norm_num) 16 0 (by norm_num)
    (by norm_num) (by norm_num) 2 0
    (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F _ => ?_)
      have hF : F.card ≤ 2 := by
        have := Finset.card_le_univ F; simpa using this
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero])
    16 (by norm_num) (by norm_num) (fun _ => by norm_num)

/-- A `GoodAD` witness on `mB` (horizon `2`, size bound `3`): with only two copies, every thread block has at most
`2 < 53` members and every sub-pool at most `2 < 3`, on every run. -/
theorem goodAD_mB (ℓ : LossSeq 2) (rc : Fin 2 → RC mB.P) (arr : Pool.P0116.Arr (pp mB) 2 → Bool) :
    Pool.P0185.GoodAD mB.P.E mB.P.thr0 mB.P.θ mB.P.R mB.P.K mB.P.D mB.P.Lv mB.P.Bt mB.P.lev mB.P.sl 1 1 mB.P.xr
      (ℓr mB.P (Pool.P0206.sh ℓ)) (Pool.P0207.rhXR mB.P (Pool.P0206.sh ℓ) (Pool.P0200.extE (Pool.P0207.extR mB.P) none rc))
      2 3 (Pool.P0082.ωsC mB.P.E 2 mB.P.D mB.Lf mB.P.K arr) (Pool.P0082.φC 2 mB.P.D mB.Lf mB.P.K arr)
      (Pool.P0200.zE mB.P.sl 1 (Pool.P0207.zOfR mB.P) rc) := by
  refine ⟨fun u _ j => ?_, fun r _ l _ => ?_⟩
  · exact le_trans (Nat.succ_le_succ ((Finset.card_le_univ _).trans (by simp : Fintype.card (Fin 2) ≤ 2)))
      (by show 2 + 1 ≤ 53; norm_num)
  · exact le_trans (Nat.succ_le_succ ((Finset.card_le_univ _).trans (by simp : Fintype.card (Fin 2) ≤ 2))) le_rfl

/-- **`fitP_of_goodAD` with a `GoodAD` witness**: on `mB` every start pool before `2` fits, on every run. -/
theorem fitP_mB (ℓ : LossSeq 2) (rc₀ : RC mB.P) (rc : Fin 2 → RC mB.P) (arr : Pool.P0116.Arr (pp mB) 2 → Bool) :
    Pool.P0214.FitP mB 2 ℓ rc₀ rc arr :=
  Pool.P0221.fitP_of_goodAD rfl (by simp) ℓ rc₀ rc arr 3 (goodAD_mB ℓ rc arr)

end Pool.P0221.Tests
