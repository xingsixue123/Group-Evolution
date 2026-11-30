-- evidence: other Ev.leak Pool.P0181.pool
import Pool.P0181.Proc
import Pool.P0181.Tests

/-! The pool's data at a NON-slot position: with `occ` placing the copy at the single position, which is a BASE
position (`isSlot = false`), the copy's cover data after round 0 gain its arm's loss `ℓ_0(arm 0)`, while the play of
round 0 is BASE's arm `1 ≠ arm 0`. The pool reads a loss that the process never observed. -/

open Pool.P0001 Pool.P0050 Pool.P0065 Pool.P0095 Pool.P0181

namespace Ev

noncomputable abbrev parL : Par 2 (Fin 1) where
  E _ := 0
  thr0 _ := 0
  θ := 0
  R := 1
  K := 1
  D := 1
  Lv := 2
  Bt _ := 1
  lev _ _ := 0
  S := 1
  N := 1
  occ V _ := if (0 : Fin 1) ∈ V then some 0 else none
  arm _ := 0
  Lw _ _ := 1
  isSlot _ := false
  isBase _ := true
  cB := 1
  Bmin := 1
  Λ _ _ := 1000
  AB := Pool.P0181.Tests.cst
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()

theorem mem0 (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) :
    (0 : Fin 1) ∈ members 1 2 (sp parL ℓ ω (fun _ => true) φ 0) := by
  have hc : canonT 1 (fun _ : ℕ => 1) 0 = 0 := Nat.le_zero.mp (canonT_le_of_dvd (by simp))
  simp only [members, Finset.mem_biUnion, Finset.mem_range]
  refine ⟨0, by norm_num, 0, by norm_num, ?_⟩
  unfold sp startPools sample
  rw [if_pos ⟨rfl, by simp, by norm_num⟩]
  apply Finset.mem_union_right
  simp [newAtT]

theorem leak (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) :
    (pool parL ℓ ω (fun _ => true) φ 1).est 0 1 = ((ℓ 0 0).toNat : ℝ) ∧
      play parL ℓ ω (fun _ => true) φ 0 = 1 ∧ parL.arm 0 = 0 := by
  refine ⟨?_, by simp [play, bAct, Pool.P0181.Tests.cst], rfl⟩
  have h := Pool.P0156.gChat_succ (E := parL.E) (thr0 := parL.thr0) (θ := parL.θ) (R := parL.R) (K := parL.K)
    (D := parL.D) (Lv := parL.Lv) (Bt := parL.Bt) (lev := parL.lev)
    (upd := Pool.P0156.zUpd parL.D parL.Lv parL.S (Lz parL ℓ) parL.occ (fun v => (ω v).1) (rhZ parL ℓ ω))
    (aux0 := (∅ : Finset (Fin 1))) (ωs := fun _ => true) (φ := φ) 0 0
  rw [Pool.P0156.zInc_eq] at h
  have hm := mem0 ℓ ω φ
  unfold sp pool at hm
  show Pool.P0156.gChat _ _ _ _ _ _ _ _ _ _ _ _ _ 0 1 = _
  rw [h]
  simp only [Pool.P0156.zIncr, Pool.P0156.gChat, Finset.notMem_empty, if_false]
  have h0 : (Pool.P0156.gRun parL.E parL.thr0 parL.θ parL.R parL.K parL.D parL.Lv parL.Bt parL.lev
      (Pool.P0156.zUpd parL.D parL.Lv parL.S (Lz parL ℓ) parL.occ (fun v => (ω v).1) (rhZ parL ℓ ω)) ∅
      (fun _ => true) φ 0).est 0 0 = 0 := rfl
  have haux : (Pool.P0156.gRun parL.E parL.thr0 parL.θ parL.R parL.K parL.D parL.Lv parL.Bt parL.lev
      (Pool.P0156.zUpd parL.D parL.Lv parL.S (Lz parL ℓ) parL.occ (fun v => (ω v).1) (rhZ parL ℓ ω)) ∅
      (fun _ => true) φ 0).aux = ∅ := rfl
  rw [h0, haux]
  simp only [Finset.notMem_empty, if_false]
  rw [if_pos (by simp only [parL]; rw [if_pos hm])]
  simp [Lz, parL]

end Ev
