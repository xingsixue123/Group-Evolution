-- evidence: other Ev.leak_pool
import Pool.P0181.Proc
import Pool.P0181.Tests

open Pool.P0001 Pool.P0050 Pool.P0181

namespace Ev

/-- Like P0181's test instance, but `occ` puts copy 0 on the single position, which is an EXPLOITATION position
(`isSlot = isBase = false`), with weight `Lw = 1`. ALG always chooses the BASE meta-arm (arm 1). -/
noncomputable abbrev parX (sl bs : Bool) : Par 2 (Fin 1) where
  E _ := 0
  thr0 _ := 0
  θ := 0
  R := 1
  K := 1
  D := 1
  Lv := 1
  Bt _ := 1
  lev _ _ := 0
  S := 1
  N := 1
  occ _ _ := some 0
  arm _ := 0
  Lw _ _ := 1
  isSlot _ := sl
  isBase _ := bs
  cB := 1
  Bmin := 1
  Λ _ _ := 1000
  AB := Pool.P0181.Tests.cst
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()

/-- Loss sequence: arm 0 always has loss 1, arm 1 loss 0. -/
def ℓ0 : LossSeq 2 := fun _ i => decide (i = 0)

/-- **Information leak through the pool.** At round 0 the position is an exploitation position and the play is
BASE's arm 1, yet copy 0's data after round 0 equal arm 0's loss (1), which was never played. -/
theorem leak_pool (ω : ℕ → RC (parX false false)) :
    play (parX false false) ℓ0 ω (fun _ => true) (fun _ _ _ _ _ => false) 0 = 1 ∧
      (pool (parX false false) ℓ0 ω (fun _ => true) (fun _ _ _ _ _ => false) 1).est 0 1 = 1 := by
  refine ⟨by simp [play, armOf, algCh, bAct, Pool.P0181.Tests.cst], ?_⟩
  simp [pool, Pool.P0156.gRun, Pool.P0156.zUpd, Pool.P0156.zIncr, Pool.P0156.gStep, Lz, ℓ0,
    Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0095.members]

/-- **Information leak through BASE.** With a position that is both a slot and a BASE position, copy 0 occupies
it and is played (arm 0), but BASE's estimate records the loss of BASE's own action, arm 1 (loss 0 here; with
`ℓ1` below it records 1), which was not played. -/
def ℓ1 : LossSeq 2 := fun _ i => decide (i = 1)

theorem leak_base (ω : ℕ → RC (parX true true)) :
    play (parX true true) ℓ1 ω (fun _ => true) (fun _ _ _ _ _ => false) 0 = 0 ∧
      Bh (parX true true) ℓ1 ω 1 = 1 := by
  refine ⟨?_, by simp [Bh, bAct, ℓ1, Pool.P0181.Tests.cst]⟩
  simp [play, slotOcc, armOf, sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample,
    Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0095.members]

end Ev
