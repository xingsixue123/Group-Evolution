-- evidence: other Ev.unplayed_observation
import Pool.P0181.Proc
import Pool.P0181.Tests

open Pool.P0001 Pool.P0050 Pool.P0181

namespace Ev

/-- An exploitation-only instance (no slot position, no BASE position) whose layout `occ` nevertheless
assigns the single position to member `0`. -/
noncomputable abbrev parX : Par 2 (Fin 1) where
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
  isSlot _ := false
  isBase _ := false
  cB := 1
  Bmin := 1
  Λ _ _ := 0
  AB := Pool.P0181.Tests.cst
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()

/-- Arm `0` always loses. -/
def ℓ0 : LossSeq 2 := fun _ i => decide (i = 0)

/-- At round `0` the process plays arm `1` (BASE through the meta-arm), yet the pool's data for member `0`
grow by the loss of arm `0` (an unplayed arm): the pool observes a second arm in the same round. -/
theorem unplayed_observation (ω : ℕ → RC parX) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin parX.K → Fin 1 → Bool) :
    play parX ℓ0 ω ωs φ 0 = 1 ∧ play parX ℓ0 ω ωs φ 0 ≠ parX.arm 0 ∧
      (pool parX ℓ0 ω ωs φ 1).est 0 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [play, armOf, algCh, bAct, Pool.P0181.Tests.cst]
  · simp [play, armOf, algCh, bAct, Pool.P0181.Tests.cst]
  · simp [pool, Pool.P0156.zRun, Pool.P0156.gRun, Pool.P0156.gStep, Pool.P0156.zUpd, Pool.P0156.zIncr,
      Lz, ℓ0]

end Ev
