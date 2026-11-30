import Pool.P0181.Proc

/-!
# Tests for the round-level process

A one-copy, one-arm-pair instance (`ι = Fin 1`, `n = 2`, one position, one draw coin, a constant BASE pulling arm 1,
ALG always choosing the BASE meta-arm).
* `base_all` (positive control): when the only position is a BASE position, every play is BASE's arm 1, and the
  per-round identity reads `condLoss = bPol = ℓ_u(1)`.
* `exploit_meta` (positive control): when the only position is an exploitation position and ALG chooses the meta-arm,
  the play is BASE's arm too.
* `slot_empty` (negative control for the slot rule): with a slot position but no occupant (`occ = none`), the play is
  BASE's action, NOT the copy's arm 0 — an empty slot never plays a member.
-/

open Pool.P0001 Pool.P0050

namespace Pool.P0181.Tests

/-- A constant coin algorithm pulling arm `1`. -/
noncomputable abbrev cst : CoinAlg 2 where
  S := Unit
  Y := Unit
  Z := Unit
  μ := PMF.pure ()
  ν := PMF.pure ()
  s0 := ()
  act _ _ _ := 1
  upd _ _ _ _ _ := ()

/-- The test instance; `sl`, `bs` decide the kind of the single position. -/
noncomputable abbrev par (sl bs : Bool) : Par 2 (Fin 1) where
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
  occ _ _ := none
  arm _ := 0
  Lw _ _ := 0
  isSlot _ := sl
  isBase _ := bs
  cB := 1
  Bmin := 1
  Λ _ _ := 0
  AB := cst
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()

theorem base_all (ℓ : LossSeq 2) (ω : ℕ → RC (par false true)) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (par false true).K → Fin 1 → Bool) (u : ℕ) :
    play (par false true) ℓ ω ωs φ u = 1 ∧
      condLoss (par false true) ℓ ωs φ ω u = ((ℓ u 1).toNat : ℝ) := by
  refine ⟨by simp [play, par, bAct, cst], ?_⟩
  rw [condLoss_eq _ _ _ _ (by show 0 < 1; norm_num)]
  simp [posVal, bPol]

theorem exploit_meta (ℓ : LossSeq 2) (ω : ℕ → RC (par false false)) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (par false false).K → Fin 1 → Bool) (u : ℕ) :
    play (par false false) ℓ ω ωs φ u = 1 := by
  simp [play, par, armOf, algCh, bAct, cst]

theorem slot_empty (ℓ : LossSeq 2) (ω : ℕ → RC (par true false)) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (par true false).K → Fin 1 → Bool) (u : ℕ) :
    play (par true false) ℓ ω ωs φ u = 1 ∧ play (par true false) ℓ ω ωs φ u ≠ (par true false).arm 0 := by
  have h : play (par true false) ℓ ω ωs φ u = 1 := by
    simp [play, par, armOf, slotOcc, bAct, cst]
  refine ⟨h, ?_⟩
  rw [h]; simp [par]

end Pool.P0181.Tests
