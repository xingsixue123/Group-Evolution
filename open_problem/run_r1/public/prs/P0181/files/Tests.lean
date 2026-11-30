import Pool.P0181.Proc

/-!
# Tests for the round-level process

A one-copy instance (`ι = Fin 1`, `n = 2`, one position, one draw coin, a constant BASE pulling arm 1, ALG always
choosing the BASE meta-arm).
* `base_all` (positive control): when the only position is a BASE position, every play is BASE's arm 1, and the
  per-round identity reads `condLoss = bPol = ℓ_u(1)`.
* `exploit_meta` (positive control): when the only position is an exploitation position and ALG chooses the meta-arm,
  the play is BASE's arm too.
* `slot_empty` (unit test of the empty-slot case): with a slot position but no occupant (`occ = none`), the play is
  BASE's action, NOT the copy's arm 0.

An instance with an OCCUPIED slot (`parO`: copy 0 sampled at unit 0, the only position is a slot holding it,
`Lw = 1`, retirement margin `Λ = -1`):
* `slot_member` (positive control): at round 0 the member's arm 0 is played (not BASE's arm 1), and the copy's data
  after round 0 equal `S·Lw·ℓ_0(arm 0) = ℓ_0(0)`, the loss of the PLAYED arm;
* `retire_fires` (positive control): rule (b″) fires at the end of round 0, so the copy is retired at round 1;
* `retired_not_played` (negative control): at round 1 the slot no longer plays the copy's arm: it plays BASE's arm 1.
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

/-- The test instance; `sl`, `bs` decide the kind of the single position (not both). -/
noncomputable abbrev par (sl bs : Bool) (h : sl = true → bs = false) : Par 2 (Fin 1) where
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
  occ_slot _ _ _ h := by simp at h
  occ_mem _ _ _ h := by simp at h
  slot_base _ := h
  draw_mem _ _ _ _ h := by simp at h

theorem base_all (ℓ : LossSeq 2) (ω : ℕ → RC (par false true (by simp))) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (par false true (by simp)).K → Fin 1 → Bool) (u : ℕ) :
    play (par false true (by simp)) ℓ ω ωs φ u = 1 ∧
      condLoss (par false true (by simp)) ℓ ωs φ ω u = ((ℓ u 1).toNat : ℝ) := by
  refine ⟨by simp [play, par, bAct, cst], ?_⟩
  rw [condLoss_eq _ _ _ _ (by show 0 < 1; norm_num)]
  simp [posVal, bPol]

theorem exploit_meta (ℓ : LossSeq 2) (ω : ℕ → RC (par false false (by simp))) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (par false false (by simp)).K → Fin 1 → Bool) (u : ℕ) :
    play (par false false (by simp)) ℓ ω ωs φ u = 1 := by
  simp [play, par, armOf, algCh, bAct, cst]

theorem slot_empty (ℓ : LossSeq 2) (ω : ℕ → RC (par true false (by simp))) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (par true false (by simp)).K → Fin 1 → Bool) (u : ℕ) :
    play (par true false (by simp)) ℓ ω ωs φ u = 1 ∧
      play (par true false (by simp)) ℓ ω ωs φ u ≠ (par true false (by simp)).arm 0 := by
  have h : play (par true false (by simp)) ℓ ω ωs φ u = 1 := by
    simp [play, par, armOf, slotOcc, bAct, cst]
  refine ⟨h, ?_⟩
  rw [h]; simp [par]

/-! ### An occupied slot -/

/-- One slot position holding copy 0 whenever it is a member; data weight `1`; retirement margin `-1`. -/
noncomputable abbrev parO : Par 2 (Fin 1) where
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
  occ V _ := if (0 : Fin 1) ∈ V then some 0 else none
  arm _ := 0
  Lw _ _ := 1
  isSlot _ := true
  isBase _ := false
  cB := 1
  Bmin := 1
  Λ _ _ := -1
  AB := cst
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()
  occ_slot _ _ _ _ := rfl
  occ_mem V _ x h := by
    by_cases h0 : (0 : Fin 1) ∈ V
    · simp only [h0, if_true, Option.some.injEq] at h; rw [← h]; exact h0
    · simp [h0] at h
  slot_base _ _ := rfl
  draw_mem _ _ _ _ h := by simp at h

/-- Copy 0 is a member of the start pools of round 0 (sampled at unit 0). -/
theorem mem0 (ℓ : LossSeq 2) (ω : ℕ → RC parO) (φ : ℕ → ℕ → ℕ → Fin parO.K → Fin 1 → Bool) :
    (0 : Fin 1) ∈ Pool.P0095.members 1 1 (sp parO ℓ ω (fun _ => true) φ 0) := by
  simp [sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit,
    Pool.P0065.newAtT, Pool.P0095.members]

/-- **Positive control (occupied slot).** Round 0 plays the member's arm 0, and its data after round 0 are the
loss of that played arm. -/
theorem slot_member (ℓ : LossSeq 2) (ω : ℕ → RC parO) (φ : ℕ → ℕ → ℕ → Fin parO.K → Fin 1 → Bool) :
    play parO ℓ ω (fun _ => true) φ 0 = 0 ∧
      (pool parO ℓ ω (fun _ => true) φ 1).est 0 1 = ((ℓ 0 (play parO ℓ ω (fun _ => true) φ 0)).toNat : ℝ) := by
  have hm := mem0 ℓ ω φ
  have hp : play parO ℓ ω (fun _ => true) φ 0 = 0 := by
    have haux : (pool parO ℓ ω (fun _ => true) φ 0).aux = ∅ := rfl
    simp only [play, slotOcc, armOf]
    simp only [parO] at hm ⊢
    rw [if_pos hm, haux]
    simp
  refine ⟨hp, ?_⟩
  rw [hp]
  simp [pool, Pool.P0156.gRun, Pool.P0156.zUpd, Pool.P0156.zIncr, Pool.P0156.gStep, Lz,
    Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0095.members]

/-- **Positive control (retirement).** Rule (b″) fires at the end of round 0 (margin `-1`, data `≥ 0`, no BASE
round), so copy 0 is retired at round 1. -/
theorem retire_fires (ℓ : LossSeq 2) (ω : ℕ → RC parO) (φ : ℕ → ℕ → ℕ → Fin parO.K → Fin 1 → Bool) :
    (0 : Fin 1) ∈ (pool parO ℓ ω (fun _ => true) φ 1).aux := by
  unfold pool
  rw [Pool.P0156.mem_aux_succ]
  right
  refine ⟨mem0 ℓ ω φ, ?_⟩
  have hB : Bh parO ℓ ω 1 = Bh parO ℓ ω 0 := by simp [Bh]
  simp only [rhZ, hB, sub_self, sub_zero]
  simp [Pool.P0156.zRun, Pool.P0156.gRun, Pool.P0156.zUpd, Pool.P0156.zIncr, Pool.P0156.gStep, Lz,
    Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0095.members]
  have : (0 : ℝ) ≤ ((ℓ 0 0).toNat : ℝ) := Nat.cast_nonneg _
  linarith

/-- **Negative control.** At round 1 the slot does not play the (retired) copy's arm 0: it plays BASE's arm 1. -/
theorem retired_not_played (ℓ : LossSeq 2) (ω : ℕ → RC parO) (φ : ℕ → ℕ → ℕ → Fin parO.K → Fin 1 → Bool) :
    play parO ℓ ω (fun _ => true) φ 1 = 1 := by
  have hr := retire_fires ℓ ω φ
  simp only [play, slotOcc, armOf]
  simp only [parO] at hr ⊢
  split_ifs <;> simp [hr, bAct, cst]

end Pool.P0181.Tests
