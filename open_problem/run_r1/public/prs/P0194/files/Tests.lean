import Pool.P0194.Proc

/-!
# Tests for the round-level `dzRun` process

One copy (arm `0`, entry round `0`), one thread with one slot holding it whenever it is a member, slot weight `1/2`,
constant BASE pulling arm `1`, `cB = 1/wB = 4`, ALG always choosing the BASE meta-arm, retirement margin `-1`.
-/

open Pool.P0001 Pool.P0050

namespace Pool.P0194.Tests

open Pool.P0194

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

noncomputable abbrev par : ParD 2 (Fin 1) where
  E _ := 0
  thr0 _ := 0
  θ := 0
  R := 1
  K := 1
  D := 1
  Lv := 1
  Bt _ := 1
  lev _ _ := 0
  sl _ := 1
  xr _ := 1 / 2
  lay _ V _ := if (0 : Fin 1) ∈ V then some 0 else none
  arm _ := 0
  wB := 1 / 4
  wE := 1 / 4
  cB := 4
  Bmin := 1
  Λ _ _ := -1
  AB := cst
  N := 1
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()
  lay_mem _ V _ x h := by
    by_cases h0 : (0 : Fin 1) ∈ V
    · simp only [h0, if_true, Option.some.injEq] at h; rw [← h]; exact h0
    · simp [h0] at h
  draw_mem _ _ _ _ h := by simp at h

variable (ℓ : LossSeq 2) (ω : ℕ → RC par) (φ : ℕ → ℕ → ℕ → Fin par.K → Fin 1 → Bool)

/-- Positive control (BASE round): BASE's arm `1` is played. -/
theorem base_round (u : ℕ) (h : (ω u).1 = none) : play par ℓ ω (fun _ => true) φ u = 1 := by
  simp [play, h, bAct, cst]

/-- Positive control (exploitation round, meta-arm): BASE's arm `1` is played. -/
theorem exploit_meta (u : ℕ) (h : (ω u).1 = some none) : play par ℓ ω (fun _ => true) φ u = 1 := by
  simp [play, h, armOf, algCh, bAct, cst]

/-- Copy 0 is a member of the start pools of round 0. -/
theorem mem0 : (0 : Fin 1) ∈ Pool.P0095.members 1 1 (sp par ℓ ω (fun _ => true) φ 0) := by
  simp [sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit,
    Pool.P0065.newAtT, Pool.P0095.members]

/-- **Positive control (slot round).** On a slot round at round 0 the member's arm 0 is played, and its data after
round 0 are the played arm's loss divided by the slot weight `1/2`. -/
theorem slot_member (h : (ω 0).1 = some (some ⟨0, 0⟩)) :
    play par ℓ ω (fun _ => true) φ 0 = 0 ∧
      (pool par ℓ ω (fun _ => true) φ 1).est 0 1 = ((ℓ 0 (play par ℓ ω (fun _ => true) φ 0)).toNat : ℝ) / (1 / 2) := by
  have hm := mem0 ℓ ω φ
  have hp : play par ℓ ω (fun _ => true) φ 0 = 0 := by
    have haux : (pool par ℓ ω (fun _ => true) φ 0).aux = ∅ := rfl
    simp only [play, h, occAtS, armOf]
    have hb : (0 : Fin 1) ∈ Pool.P0176.blockMem 1 (sp par ℓ ω (fun _ => true) φ 0) 0 := by
      simp only [Pool.P0095.members] at hm
      simpa [Pool.P0176.blockMem] using hm
    simp only [par] at hb ⊢
    simp [hb, haux]
  refine ⟨hp, ?_⟩
  rw [hp]
  simp [pool, Pool.P0156.gRun, Pool.P0176.dzUpd, Pool.P0176.dzUpdO, Pool.P0176.dzIncO, Pool.P0176.dzC,
    Pool.P0176.obsR, Pool.P0176.blockMem, Pool.P0156.gStep, zc, h, ℓr,
    Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0095.members]

/-- **Positive control (retirement).** After a slot round 0 (no BASE round, margin `-1`, data `≥ 0`), rule (b″)
fires and copy 0 is retired at round 1. -/
theorem retire_fires (h : (ω 0).1 = some (some ⟨0, 0⟩)) : (0 : Fin 1) ∈ (pool par ℓ ω (fun _ => true) φ 1).aux := by
  have hB1 : Bh par ℓ ω 1 = 0 := by simp [Bh, isB, h]
  simp [pool, Pool.P0156.gRun, Pool.P0176.dzUpd, Pool.P0176.dzUpdO, Pool.P0176.dzIncO, Pool.P0176.dzC,
    Pool.P0176.obsR, Pool.P0176.blockMem, Pool.P0156.gStep, zc, h, ℓr, rhD, Bh, isB,
    Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0095.members]
  have : (0 : ℝ) ≤ ((ℓ 0 0).toNat : ℝ) := Nat.cast_nonneg _
  linarith

/-- **Negative control (retired copy).** At a slot round 1 the retired copy's arm 0 is NOT played: BASE's arm 1 is. -/
theorem retired_not_played (h0 : (ω 0).1 = some (some ⟨0, 0⟩)) (h1 : (ω 1).1 = some (some ⟨0, 0⟩)) :
    play par ℓ ω (fun _ => true) φ 1 = 1 := by
  have hr := retire_fires ℓ ω φ h0
  simp only [play, h1, occAtS, armOf]
  by_cases hb : (0 : Fin 1) ∈ Pool.P0176.blockMem 1 (sp par ℓ ω (fun _ => true) φ 1) ((⟨0, by norm_num⟩ : Fin 1) : ℕ)
  · simp [hb, hr, bAct]
  · simp [hb, bAct]

/-- **Negative control (unsampled copy).** If copy 0 is not sampled, a slot round 0 plays BASE's arm 1, not arm 0. -/
theorem slot_unsampled (h : (ω 0).1 = some (some ⟨0, 0⟩)) : play par ℓ ω (fun _ => false) φ 0 = 1 := by
  simp [play, h, occAtS, sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample,
    Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0176.blockMem, armOf, bAct]
  split_ifs <;> first | rfl | (rename_i hh; simp at hh)

/-- **Positive control (well-formedness).** The test instance has the intended parameters: the round weights
`1/4 + 1/4 + 1·(1/2)` form a law, `cB·wB = 1`, one slot per member, a homogeneous BASE. -/
theorem par_intended : par.Intended := by
  refine ⟨⟨by norm_num, by norm_num, fun _ => by norm_num, ?_⟩, by norm_num, ?_, ?_⟩
  · simp; norm_num
  · intro j V k k' x _ _; exact Subsingleton.elim k k'
  · exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- So `condLoss` of the test instance is an expected loss (in `[0, 1]`). -/
theorem condLoss_test (ω : ℕ → RC par) (u : ℕ) :
    0 ≤ condLoss par ℓ (fun _ => true) φ ω u ∧ condLoss par ℓ (fun _ => true) φ ω u ≤ 1 :=
  condLoss_mem_Icc par ℓ (fun _ => true) φ par_intended.1 (by decide) ω u

/-- **Negative control (well-formedness).** With `wB = 2` the weights are not a law. -/
theorem not_law : ¬ ({ par with wB := 2 } : ParD 2 (Fin 1)).IsLaw := by
  rintro ⟨_, _, _, h⟩
  simp at h; norm_num at h

/-- The test instance with the (b″) period `Bmin = 2`. -/
noncomputable abbrev par2 : ParD 2 (Fin 1) := { par with Bmin := 2 }

/-- **Negative control (the `Bmin` gate of rule (b″)).** With `Bmin = 2`, after the same slot round 0 as in
`retire_fires` the copy is NOT retired at round 1: the end of round 0 is off the grid (`¬ 2 ∣ 1`). -/
theorem no_retire_offgrid (ω : ℕ → RC par2) (φ : ℕ → ℕ → ℕ → Fin par2.K → Fin 1 → Bool)
    (h : (ω 0).1 = some (some ⟨0, 0⟩)) : (0 : Fin 1) ∉ (pool par2 ℓ ω (fun _ => true) φ 1).aux := by
  simp [pool, Pool.P0156.gRun, Pool.P0176.dzUpd, Pool.P0176.dzUpdO, Pool.P0176.dzIncO, Pool.P0176.dzC,
    Pool.P0176.obsR, Pool.P0176.blockMem, Pool.P0156.gStep, zc, h, ℓr, rhD, Bh, isB,
    Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0095.members]

end Pool.P0194.Tests
