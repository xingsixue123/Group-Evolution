import Pool.P0215.Interval
import Pool.P0194.Tests

/-! Positive controls for P0215 on P0194's test instance with two pool levels (`Lv = 2`, so that P0065's level
condition `lev + 1 < Lv` holds; P0194's own instance has `Lv = 1` and is outside the regime). -/

open Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0194.Tests

namespace Pool.P0215.Tests

/-- P0194's test instance with `Lv = 2`. -/
noncomputable abbrev parL : ParD 2 (Fin 1) := { par with Lv := 2 }

theorem hD_parL : 0 < parL.D := by decide
theorem hLv_parL : 0 < parL.Lv := by decide
theorem hlev_parL : ∀ r a, parL.lev r a + 1 < parL.Lv := fun _ _ => by norm_num

variable (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool)

/-- Copy 0 (sampled) is active at round 0. -/
theorem active0 : (0 : Fin 1) ∈ active parL ℓ ω (fun _ => true) φ 0 := by
  simp [active, sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit,
    Pool.P0065.newAtT, Pool.P0095.members, Pool.P0065.canonT]
  exact ⟨0, by norm_num, by simp⟩

/-- After a slot round 0, rule (b″) (margin `−1`) retires copy 0, so it is not active at round 1. -/
theorem not_active1 (h : (ω 0).1 = some (some ⟨0, 0⟩)) : (0 : Fin 1) ∉ active parL ℓ ω (fun _ => true) φ 1 := by
  have hr : (0 : Fin 1) ∈ (pool parL ℓ ω (fun _ => true) φ 1).aux := by
    simp [pool, Pool.P0156.gRun, Pool.P0176.dzUpd, Pool.P0176.dzUpdO, Pool.P0176.dzIncO, Pool.P0176.dzC,
      Pool.P0176.obsR, Pool.P0176.blockMem, Pool.P0156.gStep, zc, h, ℓr, rhD, Bh, isB,
      Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0095.members,
      Pool.P0065.canonT]
    refine ⟨⟨0, by norm_num, by simp⟩, ?_⟩
    have h0 : (0 : ℝ) ≤ ((ℓ 0 0).toNat : ℝ) := Nat.cast_nonneg _
    split_ifs <;> simp <;> linarith
  intro ha
  exact (Finset.mem_sdiff.mp ha).2 hr

/-- **`active_interval` on an actually active copy** (non-vacuity): with `T = 2` and a slot round 0, the window of
copy 0 is exactly `[0, 1)`. -/
theorem window_eq_one (h : (ω 0).1 = some (some ⟨0, 0⟩)) :
    ∃ b, b = 1 ∧ parL.E 0 ≤ b ∧ b ≤ 2 ∧
      ∀ t < 2, ((0 : Fin 1) ∈ active parL ℓ ω (fun _ => true) φ t ↔ parL.E 0 ≤ t ∧ t < b) := by
  obtain ⟨b, h1, h2, h3⟩ := active_interval parL ℓ ω (fun _ => true) φ hD_parL hLv_parL hlev_parL 2 0
    ⟨0, by norm_num, active0 ℓ ω φ⟩
  have hb0 : 0 < b := ((h3 0 (by norm_num)).1 (active0 ℓ ω φ)).2
  have hb1 : ¬ 1 < b := fun hlt => not_active1 ℓ ω φ h ((h3 1 (by norm_num)).2 ⟨by simp, hlt⟩)
  exact ⟨b, by omega, h1, h2, h3⟩

/-- **`presAct_iff` instantiated**: presence on `[0, 1)` in P0186's sense holds, since copy 0 is active at round 0. -/
theorem presAct0 : Pool.P0186.PresAct parL.E parL.thr0 parL.θ parL.R parL.K parL.D parL.Lv parL.Bt parL.lev
      (Pool.P0176.dzUpd parL.D parL.Lv parL.sl 1 1 parL.xr (ℓr parL ℓ) (rhD parL ℓ ω) parL.lay (zc parL ω)) ∅
      (fun _ => true) φ 0 0 1 :=
  (presAct_iff parL ℓ ω (fun _ => true) φ hD_parL hLv_parL hlev_parL 0 0 1).2 fun u _ hu => by
    obtain rfl : u = 0 := by omega
    exact active0 ℓ ω φ

end Pool.P0215.Tests
