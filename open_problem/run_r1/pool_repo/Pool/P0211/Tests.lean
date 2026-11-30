import Pool.P0211.RuleD
import Pool.P0194.Tests

open Finset Pool.P0001 Pool.P0194 Pool.P0211 Pool.P0194.Tests

/-!
# Tests for P0211 (on P0194's test instance: one copy, one slot, margin `−1`)

* `rule_fired` (positive control of `mem_aux_succ`): after a slot round 0 the copy is retired at round 1 because the
  rule fired (it was not retired at round 0).
* Negative control `estGap_ge`: there the estimated gap is NOT below the margin, so `estGapD_lt` needs its
  hypothesis that the copy is still active at `c + 1`.
* Positive controls (`Pos`, instance `parP`: P0194's instance with epochs of length 2, so no merge at the end of
  round 0, and margin `100`): the copy is active at rounds 0 and 1 (`act0`, `act1`, after a BASE round 0), so
  `estGapD_lt` applies (`estGap_pos`), its gap is computed (`estGap_val`: `−4·ℓ₀(1)`, a non-trivial strict
  inequality `< 100`), and `check_le` applies on `[0, 2)` at the check boundary 1 (`check_pos`).
-/

namespace Pool.P0211.Tests

variable (ℓ : LossSeq 2) (ω : ℕ → RC par) (φ : ℕ → ℕ → ℕ → Fin par.K → Fin 1 → Bool)

/-- Positive control of `mem_aux_succ`: after a slot round 0 the retirement comes from the rule (the copy was not
retired at round 0, so the rule fired). -/
theorem rule_fired (h : (ω 0).1 = some (some ⟨0, 0⟩)) :
    rhD par ℓ ω 0 0 ((pool par ℓ ω (fun _ => true) φ 1).est 0) = true := by
  have hr := retire_fires ℓ ω φ h
  rw [mem_aux_succ] at hr
  rcases hr with h0 | ⟨_, h1⟩
  · simp [pool, Pool.P0156.gRun] at h0
  · exact h1

/-- Negative control: when the rule fires (margin `−1`), the estimated gap is NOT below the margin, so
`estGapD_lt`'s hypothesis "active at `c + 1`" cannot be dropped. -/
theorem estGap_ge (h : (ω 0).1 = some (some ⟨0, 0⟩)) :
    ¬ estGapD par ℓ (fun _ => true) φ ω 0 1 < par.Λ 0 0 := by
  have h1 := rule_fired ℓ ω φ h
  unfold rhD at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  unfold estGapD
  push_neg
  exact h1.2

end Pool.P0211.Tests

namespace Pool.P0211.Tests.Pos

/-- P0194's instance with epochs of length 2 (no merge at the end of round 0) and a large margin. -/
noncomputable abbrev parP : ParD 2 (Fin 1) := { par with Bt := fun _ => 2, Λ := fun _ _ => 100 }

variable (ℓ : LossSeq 2) (ω : ℕ → RC parP) (φ : ℕ → ℕ → ℕ → Fin parP.K → Fin 1 → Bool)

theorem act0 : (0 : Fin 1) ∈ active parP ℓ ω (fun _ => true) φ 0 := by
  simp [active, sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit,
    Pool.P0065.newAtT, Pool.P0095.members]

theorem act1 (h : (ω 0).1 = none) : (0 : Fin 1) ∈ active parP ℓ ω (fun _ => true) φ 1 := by
  have hc : ∀ a, Pool.P0065.canonT 1 (fun _ => 2) a = 0 := fun a =>
    Nat.le_zero.1 (Pool.P0065.canonT_le (D := 1) (Bt := fun _ => 2) a)
  have hl : ¬ (100 : ℝ) ≤ -(4 * ((ℓ 0 1).toNat : ℝ)) := by
    have : (0 : ℝ) ≤ ((ℓ 0 1).toNat : ℝ) := Nat.cast_nonneg _
    linarith
  simp [hc, hl, active, sp, pool, Pool.P0156.gRun, Pool.P0176.dzUpd, Pool.P0176.dzUpdO, Pool.P0176.dzIncO, Pool.P0176.dzC,
    Pool.P0176.obsR, Pool.P0176.blockMem, Pool.P0156.gStep, zc, h, ℓr, rhD, Bh, isB, bAct,
    Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0095.members]


/-- Positive control of `estGapD_lt`: the copy is active at 0 and 1, so the theorem applies. -/
theorem estGap_pos (h : (ω 0).1 = none) : estGapD parP ℓ (fun _ => true) φ ω 0 1 < 100 :=
  estGapD_lt parP ℓ (fun _ => true) φ ω 0 0 (act0 ℓ ω φ) (act1 ℓ ω φ h) le_rfl (by simp)

/-- The value: after a BASE round 0, the estimated gap is `−4·ℓ₀(1)` (data `0`, B̂ = cB·loss of BASE's arm). -/
theorem estGap_val (h : (ω 0).1 = none) : estGapD parP ℓ (fun _ => true) φ ω 0 1 = -(4 * ((ℓ 0 1).toNat : ℝ)) := by
  have hc : ∀ a, Pool.P0065.canonT 1 (fun _ => 2) a = 0 := fun a =>
    Nat.le_zero.1 (Pool.P0065.canonT_le (D := 1) (Bt := fun _ => 2) a)
  simp [estGapD, hc, pool, Pool.P0156.gRun, Pool.P0176.dzUpd, Pool.P0176.dzUpdO, Pool.P0176.dzIncO,
    Pool.P0176.dzC, Pool.P0176.obsR, Pool.P0176.blockMem, Pool.P0156.gStep, zc, h, ℓr, rhD, Bh, isB, bAct,
    Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0095.members]

/-- Positive control of `check_le` on `[0, 2)`, check boundary `1`, with any width `W` meeting its hypothesis. -/
theorem check_pos (h : (ω 0).1 = none) (W : ℝ)
    (hconc : ∑ t ∈ Finset.Ico (parP.E 0) 1, (ℓr parP ℓ t 0 - bPol parP ℓ ω t) ≤ estGapD parP ℓ (fun _ => true) φ ω 0 1 + W) :
    ∑ t ∈ Finset.Ico (parP.E 0) 1, (ℓr parP ℓ t 0 - bPol parP ℓ ω t) < parP.Λ 0 (1 - 1) + W :=
  check_le parP ℓ (fun _ => true) φ ω 0 2 (fun t _ ht => by
    interval_cases t
    · exact act0 ℓ ω φ
    · exact act1 ℓ ω φ h) W 1 (by simp) (by norm_num) (by simp) hconc

end Pool.P0211.Tests.Pos
