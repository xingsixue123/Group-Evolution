import Pool.P0207.Assemble
import Pool.P0194.Tests

/-!
# Tests for P0207, on P0194's test instance `Pool.P0194.Tests.par` (one copy, one thread with one slot of weight 1/2,
`wB = wE = 1/4`, `cB = 4`, constant BASE pulling arm 1, margin −1).
-/

namespace Pool.P0207.Tests

open Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0194.Tests Pool.P0200 Pool.P0207

variable (ℓ : LossSeq 2) (ω : ℕ → RC par)

/-- Positive control: B̂ recomputed from the external history after one BASE round with loss 1 on BASE's arm is
`cB = 4`, as P0194's `Bh`. -/
theorem bhE_base (h : (ω 0).1 = none) (hl : ℓ 0 1 = true) :
    BhE par ℓ (fun v => extR par (ω v)) 1 = 4 ∧ Bh par ℓ ω 1 = 4 := by
  have hb : isB par (ω 0).1 = true := by simp [isB, h]
  refine ⟨?_, ?_⟩
  · simp [BhE, extR, hb, hl, cst]
  · rw [Bh_eq]; simp [BhE, extR, hb, hl, cst]

/-- Negative control: an exploitation round does not move B̂. -/
theorem bhE_exploit (h : (ω 0).1 = some none) : BhE par ℓ (fun v => extR par (ω v)) 1 = 0 := by
  have hb : isB par (ω 0).1 = false := by simp [isB, h]
  simp [BhE, extR, hb]

/-- Negative control: the rule never fires before the copy's entry. -/
theorem rule_before_entry (Λ : Fin 1 → ℕ → ℝ) (Bh : ℕ → ℝ) (u : ℕ) (h : ℕ → ℝ) :
    rhOf (fun _ : Fin 1 => u + 1) 1 Λ Bh u 0 h = false := by
  simp [rhOf]

/-- Positive control: the rule fires at a check when the margin is met. -/
theorem rule_fires (h : ℕ → ℝ) (hh : h 1 - h 0 ≥ 0) :
    rhOf (fun _ : Fin 1 => 0) 1 (fun _ _ => -1) (fun _ => 0) 0 0 h = true := by
  simp only [rhOf, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨le_rfl, one_dvd _⟩, ?_⟩
  linarith

/-- The test instance's round weights form a law, so `count_bad_round` and `exp_walkRHS_round` apply to it. -/
theorem par_isLaw : par.IsLaw := by
  refine ⟨by norm_num, by norm_num, fun _ => by norm_num, ?_⟩
  simp
  norm_num

/-- The slot permutation action preserves P0194's weights on the test instance. -/
theorem perm_weight (τ : (j : Fin par.D) → Equiv.Perm (Fin (par.sl j))) (rc : RC par) :
    wR par ((permActR par).act τ rc) = wR par rc := (permActR par).μ_act τ rc

end Pool.P0207.Tests
