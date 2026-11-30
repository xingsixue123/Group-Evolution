-- evidence: other Ev.whp_R0
import Pool.P0114.Tests

open Pool.P0001 Pool.P0023 Pool.P0114

/-- With counter capacity `R = 0`, `WhpRegret` holds for EVERY machine, horizon, arm, `B > 0` and `δ ≥ 0`:
the saturated counter reads 0, so "realized loss − cumLoss ≥ B" never happens. -/
theorem Ev.whp_R0 {n : ℕ} (M : Machine n) (H : ℕ) (i : Fin n) (B δ : ℝ) (hB : 0 < B) (hδ : 0 ≤ δ) :
    WhpRegret M 0 H i B δ := by
  intro ℓ m _
  unfold probGe
  have hc : ∀ (p : (withLoss M 0).State), ¬ (B ≤ ((p.2 : ℕ) : ℝ) - cumLoss ℓ m i) := by
    intro p hp
    have h0 : (p.2 : ℕ) = 0 := by have := p.2.isLt; omega
    have hcl : 0 ≤ cumLoss ℓ m i := by
      unfold cumLoss; exact Finset.sum_nonneg fun _ _ => by positivity
    rw [h0] at hp; push_cast at hp; linarith
  have : ∑ s : (withLoss M 0).State, ((withLoss M 0).stateDist ℓ m s).toReal *
      (if B ≤ ((s.2 : ℕ) : ℝ) - cumLoss ℓ m i then (1:ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [if_neg (hc s)]; ring
  rw [this]; exact hδ

/-- Contrast with the PR's own negative control `not_whp_constArm` (capacity 1): the SAME machine, horizon, arm and
`B` satisfy `WhpRegret` with δ = 0 once the capacity is 0, although its realized regret is 1 with probability 1. -/
theorem Ev.whp_constArm_R0 : WhpRegret (constArm 2 1) 0 1 0 (1/2) 0 :=
  Ev.whp_R0 _ _ _ _ _ (by norm_num) le_rfl
