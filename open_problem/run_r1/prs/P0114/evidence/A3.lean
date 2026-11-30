-- evidence: other Ev.whp_zero_capacity
import Pool.P0114.Basic

open Pool.P0001 Pool.P0023

/-- With counter capacity `R = 0` the ghost counter is always `0`, so `WhpRegret` holds with `δ = 0` for EVERY
machine and every `B > 0`: the predicate is vacuous unless the capacity covers the horizon (`R ≥ H`). -/
theorem Ev.whp_zero_capacity {n : ℕ} (M : Machine n) (H : ℕ) (i : Fin n) {B : ℝ} (hB : 0 < B) :
    Pool.P0114.WhpRegret M 0 H i B 0 := by
  intro ℓ m _
  unfold probGe
  refine le_of_eq (Finset.sum_eq_zero fun p _ => ?_)
  have h0 : ((p.2 : ℕ) : ℝ) = 0 := by
    have h1 : (p.2 : ℕ) = 0 := by have := p.2.isLt; omega
    rw [h1]; simp
  have hc : 0 ≤ cumLoss ℓ m i := by
    unfold cumLoss; exact Finset.sum_nonneg fun _ _ => by positivity
  have : ¬ B ≤ ((p.2 : ℕ) : ℝ) - cumLoss ℓ m i := by rw [h0]; linarith
  rw [if_neg this, mul_zero]
