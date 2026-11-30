-- evidence: other Ev.whp_of_capacity_lt
-- WhpRegret is vacuous once B exceeds the counter capacity R: every machine satisfies it with δ = 0.
import Pool.P0114.Basic

open Pool.P0001 Pool.P0023 Pool.P0114

namespace Ev

theorem whp_of_capacity_lt {n : ℕ} (M : Machine n) (R H : ℕ) (i : Fin n) (B : ℝ) (hB : (R : ℝ) < B) :
    WhpRegret M R H i B 0 := by
  intro ℓ m _
  unfold probGe
  refine le_of_eq (Finset.sum_eq_zero fun p _ => ?_)
  have h1 : ((p.2 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.lt_succ_iff.mp p.2.isLt
  have h2 : 0 ≤ cumLoss ℓ m i := Finset.sum_nonneg fun _ _ => by positivity
  have : ¬ B ≤ ((p.2 : ℕ) : ℝ) - cumLoss ℓ m i := by linarith
  simp [this]

/-- In particular R = 0: every machine has "regret < 1 with probability 1" for every horizon. -/
theorem whp_R0 {n : ℕ} (M : Machine n) (H : ℕ) (i : Fin n) : WhpRegret M 0 H i 1 0 :=
  whp_of_capacity_lt M 0 H i 1 (by norm_num)

end Ev
