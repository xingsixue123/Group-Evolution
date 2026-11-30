import Pool.P0184.WalkFin
import Pool.P0153.Tests

/-!
# Tests for `walk_sum_fin`

On P0135's satisfiable instance `hyp_J` (`T = 8`, `B 0 = 4`, `B 1 = 2`; walk `[0,3)` (b″) of thread 0, `[3,4)` free
covered, `[4,6)`, `[6,8)` finest bad; P0153's `walkJ`).
-/

namespace Pool.P0184.Tests

open Pool.P0135 Pool.P0137 Pool.P0153 Pool.P0135.Tests Pool.P0153.Tests Pool.P0184

/-- Per-round costs: `-2` on the (b″)-record, `1` elsewhere. -/
noncomputable def hcJ : ℕ → ℝ := fun u => if u < 3 then -2 else 1

/-- **Positive instance**: every hypothesis holds (counted records cost `len`, the (b″)-record of thread 0 costs
`-6 = -(B 0·a 1 + c)`), so the conclusion is available. -/
theorem instance_J :
    ∑ u ∈ Finset.range 8, hcJ u ≤
      8 * 1 + ∑ j ∈ Finset.Ico 1 2, (BI (j - 1) : ℝ) * (nBadB 8 BI tJ (j - 1) : ℝ) * 1 +
        (nBadB 8 BI tJ (2 - 1) : ℝ) * 2 + 0 * ((theWalkB 2 8 BI tJ gI).countP freeBad : ℝ) := by
  refine walk_sum_fin hyp_J hcJ (fun ℓ => ℓ) (fun _ => 1) 2 0 (fun _ => 6)
    (fun _ _ => by norm_num) (by norm_num) (fun _ _ ℓ _ => by simp) (fun ℓ hℓ => ?_) ?_ ?_ ?_ ?_
  · have h2 : BI (2 - 1) = 2 := rfl
    rw [h2] at hℓ
    have h1 : ℓ ≤ 2 := by omega
    exact_mod_cast h1
  · intro x hx _
    rw [walkJ] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [hcJ, len, Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range] <;> norm_num
  · intro x hx e i hout
    rw [walkJ] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp at hout
    simp [hcJ, Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range]; norm_num
  · intro x hx hfb
    rw [walkJ] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [freeBad] at hfb
  · intro i
    simp only [Finset.Ico_self, Finset.sum_singleton, show Finset.Ico 1 2 = {1} from rfl]
    split_ifs <;> simp [BI] <;> norm_num

/-- **Negative control for `hw`**: with an uncompensated (b″)-record of positive cost (`+1` per round on `[0,3)`,
`w 0 = -3`) and all other hypotheses holding with `f = 0`, `a = 0`, `c = cf = 0`, the conclusion `Σ ≤ 0` fails
(`Σ = 3`). So the weights `w` must dominate the count weights. -/
theorem hw_needed :
    let hc : ℕ → ℝ := fun u => if u < 3 then 1 else 0
    (∀ x ∈ theWalkB 2 8 BI tJ gI, counted x = true →
      ∑ u ∈ Finset.Ico x.start x.stop, hc u ≤ (fun _ : ℕ => (0 : ℝ)) (len x)) ∧
    (∀ x ∈ theWalkB 2 8 BI tJ gI, ∀ e i, x.out = .bev e i →
      ∑ u ∈ Finset.Ico x.start x.stop, hc u ≤ -(fun _ : ℕ => (-3 : ℝ)) i) ∧
    (8 : ℝ) * 0 + ∑ j ∈ Finset.Ico 1 2, (BI (j - 1) : ℝ) * (nBadB 8 BI tJ (j - 1) : ℝ) * 0 +
        (nBadB 8 BI tJ (2 - 1) : ℝ) * 0 + 0 * ((theWalkB 2 8 BI tJ gI).countP freeBad : ℝ) <
      ∑ u ∈ Finset.range 8, hc u := by
  intro hc
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hct
    rw [walkJ] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp [counted] at hct
    all_goals simp only [hc]; norm_num [Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range]
  · intro x hx e i hout
    rw [walkJ] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp at hout
    simp only [hc, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  · simp only [hc, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num

end Pool.P0184.Tests
