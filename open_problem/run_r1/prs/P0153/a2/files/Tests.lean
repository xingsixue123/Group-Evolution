import Pool.P0153.CountB
import Pool.P0135.Tests

/-!
# Tests for P0153

Instantiations on P0135's satisfiable instance `hyp_J` (two levels, `B 0 = 4`, `B 1 = 2`, `T = 8`, one (b′)-end):
the record count, its ratio form (`r = 2`), and the affine cost bound. They show the hypotheses are satisfiable;
they do not show tightness.
-/

namespace Pool.P0153.Tests

open Pool.P0135 Pool.P0137 Pool.P0153 Pool.P0135.Tests

theorem card_J :
    (((theWalkB 2 8 BI tJ gI).filter counted).length : ℝ) ≤
      8 / (BI 0 : ℝ) +
        ∑ j ∈ Finset.Ico 1 2, (BI (j - 1) : ℝ) * KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (j - 1) / (BI j : ℝ) +
        KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (2 - 1) := by
  exact_mod_cast card_countedB_le hyp_J

theorem card_ratio_J :
    (((theWalkB 2 8 BI tJ gI).filter counted).length : ℝ) ≤
      8 / (BI 0 : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 2, (KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (j - 1) : ℝ) +
        KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (2 - 1) := by
  have := card_countedB_le_ratio hyp_J (r := 2) (fun j h1 h2 => by
    have : j = 1 := by omega
    subst this; norm_num [BI])
  exact_mod_cast this

theorem affine_J :
    (((theWalkB 2 8 BI tJ gI).filter counted).map fun x => 3 * Real.sqrt (len x) + 5).sum ≤
      3 * (8 / Real.sqrt (BI 0) +
        ∑ j ∈ Finset.Ico 1 2, (BI (j - 1) : ℝ) * KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (j - 1) / Real.sqrt (BI j) +
        KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (2 - 1) * Real.sqrt (BI (2 - 1))) +
      5 * (8 / (BI 0 : ℝ) +
        ∑ j ∈ Finset.Ico 1 2, (BI (j - 1) : ℝ) * KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (j - 1) / (BI j : ℝ) +
        KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (2 - 1)) := by
  exact_mod_cast sum_affineB_le hyp_J (by norm_num) (by norm_num)

/-! ### Negative controls: the walk on `hyp_J`, computed

The walk is `[0,3)` (the (b′)-record), `[3,4)` (the free covered record), `[4,6)` and `[6,8)` (finest bad records).
So 3 records are counted (more than `T/B 0 = 2`), and one counted record (`[3,4)`) is shorter than `B 1 = 2`. -/

lemma canon4 : Pool.P0057.canon 2 BI 4 = 0 := by
  unfold Pool.P0057.canon; rw [Nat.find_eq_zero]; left; decide
lemma canon8 : Pool.P0057.canon 2 BI 8 = 0 := by
  unfold Pool.P0057.canon; rw [Nat.find_eq_zero]; left; decide
lemma canon6 : Pool.P0057.canon 2 BI 6 = 1 := by
  unfold Pool.P0057.canon; rw [Nat.find_eq_iff]
  refine ⟨Or.inr le_rfl, fun m hm => ?_⟩
  have : m = 0 := by omega
  subst this; simp only [not_or]; exact ⟨by decide, by norm_num⟩

theorem walkJ : theWalkB 2 8 BI tJ gI =
    [⟨0, 3, 0, false, .bev 3 0⟩, ⟨3, 4, 2, true, .cov 4⟩, ⟨4, 6, 1, false, .bad⟩,
     ⟨6, 8, 1, false, .bad⟩] := by
  unfold theWalkB
  simp [potB, walkB, tJ, gI, next, BI, canon4, canon6, canon8]

/-- Negative control for the `K`-terms of the count: the counted records number `3 > T/B 0 = 2`, so the count
cannot be bounded by `T/B 0` alone. -/
theorem count_exceeds_first_term :
    (8 / (BI 0 : ℝ)) < (((theWalkB 2 8 BI tJ gI).filter counted).length : ℝ) := by
  rw [walkJ]; simp [List.filter_cons, counted, BI]; norm_num

/-- Negative control for the `K_{R-1}·c` term of `sum_costB_le`: the cost `f ℓ = 1` for `ℓ < 2`, `0` otherwise,
satisfies `hbig` with `a = 0`, but its sum over the counted records is `1 > 0 = T·a 0 + Σ … · a j`; so the
short-record term is needed. -/
theorem short_term_needed :
    (∀ j < 2, ∀ ℓ : ℕ, BI j ≤ ℓ → (fun ℓ : ℕ => if ℓ < 2 then (1 : ℝ) else 0) ℓ ≤ ℓ * 0) ∧
    (8 : ℝ) * 0 + ∑ j ∈ Finset.Ico 1 2, (BI (j - 1) : ℝ) * KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (j - 1) * 0 <
      (((theWalkB 2 8 BI tJ gI).filter counted).map
        fun x => (fun ℓ : ℕ => if ℓ < 2 then (1 : ℝ) else 0) (len x)).sum := by
  refine ⟨fun j hj ℓ hℓ => ?_, ?_⟩
  · have : 2 ≤ ℓ := by
      interval_cases j <;> simp [BI] at hℓ <;> omega
    simp [show ¬ ℓ < 2 by omega]
  · rw [walkJ]; simp [List.filter_cons, counted, len]

/-- `sum_sqrtB_le'` (the √ case of the general lemma) on `hyp_J`. -/
theorem sqrt_J' :
    (((theWalkB 2 8 BI tJ gI).filter counted).map fun x => Real.sqrt (len x)).sum ≤
      8 * (1 / Real.sqrt (BI 0)) +
        ∑ j ∈ Finset.Ico 1 2, (BI (j - 1) : ℝ) * KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (j - 1) * (1 / Real.sqrt (BI j)) +
        KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (2 - 1) * Real.sqrt (BI (2 - 1)) := by
  exact_mod_cast sum_sqrtB_le' hyp_J

end Pool.P0153.Tests
