import Pool.P0033.ProbingCost

/-!
# Tests for the probing-cost lemmas

* Negative control (`abel_fails_without_antitone`): with an *increasing* rate the summation-by-parts bound fails, so the
  hypothesis `r (t+1) ≤ r t` is needed.
* Negative control (`abel_fails_without_nonpos`): if `x` becomes positive the bound fails, so `x t ≤ 0` is needed.
* Positive instance (`probing_cost_instance`): the exponential-profile bound applies to the gap path `G t = t` (an arm that
  falls behind by 1 per round, so `M = G`), with `A = 1`, `η = 1`, `θ = 0`, `c = 1`. The bound `e·(min (M N) 0 - 0 + 1)
  = e` is finite and independent of `N`, while the naive constant-rate cost `Σ_{t<N} 1·1 = N` is not.
-/

open Finset Real

namespace Pool.P0033

/-- Rates `0, 1, 1, …` (increasing at the start) and `x = 0, -1, 0, 0, …` give a positive sum. -/
lemma abel_fails_without_antitone :
    ¬ (∀ (r x : ℕ → ℝ), (∀ t, 0 ≤ r t) → x 0 = 0 → (∀ t, x t ≤ 0) →
      ∑ t ∈ range 2, r t * (x (t + 1) - x t) ≤ 0) := by
  intro h
  have := h (fun t => if t = 0 then 0 else 1) (fun t => if t = 1 then -1 else 0)
    (fun t => by split_ifs <;> norm_num) (by simp) (fun t => by split_ifs <;> norm_num)
  simp [Finset.sum_range_succ] at this
  linarith

/-- With a constant rate and `x` going positive, the sum is positive. -/
lemma abel_fails_without_nonpos :
    ¬ (∀ (r x : ℕ → ℝ), (∀ t, 0 ≤ r t) → (∀ t, r (t + 1) ≤ r t) → x 0 = 0 →
      ∑ t ∈ range 1, r t * (x (t + 1) - x t) ≤ 0) := by
  intro h
  have := h (fun _ => 1) (fun t => if t = 0 then 0 else 1) (fun _ => by norm_num) (fun _ => le_rfl)
    (by simp)
  simp at this
  linarith

/-- An arm falling behind by one per round: its probing cost under the exponential profile stays bounded by `e`. -/
lemma probing_cost_instance (N : ℕ) :
    ∑ t ∈ range N, expRate 1 1 0 ((t : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) - ((t : ℕ) : ℝ)) ≤ exp 1 := by
  have h := probing_cost_le (A := 1) (η := 1) (θ := 0) (c := 1) (by norm_num) (by norm_num)
    (fun t => (t : ℝ)) (fun t => (t : ℝ)) (fun _ => le_rfl)
    (fun a b hab => by simp only; exact_mod_cast hab) rfl (fun t => by push_cast; linarith) N
  have hmin : min ((N : ℕ) : ℝ) 0 = 0 := min_eq_right (Nat.cast_nonneg N)
  simp only [hmin, Nat.cast_zero, min_self, sub_zero, zero_add, one_mul, mul_one, div_one] at h
  simpa using h

end Pool.P0033
