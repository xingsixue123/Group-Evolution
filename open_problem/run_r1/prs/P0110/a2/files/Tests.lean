import Pool.P0110.Exp3IX

/-!
# Tests for the EXP3-IX machine (see PR.md §Tests): positive controls for the play law and the update, locality,
negative controls for rounding and saturation, and instances of `tuned_whp` (non-trivial regime `T = 10⁶`) and
`tuned_regret_le`.
-/

open Real Pool.P0001 Pool.P0023

namespace Pool.P0110

variable {n K R : ℕ}

/-- At the initial state the play law is uniform. -/
example [NeZero n] (η ε : ℝ) (i : Fin n) :
    prob η ε ((fun _ => 0, 0) : St n K R) i = 1 / n := by
  simp [prob, W, wt]

/-- After a loss on arm `a` (no saturation), its counter grows by `⌊1/((p_a+γ)ε)⌋`. -/
example [NeZero n] (η γ ε : ℝ) (s : St n K R) (a : Fin n)
    (hK : (s.1 a : ℕ) + incr γ ε (prob η ε s a) true ≤ K) :
    ((step η γ ε s a true).1 a : ℕ) = (s.1 a : ℕ) + ⌊1 / ((prob η ε s a + γ) * ε)⌋₊ := by
  simp only [step, Function.update_self, capAdd]
  rw [Nat.min_eq_left hK]; simp [incr]

/-- After no loss, nothing changes. -/
example [NeZero n] (η γ ε : ℝ) (s : St n K R) (a : Fin n) : (step η γ ε s a false).1 = s.1 := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp only [step, Function.update_self, capAdd, incr]
    ext; simp only [Bool.false_eq_true, if_false, add_zero]
    have := (s.1 j).isLt; omega
  · simp [step, hj]

/-- Locality: the counter of an arm that was not pulled never changes. -/
example [NeZero n] (η γ ε : ℝ) (s : St n K R) (a j : Fin n) (hj : j ≠ a) (b : Bool) :
    (step η γ ε s a b).1 j = s.1 j := by
  simp [step, hj]

lemma prob_one_init {K R : ℕ} : prob 1 (1 / 2) ((fun _ => 0, 0) : St 1 K R) 0 = 1 := by simp [prob, W, wt]

lemma incr_half : incr (1 / 2) (1 / 2) (1 : ℝ) true = 1 := by
  simp only [incr, if_true]; rw [Nat.floor_eq_iff (by norm_num)]; norm_num

/-- Negative control (rounding): the increment is the rounded-down IX estimate, strictly below `1/(p+γ)` here. -/
example : (1 / 2 : ℝ) * incr (1 / 2) (1 / 2) (prob 1 (1 / 2) ((fun _ => 0, 0) : St 1 5 5) 0) true <
    1 / (prob 1 (1 / 2) ((fun _ => 0, 0) : St 1 5 5) 0 + 1 / 2) := by
  have hp : prob 1 (1 / 2) ((fun _ => 0, 0) : St 1 5 5) 0 = 1 := prob_one_init
  rw [hp]
  have hf := incr_half
  rw [hf]; norm_num

/-- Negative control (saturation): with cap `K = 0`, a loss leaves the counter at `0` although the increment is
`1`, so the no-saturation hypothesis of `Psi_step` / `inv_reach` cannot be dropped. -/
example : incr (1 / 2) (1 / 2) (prob 1 (1 / 2) ((fun _ => 0, 0) : St 1 0 5) 0) true = 1 ∧
    ((step 1 (1 / 2) (1 / 2) ((fun _ => 0, 0) : St 1 0 5) 0 true).1 0 : ℕ) = 0 := by
  have hp : prob 1 (1 / 2) ((fun _ => 0, 0) : St 1 0 5) 0 = 1 := prob_one_init
  have hf := incr_half
  refine ⟨by rw [hp, hf], ?_⟩
  simp [step, capAdd]

/-- Non-trivial regime: at `n = 3`, `T = 10⁶`, `δ = 1/2` the threshold of `tuned_whp` (real-literal form) is below
`T`. -/
theorem threshold_lt_T :
    2 * Real.sqrt ((1 + Real.log 3) * 3 * 10 ^ 6) + 2 +
      Real.log 2 * (1 + Real.sqrt (3 * 10 ^ 6 / (1 + Real.log 3))) < (10 : ℝ) ^ 6 := by
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hl30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hs1 : Real.sqrt ((1 + Real.log 3) * 3 * 10 ^ 6) ≤ 3000 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hs2 : Real.sqrt (3 * 10 ^ 6 / (1 + Real.log 3)) ≤ 2000 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]; nlinarith
  have hs20 : 0 ≤ Real.sqrt (3 * 10 ^ 6 / (1 + Real.log 3)) := Real.sqrt_nonneg _
  have h3 : Real.log 2 * (1 + Real.sqrt (3 * 10 ^ 6 / (1 + Real.log 3))) ≤ 2001 := by nlinarith
  calc 2 * Real.sqrt ((1 + Real.log 3) * 3 * 10 ^ 6) + 2 +
        Real.log 2 * (1 + Real.sqrt (3 * 10 ^ 6 / (1 + Real.log 3)))
      ≤ 2 * 3000 + 2 + 2001 := by gcongr
    _ < (10 : ℝ) ^ 6 := by norm_num

/-- The threshold of the `T = 10⁶` instance below equals the real-literal form of `threshold_lt_T`. -/
example : 2 * Real.sqrt ((1 + Real.log (3 : ℕ)) * (3 : ℕ) * (10 ^ 6 : ℕ)) + 2 +
      Real.log (1 / (1 / 2)) * (1 + Real.sqrt ((3 : ℕ) * (10 ^ 6 : ℕ) / (1 + Real.log (3 : ℕ)))) =
    2 * Real.sqrt ((1 + Real.log 3) * 3 * 10 ^ 6) + 2 +
      Real.log 2 * (1 + Real.sqrt (3 * 10 ^ 6 / (1 + Real.log 3))) := by
  norm_num

/-- `tuned_whp` in the non-trivial regime `n = 3`, `T = 10⁶`, `δ = 1/2`. -/
example (ℓ : LossSeq 3) (i : Fin 3) :
    probGe (tuned 3 (10 ^ 6)) ℓ (10 ^ 6) (fun s => ((s.2 : ℕ) : ℝ) - cumLoss ℓ (10 ^ 6) i)
      (2 * Real.sqrt ((1 + Real.log (3 : ℕ)) * (3 : ℕ) * (10 ^ 6 : ℕ)) + 2 +
        Real.log (1 / (1 / 2)) * (1 + Real.sqrt ((3 : ℕ) * (10 ^ 6 : ℕ) / (1 + Real.log (3 : ℕ))))) ≤ 2 * (1 / 2) :=
  tuned_whp (10 ^ 6) (by norm_num) ℓ i (by norm_num) (by norm_num)

/-- `tuned_regret_le` at `δ = 1/T`. -/
example (T : ℕ) (hT : 1 ≤ T) (ℓ : LossSeq 3) :
    regret (tuned 3 T) ℓ T ≤ 2 * Real.sqrt ((1 + Real.log (3 : ℕ)) * (3 : ℕ) * T) + 2 +
      Real.log (1 / (1 / (T : ℝ))) * (1 + Real.sqrt ((3 : ℕ) * T / (1 + Real.log (3 : ℕ)))) +
      2 * (1 / (T : ℝ)) * T := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  exact tuned_regret_le T hT ℓ (by positivity) (by rw [div_le_one (by positivity)]; exact hT')

end Pool.P0110
