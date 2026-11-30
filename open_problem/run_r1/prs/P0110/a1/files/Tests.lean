import Pool.P0110.Exp3IX

/-!
# Tests for the EXP3-IX machine

* Positive control (play law): at the initial state, every arm is played with probability `1/n`.
* Positive control (update): after a loss on arm `a`, the counter of `a` grows by exactly `⌊1/((p_a+γ)ε)⌋`.
  After no loss it does not change.
* Negative control: the counter of an arm that was not pulled never changes.
* The no-saturation hypotheses of `regret_whp` are met by the tuned machine (`tuned_whp` applies at `n = 3`,
  `T = 10`), and `regret_le` applies with `δ = 1/T`.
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

/-- Negative control: the counter of an arm that was not pulled never changes. -/
example [NeZero n] (η γ ε : ℝ) (s : St n K R) (a j : Fin n) (hj : j ≠ a) (b : Bool) :
    (step η γ ε s a b).1 j = s.1 j := by
  simp [step, hj]

/-- `tuned_whp` at `n = 3`, `T = 10`. -/
example (ℓ : LossSeq 3) (i : Fin 3) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    probGe (tuned 3 10) ℓ 10 (fun s => ((s.2 : ℕ) : ℝ) - cumLoss ℓ 10 i)
      (2 * Real.sqrt ((1 + Real.log (3 : ℕ)) * (3 : ℕ) * (10 : ℕ)) + 2 +
        Real.log (1 / δ) * (1 + Real.sqrt ((3 : ℕ) * (10 : ℕ) / (1 + Real.log (3 : ℕ))))) ≤ 2 * δ :=
  tuned_whp 10 (by norm_num) ℓ i hδ hδ1

/-- `regret_le` for the tuned parameters with `δ = 1/T`. -/
example (T : ℕ) (hT : 1 ≤ T) (ℓ : LossSeq 3) :
    regret (tuned 3 T) ℓ T ≤
      log (3 : ℕ) / (2 * gamT 3 T) +
        (gamT 3 T + 2 * gamT 3 T / 2) * (∑ j, cumLoss ℓ T j + log (1 / (1 / (T : ℝ))) / (2 * gamT 3 T)) +
        T * ((1 + gamT 3 T) * (1 / T)) + log (1 / (1 / (T : ℝ))) / (2 * gamT 3 T) +
        2 * (1 / (T : ℝ)) * T := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  exact regret_le (η := 2 * gamT 3 T) (by unfold gamT; positivity) (by unfold gamT; positivity)
    (by positivity) le_rfl le_rfl ℓ (by positivity) (by rw [div_le_one (by positivity)]; exact hT')

end Pool.P0110
