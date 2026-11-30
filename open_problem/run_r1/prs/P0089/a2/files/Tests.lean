import Pool.P0089.Hedge

/-!
# Tests

* `pw_zero_example`: with zero perturbation the perturbed weights are P0019's weights.
* an `example`: `hedge_interval_hyp` applies to a concrete instance (one copy, `L = 1`, `T = 2`, copy always
  present, zero losses, `ρ = 0`), so its hypotheses are satisfiable.
-/

namespace Pool.P0089.Tests

open Pool.P0089

lemma pw_zero_example (q : Fin 2 → ℝ) (η : ℝ) (aw : ℕ → Fin 2 → Bool) (c : ℕ → Fin 2 → ℝ) (t : ℕ) :
    pw q η aw c (fun _ => 0) t = Pool.P0019.sw q η aw c t := pw_zero t

/-- `hedge_interval_hyp` applies to a concrete instance (all hypotheses discharged). -/
example : True := by
  have := hedge_interval_hyp (ι₀ := Fin 1) (L := 1) (fun _ _ => True) (fun _ _ => (0 : ℝ))
    (fun _ _ => le_rfl) (fun _ _ => zero_le_one) one_pos le_rfl (fun _ => 0) (fun _ => by simp)
    2 (by norm_num) 0 0 2 (by norm_num) (fun _ _ _ => trivial)
  trivial

/-- Negative control (reviewers' example): the unaligned block of level `1` starting at `1` is not awake,
while the aligned block of level `1` starting at `2` is. -/
example : specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((1 : Fin 3), (1 : Fin 4))) = false ∧
    specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((1 : Fin 3), (2 : Fin 4))) = true := by
  refine ⟨?_, ?_⟩ <;> simp [specAw] <;> decide

end Pool.P0089.Tests
