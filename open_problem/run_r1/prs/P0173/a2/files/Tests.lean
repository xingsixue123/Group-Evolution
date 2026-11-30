import Pool.P0173.Statement

/-!
# Tests

* `empty_class_step` (negative control for the class hypothesis): for the EMPTY class the step holds vacuously
  (there are no bases) for every `c, k`, while `hzero` fails. So `mainIn` genuinely needs its zero-bit member.
* `true_class` (positive control): with the trivial class the step is P0161's `DZStepAt` (`stepAtIn_true`).
* `trivCoin_mem`: the all-`Unit` coin algorithm is a homogeneous zero-bit member of `CoinCls`.
-/

open Pool.P0001 Pool.P0161

namespace Pool.P0173.Tests

theorem empty_class_step (c : ℝ) (k : ℕ) : StepAtIn (fun _ => False) c k := by
  intro n T hn hnT hq MB hMB
  exact absurd hMB id

theorem empty_class_no_zero :
    ¬ ∀ (n : ℕ), 1 ≤ n → ∃ M0 : Machine n, (fun _ => False) M0 ∧ M0.IsHomogeneous ∧ M0.memBits ≤ 0 := by
  intro h
  obtain ⟨_, h0, _⟩ := h 1 le_rfl
  exact h0

theorem true_class (c : ℝ) (k : ℕ) : StepAtIn (fun _ => True) c k ↔ DZStepAt c k := stepAtIn_true

theorem trivCoin_mem (n : ℕ) (hn : 1 ≤ n) :
    CoinCls (trivCoin n hn).toMachine ∧ (trivCoin n hn).toMachine.memBits ≤ 0 := by
  obtain ⟨M0, hc, -, hm⟩ := coinCls_zero n hn
  refine ⟨⟨trivCoin n hn, ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, rfl⟩, ?_⟩
  show Real.logb 2 (Fintype.card (Unit × Unit)) ≤ 0
  simp

end Pool.P0173.Tests
