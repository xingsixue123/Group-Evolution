import Pool.P0001.Targets
import Pool.P0161.Defs

/-!
# Audit probe (task 4): degenerate parameters of P0001's target

* `machine_zero_isEmpty`: there is no machine on `0` arms; so `Family` takes a proof of `1 ≤ n` and a statement
  "for every machine on 0 arms" would be vacuous. The upper-bound target never quantifies over `Machine 0`.
* `regret_one_arm` (= P0161's `regret_one`): with one arm, every machine has regret `0`: the slice `n = 1` of the
  target is trivially true (harmless: the target also quantifies over every `2 ≤ n ≤ T`).
* `regret_horizon_zero`: over `0` rounds the regret is `0`; `T = 0` is outside the range `1 ≤ n ≤ T` anyway.
* `memoryBound_one_one`: with `k ≥ 1`, `MemoryBound F C k` forces the machine at `n = T = 1` to have exactly ONE
  state (`log(1·1) = 0`); this is satisfiable (the one-state machine has regret `0` there), so it does not make
  the target false; with `k = 0` the bound is a constant number of bits.
* `regretBound_one_one`: with `k' ≥ 1`, the regret target at `n = T = 1` is `regret ≤ 0`, which every machine meets.
-/

open scoped ENNReal Pool.P0001
open Pool.P0001

namespace Audit.Degenerate

theorem machine_zero_isEmpty : IsEmpty (Machine 0) := ⟨fun M => by
  obtain ⟨s, -⟩ := M.init.support_nonempty
  obtain ⟨a, -⟩ := (M.act 0 s).support_nonempty
  exact a.elim0⟩

/-- "For every machine on `0` arms" is vacuous (the lower-bound trap of 0.2); it does not occur in the upper target. -/
theorem forall_machine_zero (P : Machine 0 → Prop) : ∀ M, P M :=
  fun M => (machine_zero_isEmpty.false M).elim

theorem regret_one_arm (M : Machine 1) (ℓ : LossSeq 1) (T : ℕ) : regret M ℓ T = 0 :=
  Pool.P0161.regret_one M ℓ T

theorem regret_horizon_zero {n : ℕ} (M : Machine n) (ℓ : LossSeq n) : regret M ℓ 0 = 0 := by
  simp [regret, bestLoss, cumLoss]

lemma memBits_lt_one_of_card_ge_two {n : ℕ} (M : Machine n) (h : 2 ≤ Fintype.card M.State) :
    1 ≤ M.memBits := by
  unfold Machine.memBits
  have h2 : (2 : ℝ) ≤ Fintype.card M.State := by exact_mod_cast h
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2

/-- With `k ≥ 1`, the memory target forces ONE state at `n = T = 1`. -/
theorem memoryBound_one_one (F : Family) (C : ℝ) (k : ℕ) (hk : 1 ≤ k) (h : MemoryBound F C k) :
    Fintype.card (F 1 1 le_rfl).State = 1 := by
  have hm := h 1 1 le_rfl le_rfl
  simp only [Nat.cast_one, mul_one, Real.log_one] at hm
  rw [zero_pow (show k ≠ 0 by omega), mul_zero] at hm
  have hpos : 0 < Fintype.card (F 1 1 le_rfl).State := by
    have : Nonempty (F 1 1 le_rfl).State := ⟨(F 1 1 le_rfl).init.support_nonempty.some⟩
    exact Fintype.card_pos
  by_contra hne
  have h2 : 2 ≤ Fintype.card (F 1 1 le_rfl).State := by omega
  have := memBits_lt_one_of_card_ge_two _ h2
  linarith

/-- The one-state machine meets that constraint (so it is not a hidden contradiction). -/
theorem triv_card_one : Fintype.card (Pool.P0161.triv 1 le_rfl).State = 1 :=
  Fintype.card_eq_one_iff.2 ⟨(), fun _ => rfl⟩

/-- With `k' ≥ 1` the regret target at `n = T = 1` reads `regret ≤ 0`, met by every machine. -/
theorem regretBound_one_one (C' : ℝ) (k' : ℕ) (hk : 1 ≤ k') (M : Machine 1) (ℓ : LossSeq 1) :
    regret M ℓ 1 ≤ C' * Real.sqrt ((1 : ℕ) * (1 : ℕ)) * Real.log ((1 : ℕ) * (1 : ℕ)) ^ k' := by
  rw [regret_one_arm]
  simp only [Nat.cast_one, mul_one, Real.log_one]
  simp [zero_pow (show k' ≠ 0 by omega)]

end Audit.Degenerate

#print axioms Audit.Degenerate.machine_zero_isEmpty
#print axioms Audit.Degenerate.memoryBound_one_one
#print axioms Audit.Degenerate.regretBound_one_one
#print axioms Audit.Degenerate.regret_horizon_zero
