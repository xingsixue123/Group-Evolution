import Pool.P0069.Restart
import Pool.P0001.Tests

/-!
# Tests for restarts and the anytime EXP3

* Positive control (tightness of `regret_seq_le`): on P0001's `ℓbad0` (arm `0` always loses, arm
  `1` never), "arm `0` for `L` rounds, then arm `1`" has regret exactly `L`. That is the right-hand
  side of `regret_seq_le` (`L + 0`).
* Negative control: the same machine does not have regret `0`, so `regret_seq_le` is not
  vacuous here.
* `L = 0`: `seq A B 0` is `B` from round `0` on.
* Non-vacuity of the anytime theorem: it applies to every `n ≥ 1`, `T`, `ℓ` and `m ≤ T`. At
  `m = 0` its bound is `0`, which is exact. Instances with `n = 2`, `T = 100`.
-/

open Pool.P0001

namespace Pool.P0069

/-- "Arm `0` for `L` rounds, then arm `1`". -/
noncomputable def zeroThenOne (L : ℕ) : Machine 2 := seq (constMachine 0) (constMachine 1) L

lemma zeroThenOne_expLoss (L : ℕ) (t : ℕ) :
    (zeroThenOne L).expLoss ℓbad0 t = if t < L then 1 else 0 := by
  by_cases h : t < L
  · rw [zeroThenOne, expLoss_seq_lt _ _ _ _ _ h, constMachine_expLoss]; simp [ℓbad0, h]
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + L := ⟨t - L, by omega⟩
    rw [zeroThenOne, expLoss_seq_ge, constMachine_expLoss]; simp [shift, ℓbad0]

/-- Positive control: the regret is exactly `L` after `L + m` rounds. -/
theorem zeroThenOne_regret (L m : ℕ) : regret (zeroThenOne L) ℓbad0 (L + m) = L := by
  rw [regret, bestLoss_ℓbad0, sub_zero, Finset.sum_range_add]
  simp only [zeroThenOne_expLoss]
  have h1 : ∑ x ∈ Finset.range L, (if x < L then (1 : ℝ) else 0) = L := by
    rw [Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_range.1 hx)]; simp
  have h2 : ∑ x ∈ Finset.range m, (if L + x < L then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => if_neg (by omega)
  rw [h1, h2, add_zero]

/-- `regret_seq_le` is tight here: its right-hand side is `L + 0`. -/
example (L m : ℕ) :
    regret (constMachine (0 : Fin 2)) ℓbad0 L + regret (constMachine (1 : Fin 2)) (shift ℓbad0 L) m =
      L := by
  rw [constMachine_regret, constMachine_regret]
  have hb : bestLoss (shift ℓbad0 L) m = 0 := by
    have : shift ℓbad0 L = ℓbad0 := rfl
    rw [this, bestLoss_ℓbad0]
  have hc : cumLoss (shift ℓbad0 L) m 1 = 0 := by
    have : shift ℓbad0 L = ℓbad0 := rfl
    rw [this, cumLoss_ℓbad0_one]
  rw [cumLoss_ℓbad0_zero, bestLoss_ℓbad0, hb, hc]; ring

/-- Negative control: with `L ≥ 1` the restarted machine does have positive regret. -/
example (L m : ℕ) (hL : 1 ≤ L) : regret (zeroThenOne L) ℓbad0 (L + m) ≠ 0 := by
  rw [zeroThenOne_regret]; exact_mod_cast (show L ≠ 0 by omega)

/-- `L = 0`: `seq A B 0` behaves as `B` from round `0`. -/
example {n : ℕ} (A B : Machine n) (ℓ : LossSeq n) (t : ℕ) :
    (seq A B 0).expLoss ℓ t = B.expLoss ℓ t := by
  have h := expLoss_seq_ge A B 0 ℓ t
  have hs : shift ℓ 0 = ℓ := rfl
  rw [hs] at h
  simpa using h

/-- The anytime theorem at `n = 2`, `T = 100`: one bound for every prefix `m ≤ 100`. -/
example (ℓ : LossSeq 2) (m : ℕ) (hm : m ≤ 100) :
    regret (anytimeExp3 2 100) ℓ m ≤ (2 + Real.sqrt 2) * dblC 2 * Real.sqrt m :=
  anytimeExp3_regret_le 100 ℓ m hm

/-- At `m = 0` the bound is `0`, and it is attained. -/
example (ℓ : LossSeq 2) : regret (anytimeExp3 2 100) ℓ 0 = 0 := regret_zero _ ℓ

/-- The anytime machine is homogeneous (no free clock). -/
example : (anytimeExp3 2 100).IsHomogeneous := anytimeExp3_isHomogeneous 100

/-- The constant is explicit and of order `√(n log n)`. -/
example : dblC 2 = 3 / 2 * Real.sqrt (2 * ((1 + Real.log 2) * (2 * 2 + 1))) + 1 / 2 := by
  simp [dblC]

end Pool.P0069
