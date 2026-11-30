import Pool.P0179.Round

/-!
# Tests for P0179

On `Fin 2` with `b = 0` and `N = 3`:
* `cnt_exact`: `p = (1/3, 2/3)` is already on the grid, and the rounding keeps it (`cnt = (1, 2)`).
* `cnt_moves` (negative control): `p = (1/2, 1/2)` is not on the grid. The non-`b` mass is rounded down to `1/3`,
  and `b` receives `2/3 ≠ 1/2`.
-/

namespace Pool.P0179.Tests

open Pool.P0179

noncomputable def pA : Fin 2 → ℝ := fun i => if i = 0 then 1 / 3 else 2 / 3
noncomputable def pB : Fin 2 → ℝ := fun _ => 1 / 2

theorem cnt_exact : cnt 3 0 pA 1 = 2 ∧ cnt 3 0 pA 0 = 1 := by
  have h1 : ⌊pA 1 * (3 : ℕ)⌋₊ = 2 := by
    simp only [pA, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    norm_num
  refine ⟨?_, ?_⟩
  · unfold cnt; rw [if_neg (by decide)]; exact h1
  simp only [cnt, ite_true]
  have : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  rw [this, Finset.sum_singleton, h1]

theorem cnt_moves : pt 3 0 pB 0 = 2 / 3 ∧ pt 3 0 pB 0 ≠ pB 0 := by
  have h1 : ⌊pB 1 * (3 : ℕ)⌋₊ = 1 := by
    simp only [pB]; norm_num [Nat.floor_eq_iff]
  have hc : cnt 3 0 pB 0 = 2 := by
    simp only [cnt, ite_true]
    have : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [this, Finset.sum_singleton, h1]
  have : pt 3 0 pB 0 = 2 / 3 := by
    simp only [pt, hc]; norm_num
  refine ⟨this, ?_⟩
  rw [this]; simp [pB]; norm_num

/-- Support count: for `p = (1, 0, 0)` on `Fin 3` only one element is charged by the support versions
(`played_loss_le_supp`, `ix_bias_le_scaled`, `second_moment_le_scaled`), against `|α| = 3` in the full versions. -/
noncomputable def pC : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0

theorem supp_card : (Finset.univ.filter fun i => pC i ≠ 0).card = 1 := by
  have : (Finset.univ.filter fun i => pC i ≠ 0) = {0} := by
    ext i; fin_cases i <;> simp [pC]
  rw [this, Finset.card_singleton]

end Pool.P0179.Tests
