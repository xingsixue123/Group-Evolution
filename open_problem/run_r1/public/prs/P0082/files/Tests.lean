import Pool.P0082.Count

/-!
# Tests for the thread counting

* `piS_half_ge` (positive control for `count_bad`'s probability hypothesis): with fair coins every
  opportunity has probability at least `(1/2)^N`, `N` the number of coins, so `hpi` is satisfiable with
  `π = (1/2)^N > 0`.
-/

namespace Pool.P0082.Tests

open Pool.P0065 Pool.P0082 Pool.P0048

lemma piS_half_ge {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) (v : κ → Bool) :
    ((1 : ℝ) / 2) ^ Fintype.card κ ≤ piS (fun _ => (1 : ℝ) / 2) S v := by
  unfold piS
  have h : ∀ x ∈ S, cw (1 / 2) (v x) = (1 : ℝ) / 2 := by
    intro x _; cases v x <;> norm_num [cw]
  rw [Finset.prod_congr rfl h, Finset.prod_const]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.card_le_univ S)

end Pool.P0082.Tests
