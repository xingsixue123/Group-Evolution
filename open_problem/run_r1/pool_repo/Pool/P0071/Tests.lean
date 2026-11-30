import Pool.P0071.Regret

/-! Satisfiability of the hypotheses of `Pool.P0071.expected_bound`.

* The first example is degenerate (all losses 0, the zero learner): it shows only that the hypotheses can be met
  jointly, not that the bound is informative.
* The second example has two arms with copy-dependent losses (arm 0 = the comparator loses 0 per epoch, arm 1
  loses 1 per epoch), so covers between copies are non-trivial; the learner is the comparator's loss. It is still
  only a satisfiability check: no statement here evaluates the pool dynamics or shows that the right-hand side is
  below the trivial `NE·Bep`. -/

open Finset Pool.P0061 Pool.P0071

namespace Pool.P0071.Tests

example : True := by
  have _h := expected_bound (n := 1) (NE := 2) (L := 1) (K := 1) (1 : ℝ) 1 (fun _ _ => (0 : ℝ)) (0 : Fin 1)
    (fun _ => 0) (fun _ _ => 0) 0 1 3 (by norm_num) le_rfl (by norm_num) (fun _ _ => rfl)
    (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ => by norm_num) (fun _ _ => by norm_num)
  trivial

example : True := by
  have _h := expected_bound (n := 2) (NE := 2) (L := 1) (K := 1) (1 : ℝ) 1
    (fun _ c => ((c.val % 2 : ℕ) : ℝ)) (0 : Fin 2)
    (fun _ => 0) (fun _ _ => 0) 0 1 3 (by norm_num) le_rfl (by norm_num)
    (fun _ a => by simp [cp])
    (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ => by positivity) (fun _ _ => by norm_num)
  trivial

end Pool.P0071.Tests
