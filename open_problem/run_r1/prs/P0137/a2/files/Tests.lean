import Pool.P0137.CostB
import Pool.P0135.Tests

/-!
# Tests for P0137

* `sqrt_J`, `card_J`: the cost assembly and the finest short count instantiated on P0135's instance `hyp_J`
  (a level-0 copy (b′)-ended at round 3, a free copy covered at 4, a level-1 copy covered at 4). These are
  instantiations only (the hypotheses are satisfiable). The bound holds here with a large margin and would hold
  without the last term `K_{R-1}·√(B (R-1))`. No test shows that any `K`-term is necessary.
* Negative control `not_chain_same_stop`: two records with the same stop cannot form a chain, which is what
  `chainB_stop_unique` (hence the finest count) relies on.
-/

namespace Pool.P0137.Tests

open Pool.P0135 Pool.P0137 Pool.P0135.Tests

theorem sqrt_J :
    (((theWalkB 2 8 BI tJ gI).filter counted).map fun x => Real.sqrt (len x)).sum ≤
      8 / Real.sqrt (BI 0) +
        ∑ j ∈ Finset.Ico 1 2, (BI (j - 1) : ℝ) * KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (j - 1) / Real.sqrt (BI j) +
        KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (2 - 1) * Real.sqrt (BI (2 - 1)) := by
  exact_mod_cast sum_sqrtB_le hyp_J

theorem card_J :
    ((theWalkB 2 8 BI tJ gI).filter fun x => counted x && decide (len x < BI (2 - 1))).length ≤
      nBadB 8 BI tJ (2 - 1) + (theWalkB 2 8 BI tJ gI).countP (bevLe (2 - 1)) :=
  card_shortB_finest hyp_J (theWalkB_spec hyp_J).1 (theWalkB_spec hyp_J).2.1

/-- Negative control: records `[0, 4)` and `[2, 4)` share their stop and are not a chain. -/
theorem not_chain_same_stop :
    ¬ ChainB 8 0 [⟨0, 4, 0, false, .cov 4⟩, ⟨2, 4, 1, false, .cov 4⟩] := by
  intro h
  have := chainB_stop_unique _ _ h 4
  simp at this

end Pool.P0137.Tests
