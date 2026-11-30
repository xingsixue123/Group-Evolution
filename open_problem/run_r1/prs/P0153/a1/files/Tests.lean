import Pool.P0153.CountB
import Pool.P0135.Tests

/-!
# Tests for P0153

Instantiations on P0135's satisfiable instance `hyp_J` (two levels, `B 0 = 4`, `B 1 = 2`, `T = 8`, one (b′)-end):
the record count, its ratio form (`r = 2`), and the affine cost bound. They show the hypotheses are satisfiable;
they do not show tightness.
-/

namespace Pool.P0153.Tests

open Pool.P0135 Pool.P0137 Pool.P0153 Pool.P0135.Tests

theorem card_J :
    (((theWalkB 2 8 BI tJ gI).filter counted).length : ℝ) ≤
      8 / (BI 0 : ℝ) +
        ∑ j ∈ Finset.Ico 1 2, (BI (j - 1) : ℝ) * KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (j - 1) / (BI j : ℝ) +
        KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (2 - 1) := by
  exact_mod_cast card_countedB_le hyp_J

theorem card_ratio_J :
    (((theWalkB 2 8 BI tJ gI).filter counted).length : ℝ) ≤
      8 / (BI 0 : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 2, (KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (j - 1) : ℝ) +
        KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (2 - 1) := by
  have := card_countedB_le_ratio hyp_J (r := 2) (fun j h1 h2 => by
    have : j = 1 := by omega
    subst this; norm_num [BI])
  exact_mod_cast this

theorem affine_J :
    (((theWalkB 2 8 BI tJ gI).filter counted).map fun x => 3 * Real.sqrt (len x) + 5).sum ≤
      3 * (8 / Real.sqrt (BI 0) +
        ∑ j ∈ Finset.Ico 1 2, (BI (j - 1) : ℝ) * KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (j - 1) / Real.sqrt (BI j) +
        KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (2 - 1) * Real.sqrt (BI (2 - 1))) +
      5 * (8 / (BI 0 : ℝ) +
        ∑ j ∈ Finset.Ico 1 2, (BI (j - 1) : ℝ) * KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (j - 1) / (BI j : ℝ) +
        KB 8 BI tJ (theWalkB 2 8 BI tJ gI) (2 - 1)) := by
  exact_mod_cast sum_affineB_le hyp_J (by norm_num) (by norm_num)

end Pool.P0153.Tests
