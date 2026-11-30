import Pool.P0116.Regret
import Pool.P0113.Tests

/-!
# Tests for the coin-law bridge and the regret assembly

On P0104's instance `prmEx` (copy type `Fin 4`, copy `c` enters at unit `c / 2`), horizon `NE = 4`:

* `σT_sample`, `σT_filter` (computed): the sampling bit of unit `1` of copy `0` is the day-`1` coin's sampling
  coordinate of copy `0`; the filter bit of the merge ending unit `2` (thread `1`, level `0`, iteration `0`, copy
  `3`) is a day-`3` coin coordinate.
* `sum_expLoss_instance` (positive control): every hypothesis of `sum_expLoss_le` holds on this instance.
* `Aid_nonneg_le_one`: the ideal learner's loss lies in `[0, 1]`.
-/

namespace Pool.P0116.Tests

open Pool.P0104 Pool.P0104.Tests Pool.P0113 Pool.P0113.Tests Pool.P0116

attribute [local instance] Pool.P0082.coinFintype

lemma σT_sample : σT prmEx 4 (Sum.inl 1, 0) = (1, Sum.inr 0) := rfl

lemma σT_filter :
    σT prmEx 4 (Sum.inr (2, ⟨1, by decide⟩, 0, ⟨0, by decide⟩), 3) =
      (3, Sum.inl (⟨1, by decide⟩, 0, ⟨0, by decide⟩, 3)) := rfl

lemma hEN_example : ∀ c : Fin 4, prmEx.E c < 4 := by decide

lemma sum_expLoss_instance (ℓs : Pool.P0001.LossSeq 2) :
    ∑ t ∈ Finset.range (4 + 1),
        (mach prmEx (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num)).toQ.expLoss ℓs t ≤
      1 + ∑ ω' : Arr prmEx 4 → Bool, Pool.P0048.wtv (Pool.P0091.pC (1 / 2) (1 / 4)) ω' *
        (∑ a ∈ Finset.range 4, Aid prmEx 4 ℓs ω' a +
          (4 : ℕ) * (@ite ℝ (BadA prmEx 4 ℓs ω') (Classical.propDecidable _) 1 0)) :=
  sum_expLoss_le hyp_example hEN_example _ _ ℓs

lemma Aid_nonneg_le_one (ℓs : Pool.P0001.LossSeq 2) (ω' : Arr prmEx 4 → Bool) (a : ℕ) :
    0 ≤ Aid prmEx 4 ℓs ω' a ∧ Aid prmEx 4 ℓs ω' a ≤ 1 :=
  ⟨Aid_nonneg ℓs ω' a, Aid_le_one ℓs ω' a⟩

end Pool.P0116.Tests
