import Pool.P0001.Targets

/-!
# Statement: a kernel-checked sublinear rate for single-query polylog-memory machines (regime `n⁵ ≤ T`)

`QuarterRate`: a family of homogeneous single-query P0001 machines with polylogarithmic memory (P0001's
`MemoryBound`) whose regret, for all `1 ≤ n ≤ T` and every oblivious loss sequence, is at most
`C' n^{1/4} T^{3/4} (log (n T))^{k'}` when `n⁵ ≤ T`, and at most the trivial `T` otherwise (P0001's `RegretBound`).
The theorem `Pool.P0093.quarterRate : QuarterRate` is in `Proof.lean`.
-/

namespace Pool.P0093

open Pool.P0001

/-- Homogeneous single-query machines with polylogarithmic memory and regret
`C' n^{1/4} T^{3/4} (log (n T))^{k'}` when `n⁵ ≤ T` (and `T` otherwise), for all `1 ≤ n ≤ T`. -/
def QuarterRate : Prop :=
  ∃ F : Family, (∀ n T hn, (F n T hn).IsHomogeneous) ∧ (∃ (C : ℝ) (k : ℕ), MemoryBound F C k) ∧
    ∃ (C' : ℝ) (k' : ℕ), RegretBound F fun n T =>
      if n ^ 5 ≤ T then C' * ((n : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4)) * Real.log (n * T) ^ k'
      else (T : ℝ)

end Pool.P0093
