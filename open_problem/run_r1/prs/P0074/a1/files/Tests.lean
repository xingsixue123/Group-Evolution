import Pool.P0074.Cert

/-!
# Tests for the thread certificates

* `learner_hyp_satisfiable` (positive control): the interval hypothesis on the learner holds for the
  learner that never loses (`A = 0`) against nonnegative losses with `α, β ≥ 0`, so the hypotheses of
  `thread_cert_interval` / `evict_cert_interval` are satisfiable.
-/

namespace Pool.P0074.Tests

open Pool.P0065 Pool.P0074

lemma learner_hyp_satisfiable {ι : Type*} (cu : ℕ → ι → ℝ) (hcu : ∀ u f, 0 ≤ cu u f) (α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (P : ι → ℕ → Prop) :
    ∀ f s s', s ≤ s' → (∀ u, s ≤ u → u < s' → P f u) →
      ∑ u ∈ Finset.Ico s s', (0 : ℝ) ≤ ∑ u ∈ Finset.Ico s s', cu u f + α + β * ((s' - s : ℕ) : ℝ) := by
  intro f s s' _ _
  simp only [Finset.sum_const_zero]
  have := Finset.sum_nonneg (s := Finset.Ico s s') (fun u _ => hcu u f)
  positivity

end Pool.P0074.Tests
