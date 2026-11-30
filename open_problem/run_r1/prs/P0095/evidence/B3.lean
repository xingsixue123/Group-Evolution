-- evidence: other Ev.occ_differ
import Pool.P0095.FOProc
import Pool.P0070.Relabel

open Pool.P0095

/-- With more members than slots (s = 1, members {0,1}, copy c = 0), the copy-last rule and the entry-order rule
show DIFFERENT occupants: entry order observes 0, copy-last observes 1. So the two occupancies are not
`Pool.P0070.Compat` and P0070's slot coupling does not apply without a cap |members| ≤ s. -/
theorem Ev.occ_differ :
    occSort 1 (Finset.range 2) 0 = some 0 ∧ occLast 1 (0 : ℕ) (Finset.range 2) 0 = some 1 ∧
      ¬ Pool.P0070.Compat (occLast 1 (0 : ℕ) (Finset.range 2)) (occSort 1 (Finset.range 2)) := by
  have h1 : occSort 1 (Finset.range 2) 0 = some 0 := by
    unfold occSort; rw [Finset.sort_range]; simp
  have h2 : occLast 1 (0 : ℕ) (Finset.range 2) 0 = some 1 := by
    unfold occLast
    have he : (Finset.range 2).erase 0 = {1} := by decide
    rw [he, Finset.sort_singleton]; simp
  refine ⟨h1, h2, fun h => ?_⟩
  obtain ⟨y, hy⟩ := (h.same 0).2 ⟨0, h1⟩
  have : y = 0 := Subsingleton.elim _ _
  subst this
  rw [h2] at hy
  exact absurd (Option.some.inj hy) (by decide)
