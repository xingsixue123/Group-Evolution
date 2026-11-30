import Pool.P0212.Learner
import Pool.P0194.Tests

namespace Pool.P0212.Tests

open Pool.P0212 Pool.P0089

/-- With no active copy, the meta-arm gets all the learner's mass (positive control of `pmarg_sum`). -/
theorem pmarg_meta_only (η : ℝ) : pmarg η 0 (s0A : AState (Fin 1)) ∅ none = 1 := by
  have h := pmarg_sum η 0 (s0A : AState (Fin 1)) ∅ (by simp [s0A])
  rw [Fintype.sum_option] at h
  have h0 : ∀ x : Fin 1, pmarg η 0 (s0A : AState (Fin 1)) ∅ (some x) = 0 :=
    fun x => pmarg_eq_zero η 0 _ ∅ (Finset.notMem_empty x)
  simp only [h0, Finset.sum_const_zero, add_zero] at h
  exact h

/-- Negative control: an inactive copy is never drawn. -/
theorem draw_inactive (η : ℝ) (N : ℕ) (d : Fin N) (x : Fin 1) :
    drawA η 0 N (s0A : AState (Fin 1)) ∅ d ≠ some x :=
  fun h => Finset.notMem_empty x (drawA_mem η 0 N _ ∅ d x h)

/-- Negative control: the IX estimate of an expert that was not drawn is 0. -/
theorem ix_not_drawn (η γ wE : ℝ) (N G : ℕ) (bit : Bool) :
    ixA η 0 N G γ wE (s0A : AState (Fin 1)) ∅ none bit (some 0) = 0 := by
  simp [ixA]

/-- Unit test of the reindexing: flags at rounds 1 and 3 occupy learner times 0 and 1. -/
theorem reindex_unit :
    ∑ u ∈ Finset.Ico 0 4, (if (fun v : ℕ => decide (v = 1 ∨ v = 3)) u = true then
      ((cntF (fun v : ℕ => decide (v = 1 ∨ v = 3)) u : ℕ) : ℝ) + 1 else 0) = 3 := by
  rw [sum_flag_reindex _ (fun t => (t : ℝ) + 1) 4 (by norm_num)]
  have h0 : cntF (fun v : ℕ => decide (v = 1 ∨ v = 3)) 0 = 0 := rfl
  have h4 : cntF (fun v : ℕ => decide (v = 1 ∨ v = 3)) 4 = 2 := by decide
  rw [h0, h4]
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

end Pool.P0212.Tests

namespace Pool.P0212.Tests

open Pool.P0212 Pool.P0194 Pool.P0194.Tests

/-- Joint satisfiability of `learner_hyp` (meta-arm, one round, `L = 0`) on P0194's test instance with the concrete
ALG. -/
example (ℓ : Pool.P0001.LossSeq 2) (ω : ℕ → RC (withAlg par 1 0 1 1 1 (1 / 4) (fun _ _ => 0))) (φ) :
    ∑ u ∈ Finset.Ico 0 1, AR par 1 0 1 1 1 (1 / 4) (fun _ _ => 0) ℓ ω (fun _ => true) φ 1 u ≤
      ∑ u ∈ Finset.Ico 0 1, cuR par 1 0 1 1 1 (1 / 4) (fun _ _ => 0) ℓ ω (fun _ => true) φ 1 u none +
        (2 * 0 + 1) * (Real.log (Fintype.card (Pool.P0089.Spec (Option (Fin 1)) 0)) + 2 * 0 *
          (SF par 1 0 1 1 1 (1 / 4) (fun _ _ => 0) ℓ ω (fun _ => true) φ 1).k) / 1 +
        1 / 2 * ∑ u ∈ Finset.Ico 0 1, VR par 1 0 1 1 1 (1 / 4) (fun _ _ => 0) ℓ ω (fun _ => true) φ 1 u := by
  have := learner_hyp par 1 0 1 1 1 (1 / 4) (fun _ _ => 0) ℓ ω (fun _ => true) φ 1 one_pos le_rfl (by simp) one_pos
    (by norm_num) (by norm_num) none 0 1 zero_le_one le_rfl (fun _ _ _ _ => rfl)
  simpa using this

end Pool.P0212.Tests
