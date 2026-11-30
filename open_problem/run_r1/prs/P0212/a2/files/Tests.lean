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

namespace Pool.P0212.Tests

open Pool.P0212 Pool.P0194 Pool.P0194.Tests

/-- The concrete-ALG instance of the copy tests: `η = 1`, `L = 1` (horizon up to `2`), `N = G = 1`, `γ = 1`,
`wE = 1/4` (= `par.wE`), no perturbation. -/
noncomputable abbrev parA : ParD 2 (Fin 1) := withAlg par 1 1 1 1 1 (1 / 4) (fun _ _ => 0)

/-- Copy `0` (sampled) is ACTIVE at round 0 of the run with the concrete ALG. -/
theorem active0 (ℓ : Pool.P0001.LossSeq 2) (ω : ℕ → RC parA) (φ : ℕ → ℕ → ℕ → Fin parA.K → Fin 1 → Bool) :
    (0 : Fin 1) ∈ active parA ℓ ω (fun _ => true) φ 0 := by
  simp [active, sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit,
    Pool.P0065.newAtT, Pool.P0095.members, withAlg]

/-- **Copy expert, `L = 1`, horizon 2, interval containing a non-exploitation round.** Round 0 is an exploitation
round (copy 0 active), round 1 a BASE round. `learner_hyp` applies to the COPY expert `some 0` on `[0, 2)`: the
presence hypothesis is discharged by `active0` at the exploitation round, and the BASE round is skipped by the
reindexing. -/
example (ℓ : Pool.P0001.LossSeq 2) (ω : ℕ → RC parA) (φ : ℕ → ℕ → ℕ → Fin parA.K → Fin 1 → Bool)
    (h0 : (ω 0).1 = some none) (h1 : (ω 1).1 = none) :=
  learner_hyp par 1 1 1 1 1 (1 / 4) (fun _ _ => 0) ℓ ω (fun _ => true) φ 2 one_pos le_rfl (by simp) one_pos
    (by norm_num) (by norm_num) (some 0) 0 2 (by norm_num) le_rfl (fun u _ hu hg => by
      interval_cases u
      · simpa [presOf] using active0 ℓ ω φ
      · simp [gE, h1, isE] at hg)

/-- **Exploitation update (copy expert).** At the exploitation round 0, the real-time IX data of the copy are the IX
estimate of round 0's actual draw (`cuR_eq`), exercised on the copy `some 0`. -/
example (ℓ : Pool.P0001.LossSeq 2) (ω : ℕ → RC parA) (φ : ℕ → ℕ → ℕ → Fin parA.K → Fin 1 → Bool)
    (h0 : (ω 0).1 = some none) :=
  cuR_eq par 1 1 1 1 1 (1 / 4) (fun _ _ => 0) ℓ ω (fun _ => true) φ 2 (u := 0) (by norm_num)
    (by simp [gE, h0, isE]) (some 0)

/-- The BASE round 1 is not an exploitation round, so the real-time learner data vanish there (the reindexing skips
it). -/
theorem AR_base_round (ℓ : Pool.P0001.LossSeq 2) (ω : ℕ → RC parA) (φ : ℕ → ℕ → ℕ → Fin parA.K → Fin 1 → Bool)
    (h1 : (ω 1).1 = none) :
    AR par 1 1 1 1 1 (1 / 4) (fun _ _ => 0) ℓ ω (fun _ => true) φ 2 1 = 0 ∧
      cuR par 1 1 1 1 1 (1 / 4) (fun _ _ => 0) ℓ ω (fun _ => true) φ 2 1 (some 0) = 0 := by
  simp [AR, cuR, gE, h1, isE]

end Pool.P0212.Tests
