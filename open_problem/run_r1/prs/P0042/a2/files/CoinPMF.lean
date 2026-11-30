import Pool.P0042.MultiRound

/-!
# Bridge: the coin model as a PMF (what a machine's kernel draws)
-/

open Finset Real Pool.P0034

namespace Pool.P0042

variable {X : Type*} [Fintype X] [DecidableEq X] {p : ℝ}

/-- The law of one round of independent Bernoulli(`p`) coins, as a PMF. -/
noncomputable def coinPMF (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (X → Bool) :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (wt p ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => wt_nonneg hp0 hp1 ω), sum_wt]; simp)

theorem coinPMF_toReal (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : X → Bool) :
    (coinPMF hp0 hp1 ω).toReal = wt p ω := by
  simp [coinPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (wt_nonneg hp0 hp1 ω)]

/-- Expectations under `coinPMF` are `prob` of events. -/
theorem sum_coinPMF_ind (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : (X → Bool) → Prop) :
    ∑ ω, (coinPMF hp0 hp1 ω).toReal * ind A ω = prob p A := by
  simp only [coinPMF_toReal, prob]

/-- The law of `K` rounds of independent coins, as a PMF. -/
noncomputable def coinPMFK (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) : PMF (Fin K → X → Bool) :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (wtK p K ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => wtK_nonneg hp0 hp1 K ω), sum_wtK]; simp)

theorem coinPMFK_toReal (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) (ω : Fin K → X → Bool) :
    (coinPMFK hp0 hp1 K ω).toReal = wtK p K ω := by
  simp [coinPMFK, PMF.ofFintype_apply, ENNReal.toReal_ofReal (wtK_nonneg hp0 hp1 K ω)]

theorem sum_coinPMFK_ind (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) (A : (Fin K → X → Bool) → Prop) :
    ∑ ω, (coinPMFK hp0 hp1 K ω).toReal * indK A ω = probK p K A := by
  simp only [coinPMFK_toReal, probK]

/-- The pushforward of the `K`-round coin law through a deterministic procedure gives, for any
event on the output, exactly `probK` of the pulled-back event. -/
theorem map_coinPMFK_event {Y : Type*} [Fintype Y] (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ)
    (f : (Fin K → X → Bool) → Y) (B : Y → Prop) [DecidablePred B] :
    ∑ y, ((PMF.map f (coinPMFK hp0 hp1 K)) y).toReal * (if B y then 1 else 0) =
      probK p K (fun ω => B (f ω)) := by
  classical
  rw [← sum_coinPMFK_ind hp0 hp1 K]
  have hmap : ∀ y, ((PMF.map f (coinPMFK hp0 hp1 K)) y).toReal =
      ∑ ω, (coinPMFK hp0 hp1 K ω).toReal * (if y = f ω then 1 else 0) := by
    intro y
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    · intro ω _; split_ifs <;> simp [PMF.apply_ne_top]
  simp only [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (f ω)]
  · by_cases h : B (f ω)
    · rw [indK_pos (A := fun ω => B (f ω)) h]; simp [h]
    · rw [indK_neg (A := fun ω => B (f ω)) h]; simp [h]
  · intro y _ hy; simp [hy]
  · simp

end Pool.P0042
