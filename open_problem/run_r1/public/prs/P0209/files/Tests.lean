import Pool.P0209.ProbeD
import Pool.P0194.Tests

open Finset Pool.P0001 Pool.P0194 Pool.P0209

/-!
# Tests for P0209

* `r3`, `g3`: rate `0, 1, 1` (a jump into a coarser thread after round 0) and gaps `−1, 1, 1` (the member was ahead
  of BASE before the jump). `lhs3`: the rated cost is `2`. `inst3`: `member_rate_le` with checks every round and
  `M = 0` gives `1·(0+1) + credit 1 = 2`, attained.
* Negative control `credit_needed3`: the cost `2` exceeds the final-rate term `1`, so the credit term cannot be
  dropped.
* `rate_par`: on P0194's test instance, the member's total rate at round 0 is its slot weight `1/2`.
* `total_T1`: the headline `probe_totalD_le` instantiated on P0194's instance at `T = 1` (window `[0,1)`, `M = 0`):
  the probing term is `≤ 1/2·(0 + 1) = 1/2` (non-vacuity of the hypotheses at the process level).
* `total_T2_retire`: a nontrivial window: at `T = 2`, if round 0 is a slot round, rule (b″) retires the copy at
  round 1 (P0194's `retire_fires`), so its rate vanishes at round 1 (`rate_retired`) and `hout` holds with the window
  `[0, 1) ⊊ [0, 2)`; the probing term over two rounds is `≤ 1/2`.
-/

namespace Pool.P0209.Tests

/-- Rate `0, 1, 1` (a jump into a coarser thread after round 0), gaps `−1, 1, 1` (ahead of BASE before the jump). -/
noncomputable def r3 : ℕ → ℝ := fun t => if t = 0 then 0 else 1
noncomputable def g3 : ℕ → ℝ := fun t => if t = 0 then -1 else 1

theorem lhs3 : ∑ t ∈ Ico 0 3, r3 t * g3 t = 2 := by
  simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, r3, g3]; norm_num

/-- `member_rate_le` instantiated (checks every round, `M = 0`): the bound is `1·(0 + 1) + credit 1 = 2`, attained. -/
theorem inst3 : ∑ t ∈ Ico 0 3, r3 t * g3 t ≤
    r3 (3 - 1) * (0 + 1) + ∑ t ∈ Ico (0 + 1) 3, (r3 t - r3 (t - 1)) * max 0 (-Pool.P0154.isum g3 0 t) := by
  have := member_rate_le r3 g3 (fun t => by unfold g3; split_ifs <;> norm_num) 0 3 1 (by norm_num) (by norm_num) 0
    le_rfl (fun t => by unfold r3; split_ifs <;> norm_num)
    (fun t h1 h2 => by unfold r3; rw [if_neg (show ¬ t = 0 by omega)]; split_ifs <;> norm_num)
    (fun m hm1 hm2 _ => by
      interval_cases m <;> simp [Pool.P0154.isum, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, g3])
  simpa using this

/-- Negative control: the credit term cannot be dropped: the cost `2` exceeds the final-rate term `r(b−1)·(M + Bmin) = 1`. -/
theorem credit_needed3 : ¬ (∑ t ∈ Ico 0 3, r3 t * g3 t ≤ r3 (3 - 1) * (0 + 1)) := by
  rw [lhs3]; simp [r3]

/-- On P0194's test instance, at a slot round the member's total rate is the slot weight `1/2`. -/
theorem rate_par (ℓ : LossSeq 2) (ω : ℕ → RC Pool.P0194.Tests.par)
    (φ : ℕ → ℕ → ℕ → Fin Pool.P0194.Tests.par.K → Fin 1 → Bool) :
    rateD Pool.P0194.Tests.par ℓ (fun _ => true) φ ω 0 0 = 1 / 2 := by
  have hm := Pool.P0194.Tests.mem0 ℓ ω φ
  have haux : (pool Pool.P0194.Tests.par ℓ ω (fun _ => true) φ 0).aux = ∅ := rfl
  have hb : (0 : Fin 1) ∈ Pool.P0176.blockMem 1 (sp Pool.P0194.Tests.par ℓ ω (fun _ => true) φ 0) 0 := by
    simp only [Pool.P0095.members] at hm
    simpa [Pool.P0176.blockMem] using hm
  unfold rateD occAtS
  simp only [Pool.P0194.Tests.par] at hb ⊢
  simp [hb, haux]

/-- `probe_totalD_le` on P0194's instance at `T = 1`: window `[0,1)`, `M = 0`, bound `rate·(0+1) = 1/2`. -/
theorem total_T1 (ℓ : LossSeq 2) (ω : ℕ → RC Pool.P0194.Tests.par)
    (φ : ℕ → ℕ → ℕ → Fin Pool.P0194.Tests.par.K → Fin 1 → Bool) :
    ∑ u ∈ range 1, ∑ s : (Σ j : Fin Pool.P0194.Tests.par.D, Fin (Pool.P0194.Tests.par.sl j)),
        Pool.P0194.Tests.par.xr s.1 * (slotVal Pool.P0194.Tests.par ℓ (fun _ => true) φ ω u s -
          bPol Pool.P0194.Tests.par ℓ ω u) ≤ 1 / 2 := by
  have h := probe_totalD_le Pool.P0194.Tests.par ℓ (fun _ => true) φ ω 1 (fun _ => 1) (fun _ => 0)
    (by norm_num) (fun _ _ => le_rfl) (fun _ _ => by simp) (fun _ _ => le_rfl) (fun _ => by norm_num)
    (fun x u hu h' => by simp only [Pool.P0194.Tests.par] at h'; omega)
    (fun x _ t h1 h2 => by omega) (fun x _ m h1 h2 _ => by simp only [Pool.P0194.Tests.par] at h1; omega)
  refine h.trans (le_of_eq ?_)
  have hf : Finset.univ.filter (fun x : Fin 1 => Pool.P0194.Tests.par.E x < 1) = {0} := by decide
  rw [hf, Finset.sum_singleton]
  simp only [Nat.sub_self, rate_par ℓ ω φ]
  simp

/-- After a slot round 0, the retired copy has rate `0` at round 1. -/
theorem rate_retired (ℓ : LossSeq 2) (ω : ℕ → RC Pool.P0194.Tests.par)
    (φ : ℕ → ℕ → ℕ → Fin Pool.P0194.Tests.par.K → Fin 1 → Bool) (h0 : (ω 0).1 = some (some ⟨0, 0⟩)) :
    rateD Pool.P0194.Tests.par ℓ (fun _ => true) φ ω 1 0 = 0 := by
  have hr := Pool.P0194.Tests.retire_fires ℓ ω φ h0
  unfold rateD occAtS
  refine Finset.sum_eq_zero fun s _ => ?_
  split
  · rename_i x hx
    have hx0 : x = 0 := Subsingleton.elim _ _
    subst hx0
    simp [hr]
  · simp

/-- **A nontrivial window.** At `T = 2`, after a slot round 0 the copy is retired at round 1, so `hout` holds with
the window `[0, 1)` strictly inside `[0, 2)`; the probing term over two rounds is `≤ 1/2`. -/
theorem total_T2_retire (ℓ : LossSeq 2) (ω : ℕ → RC Pool.P0194.Tests.par)
    (φ : ℕ → ℕ → ℕ → Fin Pool.P0194.Tests.par.K → Fin 1 → Bool) (h0 : (ω 0).1 = some (some ⟨0, 0⟩)) :
    ∑ u ∈ range 2, ∑ s : (Σ j : Fin Pool.P0194.Tests.par.D, Fin (Pool.P0194.Tests.par.sl j)),
        Pool.P0194.Tests.par.xr s.1 * (slotVal Pool.P0194.Tests.par ℓ (fun _ => true) φ ω u s -
          bPol Pool.P0194.Tests.par ℓ ω u) ≤ 1 / 2 := by
  have h := probe_totalD_le Pool.P0194.Tests.par ℓ (fun _ => true) φ ω 2 (fun _ => 1) (fun _ => 0)
    (by norm_num) (fun _ _ => le_rfl) (fun _ _ => by simp) (fun _ _ => by norm_num) (fun _ => by norm_num)
    (fun x u hu h' => by
      have hx : x = 0 := Subsingleton.elim _ _
      subst hx
      rcases h' with h' | h'
      · simp at h'
      · have : u = 1 := by omega
        subst this; exact rate_retired ℓ ω φ h0)
    (fun x _ t h1 h2 => by simp at h1 h2; omega) (fun x _ m h1 h2 _ => by simp at h1 h2; omega)
  refine h.trans (le_of_eq ?_)
  have hf : Finset.univ.filter (fun x : Fin 1 => Pool.P0194.Tests.par.E x < 2) = {0} := by decide
  rw [hf, Finset.sum_singleton]
  simp only [Nat.sub_self, rate_par ℓ ω φ]
  simp

end Pool.P0209.Tests
