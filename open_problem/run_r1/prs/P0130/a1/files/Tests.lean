import Pool.P0130.MultiRate
import Pool.P0054.Tests

namespace Pool.P0130.Tests

open Pool.P0130 Pool.P0054 Pool.P0054.Tests

/-- Positive control: on P0054's two-specialist instance (specialist `i` awake exactly at round `i`),
losses in `[0, 1]`, both specialists at the level-0 rate, every hypothesis of `mr_interval_sqrt` holds. -/
example (c : ℕ → Fin 2 → ℝ) (hc : ∀ t i, 0 ≤ c t i ∧ c t i ≤ 1) :
    ∑ t ∈ Finset.Ico 0 2, (mrAlg (fun _ => 1) (fun _ => lvRate 1 (Real.log 2) 0) awx c t -
        c t (if t = 0 then 0 else 1)) ≤
      (2 * 1 + 1) * (3 * 1 * (Real.sqrt (Real.log 2 * (2 - 0 : ℕ)) + Real.log 2)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdec : dec 1 0 2 = [(0, 0), (1, 0)] := by rfl
  refine (mr_interval_sqrt (q := fun _ : Fin 2 => (1 : ℝ)) (η := fun _ => lvRate 1 (Real.log 2) 0)
    (aw := awx) (c := c) (M := 1) (fun _ => one_pos) (fun _ => lvRate_pos one_pos hl2 0) hc
    (fun _ => lvRate_mul_le one_pos 0) one_pos 2 1 0 2 (by norm_num) (by norm_num) le_rfl specx
    (fun t => c t (if t = 0 then 0 else 1)) haw_x
    (by
      intro p hp t h1 h2
      rw [hdec] at hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · simp at h1 h2; subst_vars; simp [specx]
      · simp at h1 h2; have : t = 1 := by omega
        subst this; simp [specx])
    hl2 (by intro p _; norm_num)
    (by
      intro p hp
      rw [hdec] at hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl <;> rfl)).trans (le_of_eq ?_)
  push_cast; ring

/-- The learner's loss is the `η w`-weighted average: two awake specialists with losses `1` and `0`,
rates `1/4` and `1/2`, uniform prior: `alg_0 = (1/4·1)/(1/4 + 1/2) = 1/3`. -/
example : mrAlg (fun _ : Fin 2 => (1 : ℝ)) (fun i => if i = 0 then 1 / 4 else 1 / 2) (fun _ _ => true)
    (fun _ i => if i = 0 then 1 else 0) 0 = 1 / 3 := by
  simp [mrAlg, num, den, mrW, Fin.sum_univ_two]
  norm_num

/-- Negative control: without the rate cap `η_i M ≤ 1/2` a weight can become negative
(rates `3`, losses `1` and `0`: `w_1(0) = 1 + 3 (1/2 − 1) = −1/2`). -/
example : mrW (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 3) (fun _ _ => true)
    (fun _ i => if i = 0 then 1 else 0) 1 0 = -1 / 2 := by
  simp [mrW, num, den, Fin.sum_univ_two]
  norm_num

end Pool.P0130.Tests
