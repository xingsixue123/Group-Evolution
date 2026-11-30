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

/-- The four dyadic blocks of `[1, 7)`: `dec 3 1 7 = [(1,0), (2,1), (4,1), (6,0)]` (levels 0, 1, 1, 0). -/
def pcs : Fin 4 → ℕ × ℕ := ![(1, 0), (2, 1), (4, 1), (6, 0)]

/-- Specialist `i` is awake exactly on block `pcs i`. -/
def awB (t : ℕ) (i : Fin 4) : Bool := decide ((pcs i).1 ≤ t ∧ t < (pcs i).1 + 2 ^ (pcs i).2)

/-- The specialist of a block. -/
def specB (p : ℕ × ℕ) : Fin 4 :=
  if p = (1, 0) then 0 else if p = (2, 1) then 1 else if p = (4, 1) then 2 else 3

/-- The block containing round `t`. -/
def blk (t : ℕ) : Fin 4 := if t < 2 then 0 else if t < 4 then 1 else if t < 6 then 2 else 3

/-- Positive control with MIXED levels: specialists on the blocks of `dec 3 1 7`, each with its level's
rate `lvRate 1 (log 4) k` (two distinct rates), losses in `[0, 1]`: every hypothesis of
`mr_interval_sqrt` holds, and the regret on `[1, 7)` is at most `7·3(√(6 log 4) + log 4)`. -/
example (c : ℕ → Fin 4 → ℝ) (hc : ∀ t i, 0 ≤ c t i ∧ c t i ≤ 1) :
    ∑ t ∈ Finset.Ico 1 7, (mrAlg (fun _ => 1) (fun i => lvRate 1 (Real.log 4) (pcs i).2) awB c t -
        c t (blk t)) ≤
      (2 * 3 + 1) * (3 * 1 * (Real.sqrt (Real.log 4 * (7 - 1 : ℕ)) + Real.log 4)) := by
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hdec : dec 3 1 7 = [(1, 0), (2, 1), (4, 1), (6, 0)] := by rfl
  refine (mr_interval_sqrt (q := fun _ : Fin 4 => (1 : ℝ)) (η := fun i => lvRate 1 (Real.log 4) (pcs i).2)
    (aw := awB) (c := c) (M := 1) (fun _ => one_pos) (fun i => lvRate_pos one_pos hl4 _) hc
    (fun i => lvRate_mul_le one_pos _) one_pos 7 3 1 7 (by norm_num) (by norm_num) le_rfl specB
    (fun t => c t (blk t)) ?_ ?_ hl4 ?_ ?_).trans (le_of_eq ?_)
  · intro p hp t ht
    rw [hdec] at hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [awB, specB, pcs]
  · intro p hp t h1 h2
    rw [hdec] at hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp at h1 h2 <;> simp [specB, blk] <;> congr 1 <;> split_ifs <;>
      first | rfl | omega
  · intro p _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_one]
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num]
  · intro p hp
    rw [hdec] at hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  · push_cast; ring

/-- The two levels really get different rates: level 0 is capped at `1/2`, level 1 gets
`√(log 4)/(2√2) < 1/2`. -/
example : lvRate 1 (Real.log 4) 1 < lvRate 1 (Real.log 4) 0 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlo : 1 < Real.log 4 := by rw [h4]; have := Real.log_two_gt_d9; linarith
  have hhi : Real.log 4 < 2 := by rw [h4]; have := Real.log_two_lt_d9; linarith
  have hs1 : 1 < Real.sqrt (Real.log 4) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hlo
  have hs2 : Real.sqrt (Real.log 4) < Real.sqrt 2 := Real.sqrt_lt_sqrt (by linarith) hhi
  have hsq2 : 0 < Real.sqrt 2 := by positivity
  have hb : lvRate 1 (Real.log 4) 0 = 1 / 2 := by
    unfold lvRate
    rw [pow_zero, Real.sqrt_one, mul_one, mul_one, min_eq_left (by rw [le_div_iff₀ (by norm_num)]; linarith)]
  have ha : lvRate 1 (Real.log 4) 1 < 1 / 2 := by
    unfold lvRate
    apply lt_of_le_of_lt (min_le_right _ _)
    rw [pow_one, mul_one, div_lt_iff₀ (by positivity)]
    nlinarith
  rw [hb]; exact ha

end Pool.P0130.Tests
