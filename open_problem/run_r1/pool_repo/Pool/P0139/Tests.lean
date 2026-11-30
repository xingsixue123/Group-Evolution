import Pool.P0139.IntervalFreedman

open Pool.P0092 Pool.P0092.Tests Pool.P0139

namespace Pool.P0139.Tests

/-! Tests for P0139: positive and negative controls. -/

/-- Fair ±1 increments satisfy `Incr` with constant 1 and the lower bound. -/
theorem incr_pm : Incr fair pm 1 ∧ ∀ s (ω : Fin s → Bool) z, -1 ≤ pm s (Fin.snoc ω z) := by
  refine ⟨{ up := fun s ω z => ?_, mean := fun s ω => pm_mean s ω, var := fun s ω => ?_ }, fun s ω z => ?_⟩
  · have := pm_bd s (Fin.snoc ω z); exact (abs_le.mp this).2
  · calc ∑ z, (fair z).toReal * pm s (Fin.snoc ω z) ^ 2 = ∑ z, (fair z).toReal * 1 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          congr 1; unfold pm; split_ifs <;> norm_num
      _ = 1 := by rw [Finset.sum_congr rfl (fun z _ => mul_one _), sum_toReal_one]
      _ ≤ 1 := le_rfl
  · have := pm_bd s (Fin.snoc ω z); exact (abs_le.mp this).1

/-- Negative control: with a small confidence `L`, the width of a length-1 interval is below 1, so the good event
fails on every path at `T = 1` (the event is not trivially true). -/
theorem not_good_small_L (ω : Fin 1 → Bool) : ¬ Good pm (fun _ _ => true) 1 (1 / 100) 1 ω := by
  intro h
  have h1 := h 0 1 (by norm_num) le_rfl
  have hs : runSum (gD pm (fun _ _ => true) 0 1) 1 ω = pm 0 ω := by
    simp [runSum, gD]
  rw [hs] at h1
  have habs : |pm 0 ω| = 1 := by unfold pm; split_ifs <;> norm_num
  rw [habs] at h1
  have hw : wid 1 (1 / 100) ((1 - 0 : ℕ) : ℝ) < 1 := by
    unfold wid
    have : Real.sqrt (1 * ((1 - 0 : ℕ) : ℝ) * (1 / 100)) = 1 / 10 := by
      rw [show (1 : ℝ) * ((1 - 0 : ℕ) : ℝ) * (1 / 100) = (1 / 10) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [this]; norm_num
  linarith

/-- Positive control: with a large confidence the same event holds on every path. -/
theorem good_large_L (ω : Fin 1 → Bool) : Good pm (fun _ _ => true) 1 1 1 ω := by
  intro a b hab hb
  have hw : 2 ≤ wid 1 1 ((b - a : ℕ) : ℝ) := by
    unfold wid; have := Real.sqrt_nonneg (1 * ((b - a : ℕ) : ℝ) * 1); linarith
  have hle : |runSum (gD pm (fun _ _ => true) a b) 1 ω| ≤ 1 := by
    simp only [runSum, gD, zero_add]
    split_ifs
    · exact pm_bd 0 ω
    · simp
  linarith

/-- A probe that is always alive, played on the fair coin's `true` face (rate 1/2), identical to the algorithm
(gap 0), with estimate error the ±1 coin: all hypotheses of `probe_cost_freedman` hold (non-vacuity). -/
def P0 : Pool.P0129.Probe Bool := ⟨fun _ _ => true, fun _ _ => 0, fun _ _ z => z⟩

theorem rate_P0 : Pool.P0129.HasRate fair P0 (1 / 2) := by
  intro s ω
  simp [P0, fair, PMF.bernoulli_apply]

theorem P0_bound (T : ℕ) :
    Pool.P0129.expect fair T (runSum (Pool.P0129.pc P0) T) ≤
      (1 / 2) * Pool.P0129.expect fair T (fun ω => ((span P0.alive T ω : ℕ) : ℝ) + 1 + wid 1 1 (span P0.alive T ω) + 1) +
        (1 / 2) * T * (2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-1)) := by
  have hpm := incr_pm
  refine probe_cost_freedman fair P0 rate_P0 T pm (c := 1) (L := 1) one_pos one_pos hpm.1 hpm.2
    (fun k => (k : ℝ) + 1) (fun a b h => by simp only; exact_mod_cast Nat.add_le_add_right h 1)
    (fun k => by positivity)
    (fun t ω => runSum (Pool.P0129.ag P0) (t + 1) ω + runSum (gS pm P0.alive) (t + 1) ω)
    (fun t ω => rfl) ?_ (fun t ω z h1 h2 => by simp [P0] at h2) (fun t ω => by simp [P0])
  intro t ω z _ _
  -- the estimate is the running ±1 sum, at most t + 1 = span + 0 < span + 1
  have hag : runSum (Pool.P0129.ag P0) (t + 1) (Fin.snoc ω z) = 0 := by
    have : ∀ t (ω : Fin t → Bool), runSum (Pool.P0129.ag P0) t ω = 0 := by
      intro t; induction t with
      | zero => intro ω; rfl
      | succ t ih => intro ω; simp only [runSum]; rw [ih]; simp [Pool.P0129.ag, P0]
    exact this _ _
  have hS : ∀ t (ω : Fin t → Bool), runSum (gS pm P0.alive) t ω ≤ t := by
    intro t; induction t with
    | zero => intro ω; simp [runSum]
    | succ t ih =>
      intro ω; simp only [runSum]
      have h1 := ih (Fin.init ω)
      have h2 : gS pm P0.alive t ω ≤ 1 := by
        unfold gS; simp only [P0, ↓reduceIte]; exact (abs_le.mp (pm_bd t ω)).2
      push_cast; linarith
  have hstt : ∀ t (ω : Fin t → Bool), stt (fun _ _ => true) t ω = if t = 0 then (0, 0) else (0, t) := by
    intro t; induction t with
    | zero => intro ω; rfl
    | succ t ih =>
      intro ω; rw [stt]; simp only [↓reduceIte, ih]
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; simp
      · simp [Nat.pos_iff_ne_zero.mp h]
  have hsp : spanN P0.alive t ω = t + 1 := by
    show spanN (fun _ _ => true) t ω = t + 1
    simp only [spanN, sttN, ↓reduceIte, hstt]
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp
    · simp [Nat.pos_iff_ne_zero.mp h]
  rw [hsp, hag, zero_add]
  have := hS (t + 1) (Fin.snoc ω z)
  push_cast at this ⊢; linarith

/-- A probe that is **actually evicted by the rule** and pays a **nonzero** cost: gap `1` on every alive round (the
probe loses one unit more than the algorithm), exact estimates (error process `0`), threshold `Λf ≡ 4`. It is alive
at round `t` iff `t ≤ 3`, i.e. exactly while its estimated alive gap `t` is below `4`; its alive gap reaches `4` after
round `3` (`P1_gap_hits`) and it is dead from round `4` on (`P1_evicted`). -/
def P1 : Pool.P0129.Probe Bool := ⟨fun s _ => decide (s ≤ 3), fun _ _ => 1, fun _ _ z => z⟩

/-- The zero error process satisfies `Incr` (any constant `c > 0`). -/
theorem incr_zero : Incr fair (fun _ _ => (0 : ℝ)) 1 :=
  { up := fun _ _ _ => by norm_num, mean := fun _ _ => by simp, var := fun _ _ => by simp }

theorem rate_P1 : Pool.P0129.HasRate fair P1 (1 / 2) := by
  intro s ω
  simp [P1, fair, PMF.bernoulli_apply]

/-- The alive gap of `P1` after `t` rounds is `min t 4`. -/
theorem P1_ag (t : ℕ) (ω : Fin t → Bool) : runSum (Pool.P0129.ag P1) t ω = (min t 4 : ℕ) := by
  induction t with
  | zero => simp [runSum]
  | succ t ih =>
    rw [runSum, ih]
    have hag : Pool.P0129.ag P1 t ω = if t ≤ 3 then 1 else 0 := by
      simp [Pool.P0129.ag, P1]
    rw [hag]
    by_cases h : t ≤ 3
    · rw [if_pos h, Nat.min_eq_left (by omega : t ≤ 4), Nat.min_eq_left (by omega : t + 1 ≤ 4)]; push_cast; ring
    · rw [if_neg h, Nat.min_eq_right (by omega : 4 ≤ t), Nat.min_eq_right (by omega : 4 ≤ t + 1)]; simp

/-- The rule binds: after round `3` the estimated (= true) alive gap equals the threshold `4`. -/
theorem P1_gap_hits (ω : Fin 4 → Bool) : runSum (Pool.P0129.ag P1) 4 ω = 4 := by
  rw [P1_ag]; norm_num

/-- `P1` is dead from round `4` on. -/
theorem P1_evicted (t : ℕ) (ω : Fin t → Bool) (ht : 4 ≤ t) : P1.alive t ω = false := by
  simp [P1]; omega

/-- **Non-vacuity with eviction and nonzero cost**: `probe_cost_freedman` applies to `P1`. -/
theorem P1_bound (T : ℕ) :
    Pool.P0129.expect fair T (runSum (Pool.P0129.pc P1) T) ≤
      (1 / 2) * Pool.P0129.expect fair T (fun ω => (4 : ℝ) + wid 1 1 (span P1.alive T ω) + 1) +
        (1 / 2) * T * (2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-1)) := by
  refine probe_cost_freedman fair P1 rate_P1 T (fun _ _ => (0 : ℝ)) (c := 1) (L := 1) one_pos one_pos incr_zero
    (fun _ _ _ => by norm_num) (fun _ => (4 : ℝ)) (fun _ _ _ => le_rfl) (fun _ => by norm_num)
    (fun t ω => runSum (Pool.P0129.ag P1) (t + 1) ω + runSum (gS (fun _ _ => (0 : ℝ)) P1.alive) (t + 1) ω)
    (fun t ω => rfl) ?_ ?_ (fun t ω => by simp [P1])
  · intro t ω z h1 _
    have hz : ∀ t (ω : Fin t → Bool), runSum (gS (fun _ _ => (0 : ℝ)) P1.alive) t ω = 0 := by
      intro t; induction t with
      | zero => intro ω; rfl
      | succ t ih => intro ω; simp only [runSum]; rw [ih]; simp [gS]
    rw [hz, add_zero, P1_ag]
    have ht : t + 1 ≤ 3 := by simpa [P1] using h1
    have : min (t + 1) 4 = t + 1 := Nat.min_eq_left (by omega)
    rw [this]; norm_cast; omega
  · intro t ω z h1 h2
    exfalso; simp [P1] at h1 h2; omega

end Pool.P0139.Tests
