import Pool.P0054.Dyadic
/-!
# Sanity checks

* `dec` on concrete inputs (computed by `rfl`): e.g. `[1,7)` = `[1,2) ∪ [2,4) ∪ [4,6) ∪ [6,7)`.
* A two-specialist instance that satisfies every hypothesis of `regret_interval_le` (specialist `i`
  is awake exactly at round `i`), so the theorem is not vacuous.
-/

namespace Pool.P0054.Tests

open Pool.P0054

example : dec 3 1 7 = [(1, 0), (2, 1), (4, 1), (6, 0)] := by rfl
example : dec 4 3 13 = [(3, 0), (4, 2), (8, 2), (12, 0)] := by rfl
example : dec 1 0 2 = [(0, 0), (1, 0)] := by rfl
example : dec 3 5 5 = [] := by rfl

/-- specialist `i : Fin 2` is awake exactly at round `i`. -/
def awx (t : ℕ) (i : Fin 2) : Bool := decide (t = i.val)

/-- the specialist covering a piece: the one awake at its start. -/
def specx (p : ℕ × ℕ) : Fin 2 := if p.1 = 0 then 0 else 1

lemma haw_x : ∀ p ∈ dec 1 0 2, ∀ t < 2, awx t (specx p) = true ↔ p.1 ≤ t ∧ t < p.1 + 2 ^ p.2 := by
  intro p hp t ht
  have : dec 1 0 2 = [(0, 0), (1, 0)] := by rfl
  rw [this] at hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl <;> simp [awx, specx] <;> omega

/-- Non-vacuity: the hypotheses of `regret_interval_le` hold for a concrete instance (any
nonnegative losses `c` with comparator `g t = c t (specx (t, 0))`). -/
example (c : ℕ → Fin 2 → ℝ) (hc : ∀ t i, 0 ≤ c t i) :
    ∑ t ∈ Finset.Ico 0 2, (algLoss (fun _ => 1) 1 awx c t - c t (if t = 0 then 0 else 1)) ≤
      (2 * 1 + 1) * Real.log 2 / 1 + 1 / 2 * ∑ t ∈ Finset.Ico 0 2, algVar (fun _ => 1) 1 awx c t := by
  have hΛ : ∀ p ∈ dec 1 0 2, Real.log ((∑ j, (fun _ : Fin 2 => (1:ℝ)) j) / 1) ≤ Real.log 2 := by
    intro p _; norm_num
  have := regret_interval_le (q := fun _ : Fin 2 => (1:ℝ)) (η := 1) (aw := awx) (c := c)
    (fun _ => one_pos) one_pos hc 2 1 0 2 (by norm_num) (by norm_num) le_rfl specx
    (fun t => c t (if t = 0 then 0 else 1)) haw_x
    (by
      intro p hp t h1 h2
      have : dec 1 0 2 = [(0, 0), (1, 0)] := by rfl
      rw [this] at hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · simp at h1 h2; subst_vars; simp [specx]
      · simp at h1 h2; have : t = 1 := by omega
        subst this; simp [specx])
    (Real.log_nonneg (by norm_num)) hΛ
  simpa using this

/-- Non-vacuity of the chain version: two consecutive pieces `[0,1)`, `[1,2)`. -/
example (c : ℕ → Fin 2 → ℝ) (hc : ∀ t i, 0 ≤ c t i) :
    ∑ t ∈ Finset.Ico 0 2, (algLoss (fun _ => 1) 1 awx c t - c t (if t = 0 then 0 else 1)) ≤
      (2 : ℕ) * ((2 * 1 + 1) * Real.log 2 / 1) +
        1 / 2 * ∑ t ∈ Finset.Ico 0 2, algVar (fun _ => 1) 1 awx c t := by
  have h0 : dec 1 0 1 = [(0, 0)] := by rfl
  have h1 : dec 1 1 2 = [(1, 0)] := by rfl
  have := regret_chain_le (q := fun _ : Fin 2 => (1:ℝ)) (η := 1) (aw := awx) (c := c)
    (fun _ => one_pos) one_pos hc 2 1 2 (fun k => k) (fun k _ => by omega) (by norm_num) le_rfl
    (fun _ => specx) (fun t => c t (if t = 0 then 0 else 1))
    (by
      intro k hk p hp t ht
      interval_cases k
      · rw [h0] at hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        subst hp; simp [awx, specx]; try omega
      · rw [h1] at hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        subst hp; simp [awx, specx]; try omega)
    (by
      intro k hk p hp t ht1 ht2
      interval_cases k
      · rw [h0] at hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        subst hp; simp at ht1 ht2; subst_vars; simp [specx]
      · rw [h1] at hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        subst hp; simp at ht1 ht2; have : t = 1 := by omega
        subst this; simp [specx])
    (Λ := Real.log 2) (Real.log_nonneg (by norm_num)) (by intro _ _ _ _; norm_num)
  simpa using this

end Pool.P0054.Tests
