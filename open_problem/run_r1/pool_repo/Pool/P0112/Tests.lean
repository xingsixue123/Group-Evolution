import Pool.P0112.FOAsm

/-! Tests for P0112: the hypotheses of `run_bound_FO_closed` are satisfiable (zero losses); unfolding lemmas for
`recData` and `evWF`; a negative control in which the two branches of `recData` differ (the unsampled branch reads the
forced copy-last run, not the actual run). -/

namespace Pool.P0112.Tests

open Pool.P0065 Pool.P0095

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ) (Bt : ℕ → ℕ)
  (lev : ℕ → ℕ → ℕ) (s : ℕ) (occ : Finset ι → Fin s → Option ι) (ωs : ι → Bool)
  (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (y : ℕ → Fin s)

/-- With zero losses every realized estimate is `0`. -/
theorem Chat_zero (x : ι) : ∀ t, Chat E thr0 θ R K D Lv Bt lev s (fun _ _ => 0) occ ωs φ y x t = 0
  | 0 => rfl
  | t + 1 => by rw [Chat_succ, Chat_zero x t]; simp

/-- **Positive control.** `run_bound_FO_closed` applies with zero losses, the zero learner, `g = 0`,
`α = β = Bep = θ = 0`, `R = 1` and no record error (`za = zb = 0`): all its hypotheses (`hA`, `hBep`, `hz`) hold. -/
example (hB : BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv) {T : ℕ} (hT : Bt 0 ∣ T)
    (cstar : ℕ → ℕ → ι) (hE : ∀ j a, j ≤ D - 1 → Bt j ∣ a → a < T → E (cstar j a) = a)
    (hthr : ∀ j a, j ≤ D - 1 → Bt j ∣ a → a < T → thr0 (cstar j a) = j) : True := by
  have := run_bound_FO_closed (θ := 0) (R := 1) (lev := lev) hB hLv hlev hT s (fun _ _ => 0) cstar hE hthr ωs φ y
    (fun _ => 0) 0 0 0 le_rfl le_rfl le_rfl le_rfl le_rfl
    (fun f a b _ _ => by simp [Chat_zero])
    (fun _ => 0) (fun _ => by norm_num) 0 0 le_rfl le_rfl
    (fun τ r e _ _ _ _ => by unfold recData; split_ifs <;> simp [Chat_zero])
  trivial


section Unfold

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ) (Bt : ℕ → ℕ)
  (lev : ℕ → ℕ → ℕ) (s : ℕ) (L : ℕ → ι → ℝ) (cstar : ℕ → ℕ → ι) (ωs : ι → Bool)
  (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (y : ℕ → Fin s) (r τ : ℕ)

/-- Sampled copy: `recData` is the ACTUAL run's (entry-order) estimate history. -/
theorem recData_sampled (h : ωs (cstar r τ) = true) :
    recData E thr0 θ R K D Lv Bt lev s L cstar ωs φ y r τ =
      Chat E thr0 θ R K D Lv Bt lev s L (occSort s) ωs φ y (cstar r τ) := by
  unfold recData; rw [if_pos h]

/-- Unsampled copy: `recData` is the estimate history of that copy's OWN forced copy-last run. -/
theorem recData_unsampled (h : ωs (cstar r τ) = false) :
    recData E thr0 θ R K D Lv Bt lev s L cstar ωs φ y r τ =
      Chat E thr0 θ R K D Lv Bt lev s L (occLast s (cstar r τ)) (forceS ωs (cstar r τ))
        (forceF K φ (cstar r τ)) y (cstar r τ) := by
  unfold recData; rw [if_neg (by simp [h])]

variable (CA : ι → ℕ → ℝ) (CF : ℕ → ℕ → ι → ℕ → ℝ) (T : ℕ)

/-- On the grid, a sampled copy follows the actual run's eviction time. -/
theorem evWF_sampled (hg : r < D ∧ Bt r ∣ τ ∧ τ < T) (h : ωs (cstar r τ) = true) :
    evWF E thr0 CA CF θ R K D Lv Bt lev T cstar ωs φ τ r =
      some (Pool.P0086.actEv E thr0 CA θ R K D Lv Bt lev T ωs φ (cstar r τ) τ) := by
  unfold evWF; rw [if_pos hg, if_pos h]

/-- On the grid, an unsampled copy follows its forced run, with the per-point data `CF r τ`. -/
theorem evWF_unsampled (hg : r < D ∧ Bt r ∣ τ ∧ τ < T) (h : ωs (cstar r τ) = false) :
    evWF E thr0 CA CF θ R K D Lv Bt lev T cstar ωs φ τ r =
      evict E thr0 (CF r τ) θ R K D Lv Bt lev T cstar ωs φ r τ := by
  unfold evWF; rw [if_pos hg, if_neg (by simp [h])]

/-- Off the grid there is no walk point. -/
theorem evWF_off (hg : ¬ (r < D ∧ Bt r ∣ τ ∧ τ < T)) :
    evWF E thr0 CA CF θ R K D Lv Bt lev T cstar ωs φ τ r = none := by
  unfold evWF; rw [if_neg hg]

end Unfold

section Negative

/-! A one-copy instance (`ι = Fin 1`, one thread, two levels, one slot, unit losses, nothing sampled). -/

abbrev E0 : Fin 1 → ℕ := fun _ => 0
abbrev B1 : ℕ → ℕ := fun _ => 1

lemma inherit_empty : inherit (ι := Fin 1) 1 2 B1 0 (fun _ _ => ∅) = fun _ _ => ∅ := by
  funext r ℓ; unfold inherit; split_ifs <;> (ext; simp)

lemma members_start (ωs : Fin 1 → Bool) :
    members 1 2 (startPools E0 E0 1 2 B1 ωs 0 (fun _ _ => ∅)) = newAtT E0 E0 ωs 0 0 := by
  ext x
  simp only [members, startPools, inherit_empty, sample, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r, hr, ℓ, hℓ, h⟩
    have hr0 : r = 0 := by omega
    subst hr0
    split_ifs at h with h1
    · simpa using h
    · simp at h
  · intro h; exact ⟨0, by omega, 0, by omega, by simp [h]⟩

lemma newAtT_false : newAtT E0 E0 (fun _ => false) 0 0 = ∅ := by
  ext x; simp [newAtT]

lemma newAtT_force : newAtT E0 E0 (forceS (fun _ => false) 0) 0 0 = {0} := by
  ext x; simp [newAtT, forceS, Fin.fin_one_eq_zero x]

/-- Actual run (nothing sampled): copy `0` is never a member and its estimate stays `0`. -/
lemma chat_actual : Chat E0 E0 (0:ℝ) 1 1 1 2 B1 (fun _ _ => 0) 1 (fun _ _ => 1) (occSort 1) (fun _ => false)
    (fun _ _ _ _ _ => false) (fun _ => 0) 0 1 = 0 := by
  rw [Chat_succ]
  have h0 : Chat E0 E0 (0:ℝ) 1 1 1 2 B1 (fun _ _ => 0) 1 (fun _ _ => 1) (occSort 1) (fun _ => false)
      (fun _ _ _ _ _ => false) (fun _ => 0) 0 0 = 0 := rfl
  have hobs : obsAt E0 E0 (0:ℝ) 1 1 1 2 B1 (fun _ _ => 0) 1 (fun _ _ => 1) (occSort 1) (fun _ => false)
      (fun _ _ _ _ _ => false) (fun _ => 0) 0 = none := by
    show occSort 1 (members 1 2 (startPools E0 E0 1 2 B1 (fun _ => false) 0 (fun _ _ => ∅))) 0 = none
    rw [members_start, newAtT_false]; simp [occSort]
  rw [h0, hobs]; simp

/-- Forced copy-last run of copy `0`: it is the only member, holds the only slot, and is observed. -/
lemma chat_forced : Chat E0 E0 (0:ℝ) 1 1 1 2 B1 (fun _ _ => 0) 1 (fun _ _ => 1) (occLast 1 0)
    (forceS (fun _ => false) 0) (forceF 1 (fun _ _ _ _ _ => false) 0) (fun _ => 0) 0 1 = 1 := by
  rw [Chat_succ]
  have h0 : Chat E0 E0 (0:ℝ) 1 1 1 2 B1 (fun _ _ => 0) 1 (fun _ _ => 1) (occLast 1 0)
    (forceS (fun _ => false) 0) (forceF 1 (fun _ _ _ _ _ => false) 0) (fun _ => 0) 0 0 = 0 := rfl
  have hobs : obsAt E0 E0 (0:ℝ) 1 1 1 2 B1 (fun _ _ => 0) 1 (fun _ _ => 1) (occLast 1 0)
      (forceS (fun _ => false) 0) (forceF 1 (fun _ _ _ _ _ => false) 0) (fun _ => 0) 0 = some 0 := by
    show occLast 1 0 (members 1 2 (startPools E0 E0 1 2 B1 (forceS (fun _ => false) 0) 0 (fun _ _ => ∅))) 0
      = some 0
    rw [members_start, newAtT_force]; simp [occLast]
  rw [h0, hobs]; simp

/-- **Negative control.** For the unsampled copy, `recData` is `1` at time `1` (its forced copy-last run observes it),
whereas the actual run's estimate of the same copy is `0`. So `recData` reads the forced run, not the actual run. -/
example : recData E0 E0 (0:ℝ) 1 1 1 2 B1 (fun _ _ => 0) 1 (fun _ _ => 1) (fun _ _ => 0) (fun _ => false)
      (fun _ _ _ _ _ => false) (fun _ => 0) 0 0 1 = 1 ∧
    Chat E0 E0 (0:ℝ) 1 1 1 2 B1 (fun _ _ => 0) 1 (fun _ _ => 1) (occSort 1) (fun _ => false)
      (fun _ _ _ _ _ => false) (fun _ => 0) 0 1 = 0 := by
  refine ⟨?_, chat_actual⟩
  rw [recData_unsampled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl]
  exact chat_forced

end Negative

end Pool.P0112.Tests
