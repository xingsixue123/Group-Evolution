import Pool.P0138.VarHyp
import Pool.P0065.Tests

/-!
# Tests for the variance form
-/

open Real Finset

namespace Pool.P0138.Tests

open Pool.P0019 Pool.P0054 Pool.P0089 Pool.P0065 Pool.P0065.Tests Pool.P0086 Pool.P0138

/-- The learner's loss is at most `M` when every loss is at most `M`. -/
lemma palgLoss_le {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : ∀ i, 0 < q i) {η : ℝ}
    {aw : ℕ → ι → Bool} {c : ℕ → ι → ℝ} {ρ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hcM : ∀ t i, c t i ≤ M)
    (t : ℕ) : palgLoss q η aw c ρ t ≤ M := by
  unfold palgLoss
  by_cases hex : ∃ i, aw t i = true
  · obtain ⟨i, hi⟩ := hex
    calc ∑ j, pprob q η aw c ρ t j * c t j ≤ ∑ j, pprob q η aw c ρ t j * M :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcM t j) (pprob_nonneg hq t j)
      _ = M := by rw [← Finset.sum_mul, sum_pprob hq t hi, one_mul]
  · push Not at hex
    have : ∀ j, pprob q η aw c ρ t j = 0 := fun j => by simp [pprob, hex j]
    simp [this, hM]

/-- The learner's second moment is at most `M²` when every loss is in `[0, M]`. -/
lemma palgVar_le {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : ∀ i, 0 < q i) {η : ℝ}
    {aw : ℕ → ι → Bool} {c : ℕ → ι → ℝ} {ρ : ℕ → ℝ} {M : ℝ} (hc0 : ∀ t i, 0 ≤ c t i)
    (hcM : ∀ t i, c t i ≤ M) (t : ℕ) : palgVar q η aw c ρ t ≤ M ^ 2 := by
  unfold palgVar
  by_cases hex : ∃ i, aw t i = true
  · obtain ⟨i, hi⟩ := hex
    calc ∑ j, pprob q η aw c ρ t j * c t j ^ 2 ≤ ∑ j, pprob q η aw c ρ t j * M ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hc0 t j) (hcM t j) 2) (pprob_nonneg hq t j)
      _ = M ^ 2 := by rw [← Finset.sum_mul, sum_pprob hq t hi, one_mul]
  · push Not at hex
    have : ∀ j, pprob q η aw c ρ t j = 0 := fun j => by simp [pprob, hex j]
    simp [this, sq_nonneg]

variable {ι₀ : Type*} [Fintype ι₀] {L : ℕ}

/-- **Consistency (positive control):** for losses in `[0,1]` the variance form implies P0089's
`hedge_interval_hyp` (the variance budget is at most the length). -/
theorem hedge_interval_hyp_of_var (present : ℕ → ι₀ → Prop) (cu : ℕ → ι₀ → ℝ) (hc0 : ∀ t f, 0 ≤ cu t f)
    (hc1 : ∀ t f, cu t f ≤ 1) {η : ℝ} (hη : 0 < η) {δ : ℝ} (hδ : 0 ≤ δ) (ρ : ℕ → ℝ) (hρ : ∀ t, |ρ t| ≤ δ)
    (T : ℕ) (hTL : T ≤ 2 ^ L) [Nonempty (Spec ι₀ L)] (f : ι₀) (s s' : ℕ) (hss' : s ≤ s')
    (hpres : ∀ u, s ≤ u → u < s' → present u f) :
    let A : ℕ → ℝ := fun u => if u < T then
      palgLoss (fun _ => (1 : ℝ)) η (specAw (L := L) present) (specLoss (L := L) cu) ρ u else 0
    ∑ u ∈ Finset.Ico s s', A u ≤ ∑ u ∈ Finset.Ico s s', cu u f +
      (2 * L + 1) * (Real.log (Fintype.card (Spec ι₀ L)) + 2 * δ * T) / η +
        η / 2 * ((s' - s : ℕ) : ℝ) := by
  intro A
  have h := hedge_interval_hyp_var (L := L) present cu hc0 hη hδ ρ hρ T hTL f s s' hss' hpres
  simp only at h
  have hV : ∑ u ∈ Finset.Ico s s', (if u < T then
      palgVar (fun _ => (1 : ℝ)) η (specAw (L := L) present) (specLoss (L := L) cu) ρ u else 0) ≤
      ((s' - s : ℕ) : ℝ) := by
    calc _ ≤ ∑ _u ∈ Finset.Ico s s', (1 : ℝ) := Finset.sum_le_sum fun u _ => by
          split_ifs
          · have := palgVar_le (q := fun _ => (1 : ℝ)) (η := η) (aw := specAw (L := L) present)
              (c := specLoss (L := L) cu) (ρ := ρ) (M := 1) (fun _ => one_pos) (fun t j => hc0 t j.1)
              (fun t j => hc1 t j.1) u
            simpa using this
          · norm_num
      _ = ((s' - s : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Ico]; simp
  have hη2 : 0 ≤ η / 2 := by positivity
  have := mul_le_mul_of_nonneg_left hV hη2
  linarith

/-- On P0065's concrete instance (copy type `Fin 4`, two threads, `T = 2`), with every copy's loss equal
to `3` (outside `[0,1]`, so P0089's `hedge_interval_hyp` does not apply), all hypotheses of
`run_bound_closed_hedge` hold. This is a **joint-satisfiability** check of the hypotheses with data above
`1`. The conclusion is trivial on this instance: all copies have loss `3 = g`, so `A u − g u ≤ 0` and the
second-moment term is not exercised. -/
theorem run_bound_closed_hedge_instance (ωs : Fin 4 → Bool) (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 4 → Bool) :
    let present : ℕ → Fin 4 → Prop := fun u f => ∃ r ℓ, f ∈ startPools Ec Thc 2 2 Bx ωs u
      (tpools Ec Thc (Pool.P0061.cumL (fun _ _ => (3 : ℝ))) 0 1 1 2 2 Bx (fun _ _ => 0) ωs φ u) r ℓ
    let A : ℕ → ℝ := fun u => if u < 2 then
      palgLoss (fun _ => (1 : ℝ)) 1 (specAw (L := 1) present) (specLoss (L := 1) (fun _ _ => (3 : ℝ)))
        (fun _ => 0) u else 0
    let Vr : ℕ → ℝ := fun u => if u < 2 then
      palgVar (fun _ => (1 : ℝ)) 1 (specAw (L := 1) present) (specLoss (L := 1) (fun _ _ => (3 : ℝ)))
        (fun _ => 0) u else 0
    let α : ℝ := (2 * (1 : ℕ) + 1) * (Real.log (Fintype.card (Spec (Fin 4) 1)) + 2 * 0 * (2 : ℕ)) / 1
    let H := Pool.P0057.nBad 2 Bx (evW Ec Thc (Pool.P0061.cumL (fun _ _ => (3 : ℝ))) 0 1 1 2 2 Bx
      (fun _ _ => 0) 2 cst ωs φ)
    ∑ u ∈ Finset.range 2, (A u - 3) ≤
      ((0 : ℝ) + (1 : ℕ) * α) * (2 / Bx 0 + ∑ j ∈ Finset.range (2 - 1), (Bx j : ℝ) * H j / Bx (j + 1)) +
        1 / 2 * ∑ u ∈ Finset.range 2, Vr u + 0 * (Bx (2 - 1) * H (2 - 1) : ℕ) := by
  intro present A Vr α H
  have h := run_bound_closed_hedge (E := Ec) (thr0 := Thc) (θ := 0) (R := 1) (K := 1) (D := 2) (Lv := 2)
    (Bt := Bx) (lev := fun _ _ => 0) btHyp_example (by norm_num) (fun _ _ => by norm_num) (T := 2) (L := 1)
    (by norm_num) (by decide) (fun _ _ => (3 : ℝ)) (fun _ _ => by norm_num) cst cst_E cst_thr (fun _ => 3)
    (fun _ _ _ _ _ _ => rfl) ωs φ (η := 1) one_pos (δ := 0) le_rfl (fun _ => 0) (fun _ => by simp)
    le_rfl le_rfl 0 le_rfl
  refine h ?_
  intro u
  simp only
  split_ifs
  · have := palgLoss_le (q := fun _ => (1 : ℝ)) (η := 1) (aw := specAw (L := 1) present)
      (c := specLoss (L := 1) (fun _ _ => (3 : ℝ))) (ρ := fun _ => 0) (M := 3) (fun _ => one_pos)
      (by norm_num) (fun _ _ => le_rfl) u
    linarith
  · norm_num

/-- Negative control: the data of the instance violate P0089's hypothesis `cu ≤ 1`. -/
theorem instance_not_bounded : ¬ ∀ (t : ℕ) (f : Fin 4), (fun _ _ => (3 : ℝ)) t f ≤ 1 := by
  intro h; have := h 0 0; norm_num at this

end Pool.P0138.Tests
