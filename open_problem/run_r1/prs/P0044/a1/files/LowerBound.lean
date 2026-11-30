import Pool.P0035.FinKL
import Pool.P0001.Targets

open Real Finset
open Pool.P0001
open scoped Pool.P0001

namespace Pool.P0044

open Pool.P0035

variable {n : ℕ} (M : Machine n)

lemma pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a)]
  have := p.tsum_coe
  rw [tsum_fintype] at this
  simp [this]

/-- One-step transition kernel of the state chain when the losses are independent with
`P(loss of arm a = 1) = q a`. -/
noncomputable def envKer (q : Fin n → ℝ) (t : ℕ) (s s' : M.State) : ℝ :=
  ∑ a, (M.act t s a).toReal * ∑ b, bern (q a) b * (M.next t s a b s').toReal

/-- State law (as a real vector) against independent Bernoulli losses. -/
noncomputable def envState (q : Fin n → ℝ) : ℕ → M.State → ℝ
  | 0 => fun s => (M.init s).toReal
  | t + 1 => push (envState q t) (envKer M q t)

/-- Expected number of pulls of arm `j` in rounds `0, …, t-1`. -/
noncomputable def pulls (q : Fin n → ℝ) (j : Fin n) (t : ℕ) : ℝ :=
  ∑ u ∈ Finset.range t, ∑ s, envState M q u s * (M.act u s j).toReal

variable {M}

section
variable {q : Fin n → ℝ} (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
include hq0 hq1

lemma envKer_nonneg (t : ℕ) (s s' : M.State) : 0 ≤ envKer M q t s s' :=
  Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun b _ => mul_nonneg (bern_nonneg (hq0 a) (hq1 a) b) ENNReal.toReal_nonneg)

lemma envKer_sum (t : ℕ) (s : M.State) : ∑ s', envKer M q t s s' = 1 := by
  unfold envKer
  rw [Finset.sum_comm]
  have : ∀ a, ∑ s', (M.act t s a).toReal * ∑ b, bern (q a) b * (M.next t s a b s').toReal =
      (M.act t s a).toReal := by
    intro a
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, pmf_sum_toReal, mul_one, sum_bern, mul_one]
  simp_rw [this]
  exact pmf_sum_toReal _

lemma envState_nonneg (t : ℕ) (s : M.State) : 0 ≤ envState M q t s := by
  induction t generalizing s with
  | zero => exact ENNReal.toReal_nonneg
  | succ t ih =>
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) (envKer_nonneg hq0 hq1 t x s)

lemma envState_sum (t : ℕ) : ∑ s, envState M q t s = 1 := by
  induction t with
  | zero => exact pmf_sum_toReal M.init
  | succ t ih =>
    show ∑ s, ∑ x, envState M q t x * envKer M q t x s = 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, envKer_sum hq0 hq1, mul_one]
    exact ih

lemma pulls_nonneg (j : Fin n) (t : ℕ) : 0 ≤ pulls M q j t :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun s _ =>
    mul_nonneg (envState_nonneg hq0 hq1 u s) ENNReal.toReal_nonneg

lemma sum_pulls (t : ℕ) : ∑ j, pulls M q j t = t := by
  unfold pulls
  rw [Finset.sum_comm]
  have : ∀ u ∈ Finset.range t, ∑ j, ∑ s, envState M q u s * (M.act u s j).toReal = 1 := by
    intro u _
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, pmf_sum_toReal, mul_one]
    exact envState_sum hq0 hq1 u
  rw [Finset.sum_congr rfl this]
  simp

end

/-! ### Divergence between two environments that differ only on arm `j` -/

section KL

variable {q q' : Fin n → ℝ} (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
  (hq'0 : ∀ a, 0 < q' a) (hq'1 : ∀ a, q' a < 1) (j : Fin n) (hqq' : ∀ a, a ≠ j → q a = q' a)

include hq0 hq1 hq'0 hq'1 hqq' in
/-- Absolute continuity of the kernels. -/
lemma envKer_ac (t : ℕ) (s s' : M.State) (h : envKer M q' t s s' = 0) : envKer M q t s s' = 0 := by
  have hq'0' : ∀ a, 0 ≤ q' a := fun a => (hq'0 a).le
  have hq'1' : ∀ a, q' a ≤ 1 := fun a => (hq'1 a).le
  unfold envKer at h ⊢
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun b _ => mul_nonneg (bern_nonneg (hq'0' a) (hq'1' a) b)
      ENNReal.toReal_nonneg)).1 h
  refine Finset.sum_eq_zero fun a _ => ?_
  have ha := h0 a (Finset.mem_univ a)
  rcases mul_eq_zero.1 ha with h1 | h1
  · rw [h1, zero_mul]
  · have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_nonneg
      (bern_nonneg (hq'0' a) (hq'1' a) b) ENNReal.toReal_nonneg).1 h1
    have : ∑ b, bern (q a) b * (M.next t s a b s').toReal = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      have hb := h2 b (Finset.mem_univ b)
      rcases mul_eq_zero.1 hb with h3 | h3
      · exact absurd h3 (bern_pos (hq'0 a) (hq'1 a) b).ne'
      · rw [h3, mul_zero]
    rw [this, mul_zero]

include hq0 hq1 hq'0 hq'1 hqq' in
lemma envState_ac (t : ℕ) (s : M.State) (h : envState M q' t s = 0) : envState M q t s = 0 := by
  have hq'0' : ∀ a, 0 ≤ q' a := fun a => (hq'0 a).le
  have hq'1' : ∀ a, q' a ≤ 1 := fun a => (hq'1 a).le
  induction t generalizing s with
  | zero => exact h
  | succ t ih =>
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg
      (envState_nonneg hq'0' hq'1' t x) (envKer_nonneg hq'0' hq'1' t x s)).1 h
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases mul_eq_zero.1 (h0 x (Finset.mem_univ x)) with h1 | h1
    · rw [ih x h1, zero_mul]
    · rw [envKer_ac hq0 hq1 hq'0 hq'1 j hqq' t x s h1, mul_zero]

include hq0 hq1 hq'0 hq'1 hqq' in
/-- Divergence of one kernel row: at most the probability of pulling `j` times the Bernoulli
divergence on arm `j`. -/
lemma klv_envKer_le (t : ℕ) (s : M.State) :
    klv (envKer M q t s) (envKer M q' t s) ≤
      (M.act t s j).toReal * klv (bern (q j)) (bern (q' j)) := by
  have hq'0' : ∀ a, 0 ≤ q' a := fun a => (hq'0 a).le
  have hq'1' : ∀ a, q' a ≤ 1 := fun a => (hq'1 a).le
  set w : Fin n → ℝ := fun a => (M.act t s a).toReal
  -- the row is a mixture over `a` of the rows `b ↦ next`
  set R : ℝ → Fin n → M.State → ℝ := fun r a s' => ∑ b, bern (r) b * (M.next t s a b s').toReal
  have hrow : ∀ (r : Fin n → ℝ), envKer M r t s = push w (fun a => R (r a) a) := by
    intro r; funext s'; rfl
  have hR_sum : ∀ r a, ∑ s', R r a s' = 1 := by
    intro r a
    simp only [R]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, pmf_sum_toReal, mul_one, sum_bern]
  rw [hrow q, hrow q']
  have hw0 : ∀ a, 0 ≤ w a := fun a => ENNReal.toReal_nonneg
  have hRnn : ∀ (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) a s', 0 ≤ R r a s' := fun r h0 h1 a s' =>
    Finset.sum_nonneg fun b _ => mul_nonneg (bern_nonneg h0 h1 b) ENNReal.toReal_nonneg
  have step1 := klv_push_le w w (fun a => R (q a) a) (fun a => R (q' a) a) hw0 hw0
    (fun a s' => hRnn _ (hq0 a) (hq1 a) a s') (fun a s' => hRnn _ (hq'0' a) (hq'1' a) a s')
    (fun a _ => hR_sum _ a) (fun a h => h)
    (by
      intro a s' _ h
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_nonneg
        (bern_nonneg (hq'0' a) (hq'1' a) b) ENNReal.toReal_nonneg).1 h
      refine Finset.sum_eq_zero fun b _ => ?_
      rcases mul_eq_zero.1 (h0 b (Finset.mem_univ b)) with h3 | h3
      · exact absurd h3 (bern_pos (hq'0 a) (hq'1 a) b).ne'
      · show bern (q a) b * (M.next t s a b s').toReal = 0
        rw [h3, mul_zero])
  rw [klv_self w hw0, zero_add] at step1
  refine step1.trans ?_
  -- each `a`-row: data processing through `next`
  have step2 : ∀ a, klv (R (q a) a) (R (q' a) a) ≤ klv (bern (q a)) (bern (q' a)) := by
    intro a
    have := klv_push_le (bern (q a)) (bern (q' a)) (fun b s' => (M.next t s a b s').toReal)
      (fun b s' => (M.next t s a b s').toReal) (bern_nonneg (hq0 a) (hq1 a))
      (fun b => bern_nonneg (hq'0' a) (hq'1' a) b) (fun _ _ => ENNReal.toReal_nonneg)
      (fun _ _ => ENNReal.toReal_nonneg) (fun b _ => pmf_sum_toReal _)
      (fun b h => absurd h (bern_pos (hq'0 a) (hq'1 a) b).ne') (fun _ _ _ h => h)
    have hz : ∑ b, bern (q a) b * klv (fun s' => (M.next t s a b s').toReal)
        (fun s' => (M.next t s a b s').toReal) = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [klv_self _ (fun _ => ENNReal.toReal_nonneg), mul_zero]
    rw [hz, add_zero] at this
    exact this
  calc ∑ a, w a * klv (R (q a) a) (R (q' a) a) ≤ ∑ a, w a * klv (bern (q a)) (bern (q' a)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (step2 a) (hw0 a)
    _ = w j * klv (bern (q j)) (bern (q' j)) := by
        rw [Finset.sum_eq_single j]
        intro a _ ha
        rw [hqq' a ha, klv_self _ (bern_nonneg (hq'0' a) (hq'1' a)), mul_zero]
        simp

include hq0 hq1 hq'0 hq'1 hqq' in
/-- Divergence decomposition (as an inequality) for the state chain. -/
lemma klv_envState_le (t : ℕ) :
    klv (envState M q t) (envState M q' t) ≤ pulls M q j t * klv (bern (q j)) (bern (q' j)) := by
  have hq'0' : ∀ a, 0 ≤ q' a := fun a => (hq'0 a).le
  have hq'1' : ∀ a, q' a ≤ 1 := fun a => (hq'1 a).le
  induction t with
  | zero =>
    simp only [pulls, Finset.range_zero, Finset.sum_empty, zero_mul]
    exact le_of_eq (klv_self _ fun _ => ENNReal.toReal_nonneg)
  | succ t ih =>
    have h := klv_push_le (envState M q t) (envState M q' t) (envKer M q t) (envKer M q' t)
      (envState_nonneg hq0 hq1 t) (envState_nonneg hq'0' hq'1' t) (envKer_nonneg hq0 hq1 t)
      (envKer_nonneg hq'0' hq'1' t) (fun x _ => envKer_sum hq0 hq1 t x)
      (envState_ac hq0 hq1 hq'0 hq'1 j hqq' t)
      (fun x y _ h => envKer_ac hq0 hq1 hq'0 hq'1 j hqq' t x y h)
    have h2 : ∑ x, envState M q t x * klv (envKer M q t x) (envKer M q' t x) ≤
        (∑ x, envState M q t x * (M.act t x j).toReal) * klv (bern (q j)) (bern (q' j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (klv_envKer_le hq0 hq1 hq'0 hq'1 j hqq' t x)
        (envState_nonneg hq0 hq1 t x)
    have hp : pulls M q j (t + 1) = pulls M q j t + ∑ x, envState M q t x * (M.act t x j).toReal := by
      simp [pulls, Finset.sum_range_succ]
    show klv (push (envState M q t) (envKer M q t)) (push (envState M q' t) (envKer M q' t)) ≤ _
    rw [hp, add_mul]
    linarith

include hq0 hq1 hq'0 hq'1 hqq' in
/-- Pull counts under the two environments differ by at most `t √(2 · pulls · kl)`. -/
lemma pulls_le (t : ℕ) :
    pulls M q' j t ≤ pulls M q j t +
      t * Real.sqrt (2 * (pulls M q j t * klv (bern (q j)) (bern (q' j)))) := by
  have hq'0' : ∀ a, 0 ≤ q' a := fun a => (hq'0 a).le
  have hq'1' : ∀ a, q' a ≤ 1 := fun a => (hq'1 a).le
  set c := klv (bern (q j)) (bern (q' j))
  have hc : 0 ≤ c := klv_nonneg _ _ (bern_nonneg (hq0 j) (hq1 j)) (bern_nonneg (hq'0' j) (hq'1' j))
    (fun b h => absurd h (bern_pos (hq'0 j) (hq'1 j) b).ne') (sum_bern _) (sum_bern _)
  have hmono : ∀ u ≤ t, pulls M q j u ≤ pulls M q j t := by
    intro u hu
    unfold pulls
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hu) fun v _ _ =>
      Finset.sum_nonneg fun s _ => mul_nonneg (envState_nonneg hq0 hq1 v s) ENNReal.toReal_nonneg
  -- per-round comparison via Pinsker
  have hround : ∀ u ≤ t, ∑ s, envState M q' u s * (M.act u s j).toReal ≤
      ∑ s, envState M q u s * (M.act u s j).toReal + Real.sqrt (2 * (pulls M q j t * c)) := by
    intro u hu
    have hpin := pinsker (envState M q u) (envState M q' u) (envState_nonneg hq0 hq1 u)
      (envState_nonneg hq'0' hq'1' u) (envState_ac hq0 hq1 hq'0 hq'1 j hqq' u)
      (envState_sum hq0 hq1 u) (envState_sum hq'0' hq'1' u)
    have hkl := klv_envState_le hq0 hq1 hq'0 hq'1 j hqq' (M := M) u
    have hTV : ∑ s, |envState M q u s - envState M q' u s| ≤ Real.sqrt (2 * (pulls M q j t * c)) := by
      apply Real.le_sqrt_of_sq_le
      calc (∑ s, |envState M q u s - envState M q' u s|) ^ 2 ≤ 2 * klv (envState M q u) (envState M q' u) := hpin
        _ ≤ 2 * (pulls M q j u * c) := by linarith
        _ ≤ 2 * (pulls M q j t * c) := by nlinarith [hmono u hu]
    have : ∑ s, envState M q' u s * (M.act u s j).toReal - ∑ s, envState M q u s * (M.act u s j).toReal
        ≤ ∑ s, |envState M q u s - envState M q' u s| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← sub_mul]
      have ha : (M.act u s j).toReal ≤ 1 := by
        have := pmf_sum_toReal (M.act u s)
        have hle := Finset.single_le_sum (fun a _ => (ENNReal.toReal_nonneg : 0 ≤ (M.act u s a).toReal))
          (Finset.mem_univ j)
        linarith
      calc (envState M q' u s - envState M q u s) * (M.act u s j).toReal
          ≤ |envState M q' u s - envState M q u s| * (M.act u s j).toReal :=
            mul_le_mul_of_nonneg_right (le_abs_self _) ENNReal.toReal_nonneg
        _ ≤ |envState M q' u s - envState M q u s| * 1 :=
            mul_le_mul_of_nonneg_left ha (abs_nonneg _)
        _ = |envState M q u s - envState M q' u s| := by rw [mul_one, abs_sub_comm]
    linarith
  unfold pulls at *
  calc ∑ u ∈ Finset.range t, ∑ s, envState M q' u s * (M.act u s j).toReal
      ≤ ∑ u ∈ Finset.range t, (∑ s, envState M q u s * (M.act u s j).toReal +
          Real.sqrt (2 * ((∑ u ∈ Finset.range t, ∑ s, envState M q u s * (M.act u s j).toReal) * c))) :=
        Finset.sum_le_sum fun u hu => hround u (Finset.mem_range.1 hu).le
    _ = _ := by rw [Finset.sum_add_distrib]; simp

end KL

end Pool.P0044
