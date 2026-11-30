import Pool.Prelude

/-!
# Exponential weights (Hedge): deterministic regret inequalities

For a finite set of experts `ι`, a prior `ρ`, a learning rate `η > 0` and real losses `ℓ t i`,
Hedge plays `p t i ∝ ρ i * exp (-η * L t i)`, where `L t i = ∑_{s<t} ℓ s i`.
-/

open Real Finset

namespace Pool.P0011

variable {ι : Type*} [Fintype ι]

/-- Cumulative loss of expert `i` over the rounds `0, …, t-1`. -/
def cumL (ℓ : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ := ∑ s ∈ range t, ℓ s i

/-- Unnormalized weights. -/
noncomputable def weight (ρ : ι → ℝ) (η : ℝ) (ℓ : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ :=
  ρ i * exp (-η * cumL ℓ t i)

/-- Total weight (the potential). -/
noncomputable def potential (ρ : ι → ℝ) (η : ℝ) (ℓ : ℕ → ι → ℝ) (t : ℕ) : ℝ :=
  ∑ i, weight ρ η ℓ t i

/-- Hedge distribution at round `t`. -/
noncomputable def prob (ρ : ι → ℝ) (η : ℝ) (ℓ : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ :=
  weight ρ η ℓ t i / potential ρ η ℓ t

/-- Expected loss of Hedge at round `t`. -/
noncomputable def hedgeLoss (ρ : ι → ℝ) (η : ℝ) (ℓ : ℕ → ι → ℝ) (t : ℕ) : ℝ :=
  ∑ i, prob ρ η ℓ t i * ℓ t i

variable {ρ : ι → ℝ} {η : ℝ} {ℓ : ℕ → ι → ℝ}

omit [Fintype ι] in
lemma cumL_zero (ℓ : ℕ → ι → ℝ) (i : ι) : cumL ℓ 0 i = 0 := by simp [cumL]

omit [Fintype ι] in
lemma cumL_succ (ℓ : ℕ → ι → ℝ) (t : ℕ) (i : ι) : cumL ℓ (t + 1) i = cumL ℓ t i + ℓ t i := by
  simp [cumL, sum_range_succ]

omit [Fintype ι] in
lemma weight_nonneg (hρ : ∀ i, 0 ≤ ρ i) (t : ℕ) (i : ι) : 0 ≤ weight ρ η ℓ t i :=
  mul_nonneg (hρ i) (exp_pos _).le

lemma potential_pos (hρ : ∀ i, 0 ≤ ρ i) (hρ1 : 0 < ∑ i, ρ i) (t : ℕ) :
    0 < potential ρ η ℓ t := by
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (Finset.sum_const_zero.trans_lt hρ1)
  calc 0 < weight ρ η ℓ t j := mul_pos hj (exp_pos _)
    _ ≤ potential ρ η ℓ t :=
      Finset.single_le_sum (fun i _ => weight_nonneg hρ t i) (Finset.mem_univ j)

lemma potential_zero (ρ : ι → ℝ) (η : ℝ) (ℓ : ℕ → ι → ℝ) :
    potential ρ η ℓ 0 = ∑ i, ρ i := by
  simp [potential, weight, cumL_zero]

lemma prob_nonneg (hρ : ∀ i, 0 ≤ ρ i) (hρ1 : 0 < ∑ i, ρ i) (t : ℕ) (i : ι) :
    0 ≤ prob ρ η ℓ t i :=
  div_nonneg (weight_nonneg hρ t i) (potential_pos hρ hρ1 t).le

lemma sum_prob (hρ : ∀ i, 0 ≤ ρ i) (hρ1 : 0 < ∑ i, ρ i) (t : ℕ) :
    ∑ i, prob ρ η ℓ t i = 1 := by
  simp only [prob, ← Finset.sum_div]
  exact div_self (potential_pos hρ hρ1 t).ne'

/-- One step of the potential: `Φ (t+1) = Φ t * ∑ i, p t i * exp (-η ℓ t i)`. -/
lemma potential_succ (hρ : ∀ i, 0 ≤ ρ i) (hρ1 : 0 < ∑ i, ρ i) (t : ℕ) :
    potential ρ η ℓ (t + 1) =
      potential ρ η ℓ t * ∑ i, prob ρ η ℓ t i * exp (-η * ℓ t i) := by
  have hΦ := (potential_pos (η := η) (ℓ := ℓ) hρ hρ1 t).ne'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : potential ρ η ℓ t * (prob ρ η ℓ t i * exp (-η * ℓ t i)) =
      weight ρ η ℓ t i * exp (-η * ℓ t i) := by
    rw [prob]; field_simp
  rw [h1, weight, weight, cumL_succ, mul_add, Real.exp_add]
  ring

/-- Lower bound of one step (Jensen). -/
lemma log_potential_succ_ge (hρ : ∀ i, 0 ≤ ρ i) (hρ1 : 0 < ∑ i, ρ i) (t : ℕ) :
    Real.log (potential ρ η ℓ t) - η * hedgeLoss ρ η ℓ t ≤
      Real.log (potential ρ η ℓ (t + 1)) := by
  have hΦ := potential_pos (η := η) (ℓ := ℓ) hρ hρ1 t
  have hJ : exp (∑ i, prob ρ η ℓ t i * (-η * ℓ t i)) ≤
      ∑ i, prob ρ η ℓ t i * exp (-η * ℓ t i) := by
    have := (convexOn_exp).map_sum_le (t := Finset.univ) (w := prob ρ η ℓ t)
      (p := fun i => -η * ℓ t i) (fun i _ => prob_nonneg hρ hρ1 t i) (sum_prob hρ hρ1 t)
      (fun i _ => Set.mem_univ _)
    simpa [smul_eq_mul] using this
  have hS : 0 < ∑ i, prob ρ η ℓ t i * exp (-η * ℓ t i) := (exp_pos _).trans_le hJ
  rw [potential_succ hρ hρ1 t, Real.log_mul hΦ.ne' hS.ne']
  have : -η * hedgeLoss ρ η ℓ t ≤ Real.log (∑ i, prob ρ η ℓ t i * exp (-η * ℓ t i)) := by
    rw [Real.le_log_iff_exp_le hS]
    convert hJ using 2
    rw [hedgeLoss, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- `exp (-x) ≤ 1 - x + x²/2` for `x ≥ 0`. -/
lemma exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  calc (exp x)⁻¹ ≤ (1 + x + x ^ 2 / 2)⁻¹ := inv_anti₀ hpos h1
    _ ≤ 1 - x + x ^ 2 / 2 := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith [sq_nonneg (x ^ 2)]

/-- Upper bound of one step, for nonnegative losses. -/
lemma log_potential_succ_le (hρ : ∀ i, 0 ≤ ρ i) (hρ1 : 0 < ∑ i, ρ i) (hη : 0 ≤ η)
    (hℓ : ∀ t i, 0 ≤ ℓ t i) (t : ℕ) :
    Real.log (potential ρ η ℓ (t + 1)) ≤ Real.log (potential ρ η ℓ t) - η * hedgeLoss ρ η ℓ t +
      η ^ 2 / 2 * ∑ i, prob ρ η ℓ t i * ℓ t i ^ 2 := by
  have hΦ := potential_pos (η := η) (ℓ := ℓ) hρ hρ1 t
  have hS : 0 < ∑ i, prob ρ η ℓ t i * exp (-η * ℓ t i) := by
    have h2 := potential_pos (η := η) (ℓ := ℓ) hρ hρ1 (t + 1)
    rw [potential_succ hρ hρ1 t] at h2
    exact pos_of_mul_pos_right h2 hΦ.le
  have hQ : ∑ i, prob ρ η ℓ t i * exp (-η * ℓ t i) ≤
      1 - η * hedgeLoss ρ η ℓ t + η ^ 2 / 2 * ∑ i, prob ρ η ℓ t i * ℓ t i ^ 2 := by
    calc ∑ i, prob ρ η ℓ t i * exp (-η * ℓ t i)
        ≤ ∑ i, prob ρ η ℓ t i * (1 - η * ℓ t i + (η * ℓ t i) ^ 2 / 2) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
            (prob_nonneg hρ hρ1 t i)
          have := exp_neg_le_quadratic (mul_nonneg hη (hℓ t i))
          simpa [neg_mul] using this
      _ = (∑ i, prob ρ η ℓ t i) - η * hedgeLoss ρ η ℓ t +
            η ^ 2 / 2 * ∑ i, prob ρ η ℓ t i * ℓ t i ^ 2 := by
          rw [hedgeLoss, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_prob hρ hρ1 t]
  rw [potential_succ hρ hρ1 t, Real.log_mul hΦ.ne' hS.ne']
  have := Real.log_le_sub_one_of_pos hS
  linarith

/-- Telescoped lower bound on the potential. -/
lemma log_potential_ge (hρ : ∀ i, 0 ≤ ρ i) (hρ1 : 0 < ∑ i, ρ i) (T : ℕ) :
    Real.log (∑ i, ρ i) - η * ∑ t ∈ range T, hedgeLoss ρ η ℓ t ≤
      Real.log (potential ρ η ℓ T) := by
  induction T with
  | zero => simp [potential_zero]
  | succ T ih =>
    have := log_potential_succ_ge (η := η) (ℓ := ℓ) hρ hρ1 T
    rw [sum_range_succ]
    linarith

/-- Telescoped upper bound on the potential (nonnegative losses). -/
lemma log_potential_le (hρ : ∀ i, 0 ≤ ρ i) (hρ1 : 0 < ∑ i, ρ i) (hη : 0 ≤ η)
    (hℓ : ∀ t i, 0 ≤ ℓ t i) (T : ℕ) :
    Real.log (potential ρ η ℓ T) ≤ Real.log (∑ i, ρ i) - η * ∑ t ∈ range T, hedgeLoss ρ η ℓ t +
      η ^ 2 / 2 * ∑ t ∈ range T, ∑ i, prob ρ η ℓ t i * ℓ t i ^ 2 := by
  induction T with
  | zero => simp [potential_zero]
  | succ T ih =>
    have := log_potential_succ_le hρ hρ1 hη hℓ T
    rw [sum_range_succ, sum_range_succ]
    linarith

/-- **Hedge regret bound** (second-order form, nonnegative losses): for every expert `i` with
positive prior weight, the total expected loss of Hedge exceeds the loss of `i` by at most
`log (1 / ρ i) / η + (η / 2) ∑_t ∑_j p t j * ℓ t j ^ 2`. -/
theorem hedge_regret_le (hρ : ∀ i, 0 ≤ ρ i) (hρ1 : ∑ i, ρ i = 1) (hη : 0 < η)
    (hℓ : ∀ t i, 0 ≤ ℓ t i) (T : ℕ) (i : ι) (hi : 0 < ρ i) :
    ∑ t ∈ range T, hedgeLoss ρ η ℓ t ≤ cumL ℓ T i + Real.log (1 / ρ i) / η +
      η / 2 * ∑ t ∈ range T, ∑ j, prob ρ η ℓ t j * ℓ t j ^ 2 := by
  have hρ1' : 0 < ∑ i, ρ i := by rw [hρ1]; exact one_pos
  have hup := log_potential_le hρ hρ1' hη.le hℓ T
  rw [hρ1, Real.log_one] at hup
  have hlow : Real.log (ρ i) - η * cumL ℓ T i ≤ Real.log (potential ρ η ℓ T) := by
    have hw : weight ρ η ℓ T i ≤ potential ρ η ℓ T :=
      Finset.single_le_sum (fun j _ => weight_nonneg hρ T j) (Finset.mem_univ i)
    have hwpos : 0 < weight ρ η ℓ T i := mul_pos hi (exp_pos _)
    have := Real.log_le_log hwpos hw
    rw [weight, Real.log_mul hi.ne' (exp_pos _).ne', Real.log_exp] at this
    linarith
  have hlog : Real.log (1 / ρ i) = - Real.log (ρ i) := by
    rw [one_div, Real.log_inv]
  rw [hlog]
  have key : η * ∑ t ∈ range T, hedgeLoss ρ η ℓ t ≤
      η * (cumL ℓ T i + -Real.log (ρ i) / η +
        η / 2 * ∑ t ∈ range T, ∑ j, prob ρ η ℓ t j * ℓ t j ^ 2) := by
    rw [mul_add, mul_add, mul_div_cancel₀ _ hη.ne']
    nlinarith
  exact le_of_mul_le_mul_left key hη

/-- **Hedge never beats the best expert** (any real losses, any probability prior): the total
expected loss of Hedge is at least `-(1/η) log ∑ i, ρ i exp (-η L T i)`, hence at least the
smallest cumulative loss. -/
theorem neg_log_potential_le_hedge (hρ : ∀ i, 0 ≤ ρ i) (hρ1 : ∑ i, ρ i = 1) (hη : 0 < η)
    (T : ℕ) :
    -Real.log (potential ρ η ℓ T) / η ≤ ∑ t ∈ range T, hedgeLoss ρ η ℓ t := by
  have hρ1' : 0 < ∑ i, ρ i := by rw [hρ1]; exact one_pos
  have h := log_potential_ge (η := η) (ℓ := ℓ) hρ hρ1' T
  rw [hρ1, Real.log_one] at h
  rw [div_le_iff₀ hη]
  linarith

theorem exists_cumL_le_hedge (hρ : ∀ i, 0 ≤ ρ i) (hρ1 : ∑ i, ρ i = 1) (hη : 0 < η) (T : ℕ) :
    ∃ i, cumL ℓ T i ≤ ∑ t ∈ range T, hedgeLoss ρ η ℓ t := by
  have hρ1' : 0 < ∑ i, ρ i := by rw [hρ1]; exact one_pos
  obtain ⟨j, -, -⟩ := Finset.exists_lt_of_sum_lt (Finset.sum_const_zero.trans_lt hρ1')
  have : Nonempty ι := ⟨j⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => cumL ℓ T i)
    Finset.univ_nonempty
  refine ⟨i, ?_⟩
  refine le_trans ?_ (neg_log_potential_le_hedge hρ hρ1 hη T)
  rw [le_div_iff₀ hη]
  have hΦ : potential ρ η ℓ T ≤ exp (-η * cumL ℓ T i) := by
    calc potential ρ η ℓ T ≤ ∑ j, ρ j * exp (-η * cumL ℓ T i) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hρ j)
          rw [Real.exp_le_exp]
          have := hi j (Finset.mem_univ j)
          nlinarith
      _ = exp (-η * cumL ℓ T i) := by rw [← Finset.sum_mul, hρ1, one_mul]
  have := Real.log_le_log (potential_pos hρ hρ1' T) hΦ
  rw [Real.log_exp] at this
  linarith

end Pool.P0011

namespace Pool.P0011

variable {ι : Type*} [Fintype ι] {η : ℝ} {ℓ : ℕ → ι → ℝ}

/-- The uniform prior. -/
noncomputable def unif (ι : Type*) [Fintype ι] : ι → ℝ := fun _ => 1 / (Fintype.card ι : ℝ)

/-- **Hedge with the uniform prior, losses in `[0,1]`:** regret against every expert is at most
`log |ι| / η + η T / 2`. -/
theorem hedge_unif_regret_le [Nonempty ι] (hη : 0 < η) (hℓ0 : ∀ t i, 0 ≤ ℓ t i)
    (hℓ1 : ∀ t i, ℓ t i ≤ 1) (T : ℕ) (i : ι) :
    ∑ t ∈ Finset.range T, hedgeLoss (unif ι) η ℓ t ≤
      cumL ℓ T i + Real.log (Fintype.card ι) / η + η * T / 2 := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hρ : ∀ j, 0 ≤ unif ι j := fun j => by unfold unif; positivity
  have hρ1 : ∑ j, unif ι j = 1 := by
    simp only [unif, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hi : 0 < unif ι i := by unfold unif; positivity
  have h := hedge_regret_le hρ hρ1 hη hℓ0 T i hi
  have hlog : Real.log (1 / unif ι i) = Real.log (Fintype.card ι) := by
    simp [unif]
  have hsq : ∑ t ∈ Finset.range T, ∑ j, prob (unif ι) η ℓ t j * ℓ t j ^ 2 ≤ T := by
    calc ∑ t ∈ Finset.range T, ∑ j, prob (unif ι) η ℓ t j * ℓ t j ^ 2
        ≤ ∑ t ∈ Finset.range T, ∑ j, prob (unif ι) η ℓ t j := by
          refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun j _ => ?_
          have hp := prob_nonneg (η := η) (ℓ := ℓ) hρ (by rw [hρ1]; exact one_pos) t j
          have h2 : ℓ t j ^ 2 ≤ 1 := by
            have := hℓ0 t j; have := hℓ1 t j; nlinarith
          nlinarith
      _ = T := by
          rw [Finset.sum_congr rfl fun t _ => sum_prob hρ (by rw [hρ1]; exact one_pos) t]
          simp
  rw [hlog] at h
  have : η / 2 * ∑ t ∈ Finset.range T, ∑ j, prob (unif ι) η ℓ t j * ℓ t j ^ 2 ≤ η * T / 2 := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ η / 2)
    linarith
  linarith

end Pool.P0011
