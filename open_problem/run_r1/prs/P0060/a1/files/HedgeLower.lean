import Pool.P0009.Hedge

/-!
# Hedge never beats the best fixed arm (and restarted Hedge never beats the piecewise minimum)

For P0009's exponential weights (`Pool.P0009.prob q η c`, prior `q > 0`, learning rate `η > 0`) and
**arbitrary real** losses `c` (no sign or range condition), the total expected loss of Hedge is at
least the mix-loss bound `-(1/η) log (Σ_j q_j e^{-η L_T j} / Σ_j q_j)`, hence at least the smallest
cumulative loss:

* `mix_le_hedge`: `-(log (W_T / W_0)) / η ≤ Σ_{t<T} ⟨p_t, c_t⟩`.
* `min_cum_le_hedge`: `∃ i, L_T i ≤ Σ_{t<T} ⟨p_t, c_t⟩`.
* `cum_le_hedge_of_le`: if every arm has cumulative loss at least `m`, Hedge's loss is at least `m`.
* `restart_sum_ge`: Hedge restarted at the breakpoints `u_0 < u_1 < … < u_K` (a fresh instance on
  each segment `[u_k, u_{k+1})`, possibly over a different arm set per segment) has total loss at least
  the sum over segments of the per-segment minimum.

Use (see PR.md): a reference that is "Hedge restarted at member entry times" cannot beat the
piecewise-minimum benchmark whose breakpoints are those entry times, so evicting an arm because it
is behind this reference certifies a chain cover in true losses.
-/

open Real Finset

namespace Pool.P0060

open Pool.P0009

variable {ι : Type*} [Fintype ι] {q : ι → ℝ} {η : ℝ}

/-- Expected loss of Hedge at round `t`. -/
noncomputable def hedgeLoss (q : ι → ℝ) (η : ℝ) (c : ℕ → ι → ℝ) (t : ℕ) : ℝ :=
  ∑ j, prob q η c t j * c t j

/-- One round: `log (W_{t+1} / W_t) ≥ -η ⟨p_t, c_t⟩` (Jensen for `exp`). -/
theorem log_weight_succ_ge [Nonempty ι] (hq : ∀ i, 0 < q i) (c : ℕ → ι → ℝ) (t : ℕ) :
    log (∑ j, weight q η c t j) - η * hedgeLoss q η c t ≤ log (∑ j, weight q η c (t + 1) j) := by
  set W := ∑ j, weight q η c t j with hW
  have hWpos : 0 < W := sum_weight_pos hq c t
  -- W_{t+1} = W * Σ_j p_t j e^{-η c_t j}
  have hsucc : ∑ j, weight q η c (t + 1) j = W * ∑ j, prob q η c t j * exp (-η * c t j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [weight_succ, prob, ← hW]
    field_simp
  -- Jensen: Σ p e^{-η c} ≥ e^{-η Σ p c}
  have hjensen : exp (-η * hedgeLoss q η c t) ≤ ∑ j, prob q η c t j * exp (-η * c t j) := by
    have hconv := (convexOn_exp).map_sum_le (t := Finset.univ) (w := fun j => prob q η c t j)
      (p := fun j => -η * c t j) (fun j _ => prob_nonneg hq c t j) (sum_prob hq c t)
      (fun j _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hconv
    have : ∑ j, prob q η c t j * (-η * c t j) = -η * hedgeLoss q η c t := by
      unfold hedgeLoss; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [this] at hconv
    exact hconv
  rw [hsucc, log_mul hWpos.ne' (lt_of_lt_of_le (exp_pos _) hjensen).ne']
  have := log_le_log (exp_pos _) hjensen
  rw [log_exp] at this
  linarith

/-- **Mix-loss lower bound.** `-(log W_T - log W_0)/η ≤ Σ_{t<T} ⟨p_t, c_t⟩` for arbitrary real losses. -/
theorem mix_le_hedge [Nonempty ι] (hq : ∀ i, 0 < q i) (hη : 0 < η) (c : ℕ → ι → ℝ) (T : ℕ) :
    -(log (∑ j, weight q η c T j) - log (∑ j, q j)) / η ≤ ∑ t ∈ range T, hedgeLoss q η c t := by
  have key : ∀ T, log (∑ j, q j) - η * ∑ t ∈ range T, hedgeLoss q η c t ≤
      log (∑ j, weight q η c T j) := by
    intro T
    induction T with
    | zero => simp [weight, cum]
    | succ T ih =>
      have := log_weight_succ_ge (η := η) hq c T
      rw [Finset.sum_range_succ]
      linarith
  rw [div_le_iff₀ hη]
  have := key T
  linarith

/-- If every arm has cumulative loss at least `m`, then Hedge's total loss is at least `m`. -/
theorem cum_le_hedge_of_le [Nonempty ι] (hq : ∀ i, 0 < q i) (hη : 0 < η) (c : ℕ → ι → ℝ) (T : ℕ)
    (m : ℝ) (hm : ∀ i, m ≤ cum c T i) : m ≤ ∑ t ∈ range T, hedgeLoss q η c t := by
  refine le_trans ?_ (mix_le_hedge hq hη c T)
  rw [le_div_iff₀ hη]
  have hsum : 0 < ∑ j, q j := Finset.sum_pos (fun j _ => (hq j)) Finset.univ_nonempty
  have hW : ∑ j, weight q η c T j ≤ (∑ j, q j) * exp (-η * m) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold weight
    refine mul_le_mul_of_nonneg_left ?_ (hq j).le
    rw [exp_le_exp]
    have := hm j
    nlinarith
  have hl := log_le_log (sum_weight_pos hq c T) hW
  rw [log_mul hsum.ne' (exp_pos _).ne', log_exp] at hl
  linarith

/-- **Hedge never beats the best fixed arm**: some arm's cumulative loss is at most Hedge's. -/
theorem min_cum_le_hedge [Nonempty ι] (hq : ∀ i, 0 < q i) (hη : 0 < η) (c : ℕ → ι → ℝ) (T : ℕ) :
    ∃ i, cum c T i ≤ ∑ t ∈ range T, hedgeLoss q η c t := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => cum c T i) Finset.univ_nonempty
  exact ⟨i, cum_le_hedge_of_le hq hη c T _ fun j => hi j (Finset.mem_univ j)⟩

/-- **Restarted Hedge never beats the piecewise minimum.** Segment `k` (for `k < K`) is the round range
`[u k, u (k+1))`, of length `len k = u (k+1) - u k`, on which a fresh Hedge instance runs over the arm
type `κ k` with prior `qk k` and the shifted losses `ck k` (in applications `ck k s i = c (u k + s) i`).
The total loss of the restarted algorithm is at least the sum over segments of the best arm of each
segment. -/
theorem restart_sum_ge (K : ℕ) (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    (qk : (k : ℕ) → κ k → ℝ) (hq : ∀ k i, 0 < qk k i) (hη : 0 < η)
    (ck : (k : ℕ) → ℕ → κ k → ℝ) (len : ℕ → ℕ) :
    ∃ choice : (k : ℕ) → κ k,
      ∑ k ∈ range K, cum (ck k) (len k) (choice k) ≤
        ∑ k ∈ range K, ∑ s ∈ range (len k), hedgeLoss (qk k) η (ck k) s := by
  classical
  have h : ∀ k, ∃ i : κ k, cum (ck k) (len k) i ≤ ∑ s ∈ range (len k), hedgeLoss (qk k) η (ck k) s :=
    fun k => min_cum_le_hedge (hq k) hη (ck k) (len k)
  refine ⟨fun k => (h k).choose, ?_⟩
  exact Finset.sum_le_sum fun k _ => (h k).choose_spec

/-- **Eviction against restarted Hedge certifies a cover.** On one segment: if an arm `x` is behind
Hedge by more than `θ`, then `x` is behind the best arm of the segment by more than `θ`. -/
theorem behind_hedge_imp_behind_min [Nonempty ι] (hq : ∀ i, 0 < q i) (hη : 0 < η)
    (c : ℕ → ι → ℝ) (T : ℕ) (x : ι) (θ : ℝ)
    (hx : ∑ t ∈ range T, hedgeLoss q η c t + θ < cum c T x) :
    ∃ i, cum c T i + θ < cum c T x := by
  obtain ⟨i, hi⟩ := min_cum_le_hedge hq hη c T
  exact ⟨i, by linarith⟩

end Pool.P0060
