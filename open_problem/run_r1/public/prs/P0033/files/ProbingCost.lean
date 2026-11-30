import Pool.Prelude

/-!
# Summation by parts for non-increasing probe rates

Deterministic lemmas for adaptive probing schedules.
* `abel_nonpos`: if `r` is nonnegative and non-increasing and `x 0 = 0`, `x t ≤ 0` for all `t`, then
  `Σ_{t<N} r t · (x (t+1) - x t) ≤ 0`.
* `sum_rate_mul_incr_le_runningMax`: if `M` is a running maximum of `G` (`G t ≤ M t`, `M` non-decreasing,
  `M 0 = G 0`) and `φ` is non-increasing and nonnegative, then the rate `r t = φ (M t)` satisfies
  `Σ_{t<N} r t · (G (t+1) - G t) ≤ Σ_{t<N} r t · (M (t+1) - M t)`.
* `sum_rate_mul_runningMax_incr_le`: telescoping bound by any `Ψ` with `φ a · (b - a) ≤ Ψ b - Ψ a` on increments.
-/

open Finset

namespace Pool.P0033

/-- Summation by parts, sharp form: `Σ_{t ≤ N} r t (x (t+1) - x t) ≤ r N · x (N+1)`. -/
lemma abel_le (r x : ℕ → ℝ) (hr : ∀ t, r (t + 1) ≤ r t) (hx0 : x 0 = 0) (hx : ∀ t, x t ≤ 0) :
    ∀ N, ∑ t ∈ range (N + 1), r t * (x (t + 1) - x t) ≤ r N * x (N + 1) := by
  intro N
  induction N with
  | zero => simp [hx0]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 : (r N - r (N + 1)) * x (N + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hr N)) (hx (N + 1))
    nlinarith

/-- **Summation by parts for non-increasing nonnegative rates.** -/
lemma abel_nonpos (r x : ℕ → ℝ) (hr0 : ∀ t, 0 ≤ r t) (hr : ∀ t, r (t + 1) ≤ r t) (hx0 : x 0 = 0)
    (hx : ∀ t, x t ≤ 0) (N : ℕ) : ∑ t ∈ range N, r t * (x (t + 1) - x t) ≤ 0 := by
  cases N with
  | zero => simp
  | succ N =>
    exact (abel_le r x hr hx0 hx N).trans (mul_nonpos_of_nonneg_of_nonpos (hr0 N) (hx (N + 1)))

/-- Rates that are a non-increasing function of a running maximum pay at most the increments of the maximum. -/
lemma sum_rate_mul_incr_le_runningMax (φ : ℝ → ℝ) (hφ0 : ∀ u, 0 ≤ φ u) (hφ : Antitone φ)
    (G M : ℕ → ℝ) (hGM : ∀ t, G t ≤ M t) (hM : Monotone M) (h0 : M 0 = G 0) (N : ℕ) :
    ∑ t ∈ range N, φ (M t) * (G (t + 1) - G t) ≤ ∑ t ∈ range N, φ (M t) * (M (t + 1) - M t) := by
  have key := abel_nonpos (fun t => φ (M t)) (fun t => G t - M t) (fun t => hφ0 _)
    (fun t => hφ (hM (Nat.le_succ t))) (by simp [h0]) (fun t => sub_nonpos.2 (hGM t)) N
  have : ∑ t ∈ range N, φ (M t) * (G (t + 1) - G t) - ∑ t ∈ range N, φ (M t) * (M (t + 1) - M t) =
      ∑ t ∈ range N, φ (M t) * ((G (t + 1) - M (t + 1)) - (G t - M t)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  linarith

/-- Telescoping bound for the running-maximum increments. -/
lemma sum_rate_mul_runningMax_incr_le (φ Ψ : ℝ → ℝ) (M : ℕ → ℝ)
    (hΨ : ∀ t, φ (M t) * (M (t + 1) - M t) ≤ Ψ (M (t + 1)) - Ψ (M t)) (N : ℕ) :
    ∑ t ∈ range N, φ (M t) * (M (t + 1) - M t) ≤ Ψ (M N) - Ψ (M 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    linarith [hΨ N]

end Pool.P0033

namespace Pool.P0033

open Real

/-- The exponentially decaying rate profile: `A` below `θ`, then `A·e^{-η(u-θ)}`. -/
noncomputable def expRate (A η θ : ℝ) (u : ℝ) : ℝ := A * exp (-η * max (u - θ) 0)

/-- Its (scaled) antiderivative `Ψ`. -/
noncomputable def expPot (A η θ c : ℝ) (u : ℝ) : ℝ :=
  A * exp (η * c) * (min u θ - exp (-η * max (u - θ) 0) / η)

lemma expRate_antitone {A η θ : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η) : Antitone (expRate A η θ) := by
  intro u v huv
  unfold expRate
  apply mul_le_mul_of_nonneg_left _ hA
  apply exp_le_exp.2
  have : max (u - θ) 0 ≤ max (v - θ) 0 := max_le_max (by linarith) le_rfl
  nlinarith

lemma expRate_nonneg {A η θ : ℝ} (hA : 0 ≤ A) (u : ℝ) : 0 ≤ expRate A η θ u :=
  mul_nonneg hA (exp_pos _).le

/-- Increment inequality: for `a ≤ b ≤ a + c`, `φ a · (b - a) ≤ Ψ b - Ψ a`. -/
lemma expRate_mul_le_expPot {A η θ c : ℝ} (hA : 0 ≤ A) (hη : 0 < η) {a b : ℝ} (hab : a ≤ b)
    (hbc : b ≤ a + c) :
    expRate A η θ a * (b - a) ≤ expPot A η θ c b - expPot A η θ c a := by
  unfold expRate expPot
  have hc : 0 ≤ c := by linarith
  -- φ(a) ≤ e^{ηc} φ(u) for every u ∈ [a, b]; we use it at the relevant points.
  set E := exp (η * c)
  have hE1 : 1 ≤ E := one_le_exp (by positivity)
  -- key exponential facts
  have hmono : max (a - θ) 0 ≤ max (b - θ) 0 := max_le_max (by linarith) le_rfl
  have hdiff : max (b - θ) 0 - max (a - θ) 0 ≤ b - a := by
    rcases le_total (a - θ) 0 with h1 | h1 <;> rcases le_total (b - θ) 0 with h2 | h2 <;>
      simp only [max_eq_right h1, max_eq_left h1, max_eq_right h2, max_eq_left h2] <;> linarith
  set pa := max (a - θ) 0
  set pb := max (b - θ) 0
  -- e^{-η pa} ≤ E · e^{-η pb}
  have hdecay : exp (-η * pa) ≤ E * exp (-η * pb) := by
    rw [← exp_add]; apply exp_le_exp.2; nlinarith
  rcases le_total b θ with hbθ | hbθ
  · -- both below θ: pa = pb = 0, min = identity
    have ha : a ≤ θ := hab.trans hbθ
    have hpa : pa = 0 := max_eq_right (by linarith)
    have hpb : pb = 0 := max_eq_right (by linarith)
    rw [hpa, hpb, min_eq_left hbθ, min_eq_left ha]
    simp only [mul_zero, exp_zero, mul_one]
    nlinarith [mul_nonneg hA (sub_nonneg.2 hE1), sub_nonneg.2 hab]
  · rcases le_total a θ with haθ | haθ
    · -- a ≤ θ ≤ b
      have hpa : pa = 0 := max_eq_right (by linarith)
      have hpb : pb = b - θ := max_eq_left (by linarith)
      rw [hpa, min_eq_right hbθ, min_eq_left haθ]
      simp only [mul_zero, exp_zero, mul_one]
      -- need: A (b - a) ≤ A E ((θ - e^{-η pb}/η) - (a - 1/η))
      --     = A E ((θ - a) + (1 - e^{-η pb})/η), and (1 - e^{-x})/η ≥ e^{-x}(b-θ) ... use e^{-η pb} ≥ ...
      have h1 : (b - θ) * exp (-η * pb) ≤ (1 - exp (-η * pb)) / η := by
        rw [le_div_iff₀ hη]
        have hx := add_one_le_exp (η * pb)
        have hpos : 0 < exp (-η * pb) := exp_pos _
        have hinv : exp (η * pb) * exp (-η * pb) = 1 := by rw [← exp_add]; simp
        have hbp : b - θ = pb := hpb.symm
        rw [hbp]
        nlinarith [mul_le_mul_of_nonneg_left hx hpos.le]
      have h2 : 1 ≤ E * exp (-η * pb) := by
        have := hdecay; rw [hpa] at this; simpa using this
      -- A(b-a) = A(θ-a) + A(b-θ) ≤ A E (θ - a) + A E e^{-η pb}(b-θ)·... 
      have h3 : A * (b - θ) ≤ A * E * ((1 - exp (-η * pb)) / η) := by
        have hbθ' : 0 ≤ b - θ := by linarith
        calc A * (b - θ) ≤ A * ((E * exp (-η * pb)) * (b - θ)) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hbθ' h2) hA
          _ = A * E * ((b - θ) * exp (-η * pb)) := by ring
          _ ≤ A * E * ((1 - exp (-η * pb)) / η) :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg hA (by linarith))
      have h4 : A * (θ - a) ≤ A * E * (θ - a) := by
        nlinarith [mul_nonneg (mul_nonneg hA (sub_nonneg.2 haθ)) (sub_nonneg.2 hE1)]
      have : A * E * (θ - exp (-η * pb) / η) - A * E * (a - 1 / η) =
          A * E * (θ - a) + A * E * ((1 - exp (-η * pb)) / η) := by ring
      rw [this]
      nlinarith
    · -- θ ≤ a ≤ b
      have hpa : pa = a - θ := max_eq_left (by linarith)
      have hpb : pb = b - θ := max_eq_left (by linarith)
      rw [min_eq_right hbθ, min_eq_right haθ]
      -- need: A e^{-η pa}(b-a) ≤ A E (e^{-η pa} - e^{-η pb})/η
      have hkey : exp (-η * pa) * (b - a) ≤ E * ((exp (-η * pa) - exp (-η * pb)) / η) := by
        -- e^{-η pa} - e^{-η pb} = e^{-η pb}(e^{η(pb - pa)} - 1) ≥ e^{-η pb} η (pb - pa) = e^{-η pb} η (b - a)
        have hd : pb - pa = b - a := by rw [hpa, hpb]; ring
        have hx := add_one_le_exp (η * (pb - pa))
        have hsplit : exp (-η * pa) = exp (-η * pb) * exp (η * (pb - pa)) := by
          rw [← exp_add]; congr 1; ring
        have hq : η * (b - a) * exp (-η * pb) ≤ exp (-η * pa) - exp (-η * pb) := by
          rw [hsplit, hd] at *
          have hpos := exp_pos (-η * pb)
          nlinarith [mul_le_mul_of_nonneg_left hx hpos.le]
        rw [mul_div_assoc', le_div_iff₀ hη]
        have hba : 0 ≤ b - a := by linarith
        calc exp (-η * pa) * (b - a) * η ≤ (E * exp (-η * pb)) * (b - a) * η := by
              apply mul_le_mul_of_nonneg_right _ hη.le
              exact mul_le_mul_of_nonneg_right hdecay hba
          _ = E * (η * (b - a) * exp (-η * pb)) := by ring
          _ ≤ E * (exp (-η * pa) - exp (-η * pb)) :=
              mul_le_mul_of_nonneg_left hq (by linarith)
      have h5 := mul_le_mul_of_nonneg_left hkey hA
      have : A * E * (θ - exp (-η * pb) / η) - A * E * (θ - exp (-η * pa) / η) =
          A * (E * ((exp (-η * pa) - exp (-η * pb)) / η)) := by ring
      rw [this]
      calc A * exp (-η * pa) * (b - a) = A * (exp (-η * pa) * (b - a)) := by ring
        _ ≤ _ := h5

/-- **Running-maximum bound, exponential profile** (deterministic). Let `M` be a running maximum of a real sequence
`G` (`G ≤ M`, `M` non-decreasing, `M 0 = G 0`) with increments at most `c`. If the weight at time `t` is
`A·e^{-η(M t - θ)⁺}`, a function of the running maximum of *the same* `G`, then
`Σ_{t<N} weight t · (G (t+1) - G t) ≤ A e^{ηc} (min (M N) θ - min (M 0) θ + 1/η)`.
This is a pathwise inequality about given sequences. It bounds an algorithm's probing cost only when `G` is the
sequence whose increments define that cost and the rates are computed from the running maximum of that same `G`. If
the rates are computed from an estimated gap while the cost uses true gaps, the lemma does not apply directly. -/
theorem probing_cost_le {A η θ c : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (G M : ℕ → ℝ) (hGM : ∀ t, G t ≤ M t)
    (hM : Monotone M) (h0 : M 0 = G 0) (hc : ∀ t, M (t + 1) ≤ M t + c) (N : ℕ) :
    ∑ t ∈ range N, expRate A η θ (M t) * (G (t + 1) - G t) ≤
      A * exp (η * c) * (min (M N) θ - min (M 0) θ + 1 / η) := by
  have h1 := sum_rate_mul_incr_le_runningMax (expRate A η θ) (expRate_nonneg hA)
    (expRate_antitone hA hη.le) G M hGM hM h0 N
  have h2 := sum_rate_mul_runningMax_incr_le (expRate A η θ) (expPot A η θ c) M
    (fun t => expRate_mul_le_expPot hA hη (hM (Nat.le_succ t)) (hc t)) N
  have h3 : expPot A η θ c (M N) - expPot A η θ c (M 0) ≤
      A * exp (η * c) * (min (M N) θ - min (M 0) θ + 1 / η) := by
    unfold expPot
    have hAE : 0 ≤ A * exp (η * c) := mul_nonneg hA (exp_pos _).le
    have hb : 0 ≤ exp (-η * max (M N - θ) 0) / η := div_nonneg (exp_pos _).le hη.le
    have ha : exp (-η * max (M 0 - θ) 0) / η ≤ 1 / η := by
      apply div_le_div_of_nonneg_right _ hη.le
      apply exp_le_one_iff.2
      have : 0 ≤ max (M 0 - θ) 0 := le_max_right _ _
      nlinarith
    have : (min (M N) θ - exp (-η * max (M N - θ) 0) / η) - (min (M 0) θ - exp (-η * max (M 0 - θ) 0) / η) ≤
        min (M N) θ - min (M 0) θ + 1 / η := by linarith
    calc A * exp (η * c) * (min (M N) θ - exp (-η * max (M N - θ) 0) / η) -
          A * exp (η * c) * (min (M 0) θ - exp (-η * max (M 0 - θ) 0) / η)
        = A * exp (η * c) * ((min (M N) θ - exp (-η * max (M N - θ) 0) / η) -
            (min (M 0) θ - exp (-η * max (M 0 - θ) 0) / η)) := by ring
      _ ≤ A * exp (η * c) * (min (M N) θ - min (M 0) θ + 1 / η) := mul_le_mul_of_nonneg_left this hAE
  linarith

/-- Per-arm form of `probing_cost_le`: if moreover `0 ≤ M 0` and `0 ≤ θ`, the sum is at most `A e^{ηc} (θ + 1/η)`. -/
theorem probing_cost_le_of_nonneg {A η θ c : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (hθ : 0 ≤ θ) (G M : ℕ → ℝ)
    (hGM : ∀ t, G t ≤ M t) (hM : Monotone M) (h0 : M 0 = G 0) (hM0 : 0 ≤ M 0)
    (hc : ∀ t, M (t + 1) ≤ M t + c) (N : ℕ) :
    ∑ t ∈ range N, expRate A η θ (M t) * (G (t + 1) - G t) ≤ A * exp (η * c) * (θ + 1 / η) := by
  have h := probing_cost_le (θ := θ) hA hη G M hGM hM h0 hc N
  have hAE : 0 ≤ A * exp (η * c) := mul_nonneg hA (exp_pos _).le
  have h1 : min (M N) θ ≤ θ := min_le_right _ _
  have h2 : 0 ≤ min (M 0) θ := le_min hM0 hθ
  have : min (M N) θ - min (M 0) θ + 1 / η ≤ θ + 1 / η := by linarith
  exact h.trans (mul_le_mul_of_nonneg_left this hAE)

end Pool.P0033
