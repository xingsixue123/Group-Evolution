import Pool.P0009.Hedge

/-!
# Fixed-share Hedge: regret on every interval against every arm

Deterministic, pathwise. Finite nonempty arm set `ι` with `K = |ι|`, learning rate `η > 0`, share rate `0 < β < 1`,
arbitrary nonnegative losses `c t i` (for instance importance-weighted estimates, chosen adaptively). Weights:

  `w 0 i = 1`,
  `w (t+1) i = (1 - β) · w t i · exp(-η c t i) + (β / K) · Σ_j w t j · exp(-η c t j)`,

and `p t i = w t i / Σ_j w t j`. For every interval `[u, v)` and every arm `f`:

  `Σ_{t ∈ [u,v)} (⟨p t, c t⟩ - c t f) ≤ (log (K/β) + (v - u) · log (1/(1-β))) / η + (η/2) Σ_{t ∈ [u,v)} ⟨p t, (c t)²⟩`

(`fixedShare_interval_regret`; the simpler form `(log (K/β) + 2βd)/η` for `β ≤ 1/2` is
`fixedShare_interval_regret'`).

For losses in `[0, 1]` the local-norm term is at most `d` pathwise, so the bound becomes
`(log (K/β) + 2βd)/η + η d/2` (`fixedShare_interval_regret_bounded`). With `β = 1/(2T)`, `d ≤ B ≤ T` and
`η = √(log (2KT)/B)` this is `O(√(B log (KT)))` on every interval of length at most `B`. For importance-weighted
bandit estimates `c`, the local-norm term `Σ_t ⟨p_t, c_t²⟩` is bounded only in expectation (by `K d`). The
bandit-style rate `Õ(√(K B))` therefore needs a separate expectation argument, which is NOT proved here.
-/

open Real Finset

namespace Pool.P0025

variable {ι : Type*} [Fintype ι]

/-- Fixed-share weights. -/
noncomputable def fsw (β η : ℝ) (c : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => fun _ => 1
  | t + 1 => fun i =>
    (1 - β) * (fsw β η c t i * exp (-η * c t i)) +
      β / Fintype.card ι * ∑ j, fsw β η c t j * exp (-η * c t j)

/-- Total weight. -/
noncomputable def W (β η : ℝ) (c : ℕ → ι → ℝ) (t : ℕ) : ℝ := ∑ j, fsw β η c t j

/-- The fixed-share distribution. -/
noncomputable def prob (β η : ℝ) (c : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ := fsw β η c t i / W β η c t

variable {β η : ℝ}

lemma fsw_pos [Nonempty ι] (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (c : ℕ → ι → ℝ) :
    ∀ t i, 0 < fsw β η c t i := by
  intro t
  induction t with
  | zero => intro i; simp [fsw]
  | succ t ih =>
    intro i
    have hK : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hS : 0 < ∑ j, fsw β η c t j * exp (-η * c t j) :=
      Finset.sum_pos (fun j _ => mul_pos (ih j) (exp_pos _)) Finset.univ_nonempty
    have h1 : 0 < fsw β η c t i * exp (-η * c t i) := mul_pos (ih i) (exp_pos _)
    simp only [fsw]
    rcases eq_or_lt_of_le hβ0 with h | h
    · subst h; simpa using h1
    · have : 0 < β / Fintype.card ι * ∑ j, fsw β η c t j * exp (-η * c t j) :=
        mul_pos (div_pos h hK) hS
      nlinarith [mul_nonneg (sub_nonneg.2 hβ1) h1.le]

lemma W_pos [Nonempty ι] (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (c : ℕ → ι → ℝ) (t : ℕ) :
    0 < W β η c t :=
  Finset.sum_pos (fun j _ => fsw_pos hβ0 hβ1 c t j) Finset.univ_nonempty

/-- Sharing conserves the total weight. -/
lemma W_succ [Nonempty ι] (c : ℕ → ι → ℝ) (t : ℕ) :
    W β η c (t + 1) = ∑ j, fsw β η c t j * exp (-η * c t j) := by
  have hK : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [W, fsw, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp
  ring

lemma sum_prob [Nonempty ι] (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (c : ℕ → ι → ℝ) (t : ℕ) :
    ∑ i, prob β η c t i = 1 := by
  simp only [prob, ← Finset.sum_div]
  exact div_self (W_pos hβ0 hβ1 c t).ne'

/-- One step of the potential argument. -/
lemma log_W_succ_le [Nonempty ι] (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hη : 0 < η) (c : ℕ → ι → ℝ)
    (hc : ∀ t i, 0 ≤ c t i) (t : ℕ) :
    log (W β η c (t + 1)) ≤ log (W β η c t)
      - η * ∑ j, prob β η c t j * c t j + η ^ 2 / 2 * ∑ j, prob β η c t j * c t j ^ 2 := by
  set S := W β η c t with hS
  have hSpos : 0 < S := W_pos hβ0 hβ1 c t
  set a := ∑ j, prob β η c t j * c t j
  set b := ∑ j, prob β η c t j * c t j ^ 2
  have hstep : W β η c (t + 1) ≤ S * (1 - η * a + η ^ 2 / 2 * b) := by
    rw [W_succ]
    have : ∀ j, fsw β η c t j * exp (-η * c t j) ≤
        S * (prob β η c t j * (1 - η * c t j + (η * c t j) ^ 2 / 2)) := by
      intro j
      have hexp := Pool.P0009.exp_neg_le_quadratic (mul_nonneg hη.le (hc t j))
      have hp : S * prob β η c t j = fsw β η c t j := by
        simp only [prob, ← hS]; field_simp
      calc fsw β η c t j * exp (-η * c t j)
          = fsw β η c t j * exp (-(η * c t j)) := by ring_nf
        _ ≤ fsw β η c t j * (1 - η * c t j + (η * c t j) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hexp (fsw_pos hβ0 hβ1 c t j).le
        _ = S * (prob β η c t j * (1 - η * c t j + (η * c t j) ^ 2 / 2)) := by
            rw [← mul_assoc, hp]
    calc ∑ j, fsw β η c t j * exp (-η * c t j)
        ≤ ∑ j, S * (prob β η c t j * (1 - η * c t j + (η * c t j) ^ 2 / 2)) :=
          Finset.sum_le_sum fun j _ => this j
      _ = S * (∑ j, prob β η c t j - η * a + η ^ 2 / 2 * b) := by
          rw [← Finset.mul_sum]; congr 1
          simp only [a, b, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_; ring
      _ = S * (1 - η * a + η ^ 2 / 2 * b) := by rw [sum_prob hβ0 hβ1]
  have hpos1 : 0 < W β η c (t + 1) := W_pos hβ0 hβ1 c (t + 1)
  have hfac : 0 < 1 - η * a + η ^ 2 / 2 * b := by
    by_contra hneg
    rw [not_lt] at hneg
    have : S * (1 - η * a + η ^ 2 / 2 * b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hSpos.le hneg
    linarith
  calc log (W β η c (t + 1)) ≤ log (S * (1 - η * a + η ^ 2 / 2 * b)) := log_le_log hpos1 hstep
    _ = log S + log (1 - η * a + η ^ 2 / 2 * b) := log_mul hSpos.ne' hfac.ne'
    _ ≤ log S + (-η * a + η ^ 2 / 2 * b) := by
        have := log_le_sub_one_of_pos hfac
        linarith
    _ = log S - η * a + η ^ 2 / 2 * b := by ring

/-- The weight of a fixed arm decays by at most the factor `(1-β) e^{-η c}` per round. -/
lemma fsw_succ_ge [Nonempty ι] (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (c : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    (1 - β) * (fsw β η c t i * exp (-η * c t i)) ≤ fsw β η c (t + 1) i := by
  have hK : (0 : ℝ) ≤ Fintype.card ι := by positivity
  have hS : 0 ≤ ∑ j, fsw β η c t j * exp (-η * c t j) :=
    Finset.sum_nonneg (fun j _ => (mul_pos (fsw_pos hβ0 hβ1 c t j) (exp_pos _)).le)
  simp only [fsw]
  have : 0 ≤ β / Fintype.card ι * ∑ j, fsw β η c t j * exp (-η * c t j) :=
    mul_nonneg (div_nonneg hβ0 hK) hS
  linarith

/-- After a round, every arm holds at least the fraction `β/K` of the total weight. -/
lemma share_le_fsw [Nonempty ι] (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (c : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    β / Fintype.card ι * W β η c (t + 1) ≤ fsw β η c (t + 1) i := by
  rw [W_succ]
  have h1 : 0 ≤ (1 - β) * (fsw β η c t i * exp (-η * c t i)) :=
    mul_nonneg (sub_nonneg.2 hβ1) (mul_pos (fsw_pos hβ0 hβ1 c t i) (exp_pos _)).le
  simp only [fsw]
  linarith

/-- At every round `u`, arm `i` holds at least the fraction `β/K` of the total weight
(at `u = 0` it holds `1/K ≥ β/K`). -/
lemma log_W_div_fsw_le [Nonempty ι] (hβ0 : 0 < β) (hβ1 : β ≤ 1) (c : ℕ → ι → ℝ) (u : ℕ) (i : ι) :
    log (W β η c u / fsw β η c u i) ≤ log (Fintype.card ι / β) := by
  have hK : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hWu := W_pos hβ0.le hβ1 c u (η := η)
  have hfu := fsw_pos hβ0.le hβ1 c u i (η := η)
  apply log_le_log (div_pos hWu hfu)
  rw [div_le_div_iff₀ hfu hβ0]
  cases u with
  | zero =>
    simp only [W, fsw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    nlinarith
  | succ u =>
    have := share_le_fsw hβ0.le hβ1 c u i (η := η)
    rw [div_mul_eq_mul_div, div_le_iff₀ hK] at this
    linarith

/-- **Fixed-share Hedge, interval regret.** For every interval `[u, u + d)` and every arm `f`. -/
theorem fixedShare_interval_regret [Nonempty ι] (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (c : ℕ → ι → ℝ) (hc : ∀ t i, 0 ≤ c t i) (u d : ℕ) (f : ι) :
    ∑ t ∈ Ico u (u + d), (∑ j, prob β η c t j * c t j - c t f) ≤
      (log (Fintype.card ι / β) + d * log (1 / (1 - β))) / η +
        η / 2 * ∑ t ∈ Ico u (u + d), ∑ j, prob β η c t j * c t j ^ 2 := by
  have hβ1' : β ≤ 1 := hβ1.le
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  -- upper bound on the total weight
  have hup : ∀ d, log (W β η c (u + d)) ≤ log (W β η c u)
      - η * ∑ t ∈ Ico u (u + d), ∑ j, prob β η c t j * c t j
      + η ^ 2 / 2 * ∑ t ∈ Ico u (u + d), ∑ j, prob β η c t j * c t j ^ 2 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have := log_W_succ_le hβ0.le hβ1' hη c hc (u + d)
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
      linarith
  -- lower bound on the weight of `f`
  have hlow : ∀ d, log (fsw β η c u f) + d * log (1 - β) - η * ∑ t ∈ Ico u (u + d), c t f ≤
      log (fsw β η c (u + d) f) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hge := fsw_succ_ge hβ0.le hβ1' c (u + d) f (η := η)
      have hpos := fsw_pos hβ0.le hβ1' c (u + d) f (η := η)
      have hl := log_le_log (mul_pos h1β (mul_pos hpos (exp_pos _))) hge
      rw [log_mul h1β.ne' (mul_pos hpos (exp_pos _)).ne', log_mul hpos.ne' (exp_pos _).ne',
        log_exp] at hl
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
      push_cast
      linarith
  have hfW : log (fsw β η c (u + d) f) ≤ log (W β η c (u + d)) :=
    log_le_log (fsw_pos hβ0.le hβ1' c _ f) (Finset.single_le_sum
      (fun j _ => (fsw_pos hβ0.le hβ1' c (u + d) j).le) (Finset.mem_univ f))
  have hstart := log_W_div_fsw_le hβ0 hβ1' c u f (η := η)
  rw [log_div (W_pos hβ0.le hβ1' c u).ne' (fsw_pos hβ0.le hβ1' c u f).ne'] at hstart
  have hlog1 : log (1 / (1 - β)) = - log (1 - β) := by rw [one_div, log_inv]
  have key := (hlow d).trans (hfW.trans (hup d))
  rw [Finset.sum_sub_distrib, hlog1, div_add' _ _ _ hη.ne', le_div_iff₀ hη]
  nlinarith [key]

/-- `log (1/(1-β)) ≤ 2β` for `0 ≤ β ≤ 1/2`. -/
lemma log_one_div_one_sub_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2) : log (1 / (1 - β)) ≤ 2 * β := by
  have h1β : 0 < 1 - β := by linarith
  have h := log_le_sub_one_of_pos (one_div_pos.2 h1β)
  have : 1 / (1 - β) - 1 = β / (1 - β) := by field_simp; ring
  have h2 : β / (1 - β) ≤ 2 * β := by
    rw [div_le_iff₀ h1β]; nlinarith
  linarith

/-- **Fixed-share Hedge, interval regret, simple form** (`0 < β ≤ 1/2`): for every interval `[u, u+d)` and arm `f`,
`Σ (⟨p,c⟩ - c f) ≤ (log (K/β) + 2 β d)/η + (η/2) Σ ⟨p, c²⟩`. With `β = 1/(2T)` and `d ≤ T` the share costs at most
`1/η`. -/
theorem fixedShare_interval_regret' [Nonempty ι] (hβ0 : 0 < β) (hβ : β ≤ 1 / 2) (hη : 0 < η)
    (c : ℕ → ι → ℝ) (hc : ∀ t i, 0 ≤ c t i) (u d : ℕ) (f : ι) :
    ∑ t ∈ Ico u (u + d), (∑ j, prob β η c t j * c t j - c t f) ≤
      (log (Fintype.card ι / β) + 2 * β * d) / η +
        η / 2 * ∑ t ∈ Ico u (u + d), ∑ j, prob β η c t j * c t j ^ 2 := by
  have h := fixedShare_interval_regret hβ0 (by linarith) hη c hc u d f
  have hl := log_one_div_one_sub_le hβ0.le hβ
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have : (log (Fintype.card ι / β) + d * log (1 / (1 - β))) / η ≤
      (log (Fintype.card ι / β) + 2 * β * d) / η := by
    apply div_le_div_of_nonneg_right _ hη.le
    nlinarith
  linarith

/-- **Fixed-share Hedge, interval regret, losses in `[0,1]`** (pathwise): for `0 < β ≤ 1/2` and every interval
`[u, u+d)` and arm `f`, `Σ (⟨p,c⟩ - c f) ≤ (log (K/β) + 2 β d)/η + η d / 2`. -/
theorem fixedShare_interval_regret_bounded [Nonempty ι] (hβ0 : 0 < β) (hβ : β ≤ 1 / 2) (hη : 0 < η)
    (c : ℕ → ι → ℝ) (hc : ∀ t i, 0 ≤ c t i) (hc1 : ∀ t i, c t i ≤ 1) (u d : ℕ) (f : ι) :
    ∑ t ∈ Ico u (u + d), (∑ j, prob β η c t j * c t j - c t f) ≤
      (log (Fintype.card ι / β) + 2 * β * d) / η + η / 2 * d := by
  have h := fixedShare_interval_regret' hβ0 hβ hη c hc u d f
  have hrow : ∀ t, ∑ j, prob β η c t j * c t j ^ 2 ≤ 1 := by
    intro t
    calc ∑ j, prob β η c t j * c t j ^ 2 ≤ ∑ j, prob β η c t j := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hp : 0 ≤ prob β η c t j :=
            div_nonneg (fsw_pos hβ0.le (by linarith) c t j).le (W_pos hβ0.le (by linarith) c t).le
          have : c t j ^ 2 ≤ 1 := by nlinarith [hc t j, hc1 t j]
          nlinarith
      _ = 1 := sum_prob hβ0.le (by linarith) c t
  have hsum : ∑ t ∈ Ico u (u + d), ∑ j, prob β η c t j * c t j ^ 2 ≤ d := by
    calc _ ≤ ∑ t ∈ Ico u (u + d), (1 : ℝ) := Finset.sum_le_sum fun t _ => hrow t
      _ = d := by simp
  have : η / 2 * ∑ t ∈ Ico u (u + d), ∑ j, prob β η c t j * c t j ^ 2 ≤ η / 2 * d :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  linarith

end Pool.P0025
