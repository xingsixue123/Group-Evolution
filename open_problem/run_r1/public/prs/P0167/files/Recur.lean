import Pool.Prelude

/-!
# The bookkeeping recursion of P0150 §4 (pure real arithmetic)

`R (k+1) m ≤ C √(n m / q) + K R k (q m)` for every `q ∈ (0, q0]`, with the trivial bound `R k m ≤ m`.
Then `R k m ≤ 4 C² K √(n m) (m/n)^{ε k}` with `ε 0 = 1/2`, `ε (k+1) = ε k / (2 + 2 ε k)`.
-/

namespace Pool.P0167

open Real

/-- The exponent sequence `ε 0 = 1/2`, `ε (k+1) = ε k / (2 + 2 ε k)`. -/
noncomputable def eps : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => eps k / (2 + 2 * eps k)

lemma eps_pos : ∀ k, 0 < eps k
  | 0 => by simp [eps]
  | k + 1 => by have := eps_pos k; simp only [eps]; positivity

lemma eps_le_half : ∀ k, eps k ≤ 1 / 2
  | 0 => by simp [eps]
  | k + 1 => by
    have h := eps_pos k
    have h2 := eps_le_half k
    simp only [eps]
    rw [div_le_iff₀ (by positivity)]
    nlinarith

lemma eps_le_pow : ∀ k, eps k ≤ (1 / 2) ^ (k + 1)
  | 0 => by simp [eps]
  | k + 1 => by
    have h := eps_pos k
    have ih := eps_le_pow k
    simp only [eps]
    rw [div_le_iff₀ (by positivity), pow_succ]
    nlinarith

/-- For `0 ≤ x ≤ 1` and `0 < ε ≤ 1/2`: `x^(1/2) ≤ x^ε`. -/
lemma rpow_half_le {x ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    x ^ ((1 : ℝ) / 2) ≤ x ^ ε :=
  Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 hε.le hε2

/-- `√(n m) · (m/n)^(1/2) = m`. -/
lemma sqrt_mul_half {n m : ℝ} (hn : 0 < n) (hm : 0 ≤ m) :
    Real.sqrt (n * m) * (m / n) ^ ((1 : ℝ) / 2) = m := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
  rw [show n * m * (m / n) = m * m by field_simp]
  exact Real.sqrt_mul_self hm

/-- The trivial bound already gives the power form below `n`. -/
lemma triv_le {n m ε A : ℝ} (hn : 0 < n) (hm : 0 ≤ m) (hmn : m ≤ n) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hA : 1 ≤ A) : m ≤ A * Real.sqrt (n * m) * (m / n) ^ ε := by
  have hx1 : m / n ≤ 1 := (div_le_one hn).2 hmn
  have hx0 : 0 ≤ m / n := by positivity
  have h1 := rpow_half_le hx0 hx1 hε hε2
  have h2 : m ≤ Real.sqrt (n * m) * (m / n) ^ ε := by
    calc m = Real.sqrt (n * m) * (m / n) ^ ((1 : ℝ) / 2) := (sqrt_mul_half hn hm).symm
      _ ≤ Real.sqrt (n * m) * (m / n) ^ ε := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  have h3 : 0 ≤ Real.sqrt (n * m) * (m / n) ^ ε := by positivity
  nlinarith

/-- The balancing rate used at level `k + 1` and horizon `m > n`:
`rate n C K k m = (C / (K · 4C²K · (m/n)^{ε k}))^{1/(1+ε k)}`. A level-`(k+1)` design that is tuned per horizon
should use this subsampling rate (it is in `(0, q0]` by `rate_pos`, `rate_le`). -/
noncomputable def rate (n C K : ℝ) (k : ℕ) (m : ℝ) : ℝ :=
  (C / (K * (4 * C ^ 2 * K) * (m / n) ^ eps k)) ^ (1 / (1 + eps k))

lemma rate_pos {n C K : ℝ} (hn : 1 ≤ n) (hC : 1 ≤ C) (hK : 1 ≤ K) (k : ℕ) {m : ℝ} (hmn : n < m) :
    0 < rate n C K k m := by
  have hn0 : 0 < n := by linarith
  have : 0 < m / n := div_pos (by linarith) hn0
  unfold rate
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  positivity

lemma rate_le {n C K q0 : ℝ} (hn : 1 ≤ n) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hq0 : (4 * C * K ^ 2)⁻¹ ^ ((2 : ℝ) / 3) ≤ q0) (k : ℕ) {m : ℝ} (hmn : n < m) :
    rate n C K k m ≤ q0 := by
  have hn0 : 0 < n := by linarith
  have hε := eps_pos k
  have hε2 := eps_le_half k
  set ε := eps k with hεdef
  set A := 4 * C ^ 2 * K with hAdef
  set T' := m / n with hT'
  have hT'1 : 1 < T' := (one_lt_div hn0).2 hmn
  have hTε : 1 ≤ T' ^ ε := Real.one_le_rpow hT'1.le hε.le
  set x := C / (K * A * T' ^ ε) with hx
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ (4 * C * K ^ 2)⁻¹ := by
    rw [hx, hAdef]
    rw [div_le_iff₀ (by positivity)]
    have h4 : 0 < 4 * C * K ^ 2 := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ h4]
    calc C * (4 * C * K ^ 2) = K * (4 * C ^ 2 * K) * 1 := by ring
      _ ≤ K * (4 * C ^ 2 * K) * T' ^ ε :=
          mul_le_mul_of_nonneg_left hTε (by positivity)
  have hinv1 : (4 * C * K ^ 2)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    have : 1 ≤ K ^ 2 := one_le_pow₀ hK
    nlinarith
  have hp23 : (2 : ℝ) / 3 ≤ 1 / (1 + ε) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  show x ^ (1 / (1 + ε)) ≤ q0
  have h1 : x ^ (1 / (1 + ε)) ≤ x ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge hx0 (hx1.trans hinv1) hp23
  have h2 : x ^ ((2 : ℝ) / 3) ≤ (4 * C * K ^ 2)⁻¹ ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow hx0.le hx1 (by norm_num)
  linarith

/-- **The recursion of P0150 §4, at the balancing rate.** The recursion is needed only at `m > n` and only at
the single rate `rate n C K k m` (no `q0` here; see `rate_le` for `rate ≤ q0`). -/
theorem recursion_bound_at {n C K : ℝ} (hn : 1 ≤ n) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (R : ℕ → ℝ → ℝ) (htriv : ∀ k m, 0 ≤ m → R k m ≤ m)
    (hrec : ∀ k m, n < m →
      R (k + 1) m ≤ C * Real.sqrt (n * m / rate n C K k m) + K * R k (rate n C K k m * m)) :
    ∀ k m, 0 ≤ m → R k m ≤ 4 * C ^ 2 * K * Real.sqrt (n * m) * (m / n) ^ eps k := by
  have hn0 : 0 < n := by linarith
  set A := 4 * C ^ 2 * K with hAdef
  have hA1 : 1 ≤ A := by
    have : 1 ≤ C ^ 2 := one_le_pow₀ hC
    nlinarith
  intro k
  induction k with
  | zero =>
    intro m hm
    have h := htriv 0 m hm
    have : m = Real.sqrt (n * m) * (m / n) ^ ((1 : ℝ) / 2) := (sqrt_mul_half hn0 hm).symm
    have hs : 0 ≤ Real.sqrt (n * m) * (m / n) ^ ((1 : ℝ) / 2) := by positivity
    simp only [eps]
    nlinarith
  | succ k ih =>
    intro m hm
    have hε := eps_pos k
    have hε2 := eps_le_half k
    set ε := eps k with hεdef
    have hε' : 0 < eps (k + 1) := eps_pos (k + 1)
    have hε2' : eps (k + 1) ≤ 1 / 2 := eps_le_half (k + 1)
    by_cases hmn : m ≤ n
    · exact (htriv (k + 1) m hm).trans (triv_le hn0 hm hmn hε' hε2' hA1)
    push Not at hmn
    set T' := m / n with hT'
    have hT'1 : 1 < T' := (one_lt_div hn0).2 hmn
    have hm0 : 0 < m := by linarith
    have hTε : 1 ≤ T' ^ ε := Real.one_le_rpow hT'1.le hε.le
    set x := C / (K * A * T' ^ ε) with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ (4 * C * K ^ 2)⁻¹ := by
      rw [hx, hAdef]
      rw [div_le_iff₀ (by positivity)]
      have h4 : 0 < 4 * C * K ^ 2 := by positivity
      rw [inv_mul_eq_div, le_div_iff₀ h4]
      have : 1 ≤ T' ^ ε := hTε
      have hCK : 0 ≤ C * (4 * C * K ^ 2) := by positivity
      calc C * (4 * C * K ^ 2) = K * (4 * C ^ 2 * K) * 1 := by ring
        _ ≤ K * (4 * C ^ 2 * K) * T' ^ ε :=
            mul_le_mul_of_nonneg_left this (by positivity)
    have hinv1 : (4 * C * K ^ 2)⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      have : 1 ≤ K ^ 2 := one_le_pow₀ hK
      nlinarith
    set p := 1 / (1 + ε) with hp
    have hp0 : 0 < p := by positivity
    have hp23 : (2 : ℝ) / 3 ≤ p := by
      rw [hp, le_div_iff₀ (by linarith)]; nlinarith
    set u := rate n C K k m with hudef
    have hu : u = x ^ p := rfl
    have hu0 : 0 < u := by rw [hu]; exact Real.rpow_pos_of_pos hx0 p
    have hux : u ^ (1 + ε) = x := by
      rw [hu, ← Real.rpow_mul hx0.le, hp, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]
    have hstep := hrec k m hmn
    have hih := ih (u * m) (by positivity)
    -- rewrite the two terms on the common scale √(n m)
    have hS : Real.sqrt (n * m / u) = Real.sqrt (n * m) * u ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_div' _ hu0.le, Real.sqrt_eq_rpow u, div_eq_mul_inv, ← Real.rpow_neg hu0.le]
      ring_nf
    have hS2 : Real.sqrt (n * (u * m)) * (u * m / n) ^ ε =
        Real.sqrt (n * m) * (u ^ ((1 : ℝ) / 2 + ε) * T' ^ ε) := by
      rw [show n * (u * m) = u * (n * m) by ring, Real.sqrt_mul hu0.le,
        show u * m / n = u * T' by rw [hT']; ring, Real.mul_rpow hu0.le (by positivity),
        Real.rpow_add hu0, Real.sqrt_eq_rpow u]
      ring
    -- the balance: K A T'^ε u^(1/2+ε) = C u^(-1/2)
    have hbal : K * A * T' ^ ε * u ^ ((1 : ℝ) / 2 + ε) = C * u ^ (-(1 : ℝ) / 2) := by
      have e1 : u ^ ((1 : ℝ) / 2 + ε) = u ^ (1 + ε) * u ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_add hu0]; ring_nf
      rw [e1, hux, hx]
      field_simp
    have hsum : C * Real.sqrt (n * m / u) + K * R k (u * m) ≤
        2 * C * u ^ (-(1 : ℝ) / 2) * Real.sqrt (n * m) := by
      have : K * R k (u * m) ≤ K * (A * Real.sqrt (n * (u * m)) * (u * m / n) ^ ε) :=
        mul_le_mul_of_nonneg_left hih (by linarith)
      rw [mul_assoc A, hS2] at this
      rw [hS]
      have e : K * (A * (Real.sqrt (n * m) * (u ^ ((1 : ℝ) / 2 + ε) * T' ^ ε))) =
          (K * A * T' ^ ε * u ^ ((1 : ℝ) / 2 + ε)) * Real.sqrt (n * m) := by ring
      rw [e, hbal] at this
      nlinarith [this]
    -- u^(-1/2) = (1/x)^(p/2), and the constant
    have hu_neg : u ^ (-(1 : ℝ) / 2) = (K * A / C) ^ (1 / (2 + 2 * ε)) * T' ^ eps (k + 1) := by
      have hxinv : x⁻¹ = K * A / C * T' ^ ε := by rw [hx]; field_simp
      rw [hu, ← Real.rpow_mul hx0.le]
      rw [show p * (-(1 : ℝ) / 2) = -(1 / (2 + 2 * ε)) by rw [hp]; field_simp]
      rw [Real.rpow_neg hx0.le, ← Real.inv_rpow hx0.le, hxinv,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
      congr 2
      simp only [eps, ← hεdef]
      field_simp
    have hKA : 1 ≤ K * A / C := by
      rw [le_div_iff₀ (by linarith), hAdef]
      have : 1 ≤ K ^ 2 := one_le_pow₀ hK
      nlinarith
    have hconst : (K * A / C) ^ (1 / (2 + 2 * ε)) ≤ Real.sqrt (K * A) := by
      have h1 : (K * A / C) ^ (1 / (2 + 2 * ε)) ≤ (K * A / C) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hKA (by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
      have h2 : (K * A / C) ^ ((1 : ℝ) / 2) ≤ (K * A) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (div_le_self (by positivity) hC) (by norm_num)
      rw [Real.sqrt_eq_rpow]; linarith
    have hsqrtKA : Real.sqrt (K * A) = 2 * C * K := by
      rw [hAdef, show K * (4 * C ^ 2 * K) = (2 * C * K) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    calc R (k + 1) m ≤ C * Real.sqrt (n * m / u) + K * R k (u * m) := hstep
      _ ≤ 2 * C * u ^ (-(1 : ℝ) / 2) * Real.sqrt (n * m) := hsum
      _ = 2 * C * (K * A / C) ^ (1 / (2 + 2 * ε)) * Real.sqrt (n * m) * T' ^ eps (k + 1) := by
          rw [hu_neg]; ring
      _ ≤ 2 * C * (2 * C * K) * Real.sqrt (n * m) * T' ^ eps (k + 1) := by
          have := hconst; rw [hsqrtKA] at this
          have h2C : 0 ≤ 2 * C := by linarith
          gcongr
      _ = A * Real.sqrt (n * m) * (m / n) ^ eps (k + 1) := by rw [hAdef, hT']; ring

/-- **The recursion of P0150 §4** with the bound assumed at every rate `q ∈ (0, q0]` (as for a design whose rate is
chosen per horizon; `R` is an abstract real-indexed bound): the balancing rate lies in `(0, q0]`. -/
theorem recursion_bound {n C K q0 : ℝ} (hn : 1 ≤ n) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hq0 : (4 * C * K ^ 2)⁻¹ ^ ((2 : ℝ) / 3) ≤ q0)
    (R : ℕ → ℝ → ℝ) (htriv : ∀ k m, 0 ≤ m → R k m ≤ m)
    (hrec : ∀ k m q, 0 ≤ m → 0 < q → q ≤ q0 →
      R (k + 1) m ≤ C * Real.sqrt (n * m / q) + K * R k (q * m)) :
    ∀ k m, 0 ≤ m → R k m ≤ 4 * C ^ 2 * K * Real.sqrt (n * m) * (m / n) ^ eps k :=
  recursion_bound_at hn hC hK R htriv fun k m hmn =>
    hrec k m _ (by linarith) (rate_pos hn hC hK k hmn) (rate_le hn hC hK hq0 k hmn)

/-- **Depth `⌈log₂ log₂ T⌉ + 1` suffices**: if `log₂ T ≤ 2^(k-1)`, `1 ≤ n`, `0 ≤ m ≤ T`, then
`(m/n)^{ε k} ≤ 2^{1/4}`. -/
lemma pow_eps_le {n m T : ℝ} {k : ℕ} (hn : 1 ≤ n) (hm : 0 ≤ m) (hmT : m ≤ T) (hk : 1 ≤ k)
    (hlog : Real.logb 2 T ≤ 2 ^ (k - 1)) : (m / n) ^ eps k ≤ 2 ^ ((1 : ℝ) / 4) := by
  have hε := eps_pos k
  have hε2 := eps_le_pow k
  have hn0 : 0 < n := by linarith
  by_cases h1 : m / n ≤ 1
  · have : (m / n) ^ eps k ≤ 1 := Real.rpow_le_one (by positivity) h1 hε.le
    have : (1 : ℝ) ≤ 2 ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by norm_num) (by norm_num)
    linarith
  push Not at h1
  have hT : m / n ≤ T := by
    rw [div_le_iff₀ hn0]; nlinarith
  have hTpos : 0 < T := by linarith [show (1 : ℝ) < m / n from h1, hT]
  have h2 : (m / n) ^ eps k ≤ T ^ eps k := Real.rpow_le_rpow (by positivity) hT hε.le
  have h3 : T ^ eps k = 2 ^ (Real.logb 2 T * eps k) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hTpos]
  have hT1 : 1 ≤ T := le_trans h1.le hT
  have hlog0 : 0 ≤ Real.logb 2 T := Real.logb_nonneg (by norm_num) hT1
  have h4 : Real.logb 2 T * eps k ≤ 1 / 4 := by
    have hp : (2 : ℝ) ^ (k - 1) * (1 / 2) ^ (k + 1) = 1 / 4 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [show j + 1 + 1 = j + 2 by ring, pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    calc Real.logb 2 T * eps k ≤ 2 ^ (k - 1) * (1 / 2) ^ (k + 1) :=
          mul_le_mul hlog hε2 hε.le (by positivity)
      _ = 1 / 4 := hp
  rw [h3] at h2
  have h5 : (2 : ℝ) ^ (Real.logb 2 T * eps k) ≤ 2 ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h4
  linarith

/-- **The headline bookkeeping**: at a depth with `log₂ T ≤ 2^(k-1)`,
`R k m ≤ 2^{1/4} · 4 C² K · √(n m)` for every `m ≤ T`. -/
theorem recursion_sqrt {n C K q0 T : ℝ} (hn : 1 ≤ n) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hq0 : (4 * C * K ^ 2)⁻¹ ^ ((2 : ℝ) / 3) ≤ q0)
    (R : ℕ → ℝ → ℝ) (htriv : ∀ k m, 0 ≤ m → R k m ≤ m)
    (hrec : ∀ k m q, 0 ≤ m → 0 < q → q ≤ q0 →
      R (k + 1) m ≤ C * Real.sqrt (n * m / q) + K * R k (q * m))
    {k : ℕ} (hk : 1 ≤ k) (hlog : Real.logb 2 T ≤ 2 ^ (k - 1)) {m : ℝ} (hm : 0 ≤ m) (hmT : m ≤ T) :
    R k m ≤ 2 ^ ((1 : ℝ) / 4) * (4 * C ^ 2 * K) * Real.sqrt (n * m) := by
  have h := recursion_bound hn hC hK hq0 R htriv hrec k m hm
  have h2 := pow_eps_le hn hm hmT hk hlog
  have h0 : 0 ≤ 4 * C ^ 2 * K * Real.sqrt (n * m) := by
    have : 0 ≤ K := by linarith
    positivity
  calc R k m ≤ 4 * C ^ 2 * K * Real.sqrt (n * m) * (m / n) ^ eps k := h
    _ ≤ 4 * C ^ 2 * K * Real.sqrt (n * m) * 2 ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left h2 h0
    _ = _ := by ring

/-- `recursion_sqrt` with the recursion assumed only at the balancing rate (`recursion_bound_at`). -/
theorem recursion_sqrt_at {n C K T : ℝ} (hn : 1 ≤ n) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (R : ℕ → ℝ → ℝ) (htriv : ∀ k m, 0 ≤ m → R k m ≤ m)
    (hrec : ∀ k m, n < m →
      R (k + 1) m ≤ C * Real.sqrt (n * m / rate n C K k m) + K * R k (rate n C K k m * m))
    {k : ℕ} (hk : 1 ≤ k) (hlog : Real.logb 2 T ≤ 2 ^ (k - 1)) {m : ℝ} (hm : 0 ≤ m) (hmT : m ≤ T) :
    R k m ≤ 2 ^ ((1 : ℝ) / 4) * (4 * C ^ 2 * K) * Real.sqrt (n * m) := by
  have h := recursion_bound_at hn hC hK R htriv hrec k m hm
  have h2 := pow_eps_le hn hm hmT hk hlog
  have h0 : 0 ≤ 4 * C ^ 2 * K * Real.sqrt (n * m) := by
    have : 0 ≤ K := by linarith
    positivity
  calc R k m ≤ 4 * C ^ 2 * K * Real.sqrt (n * m) * (m / n) ^ eps k := h
    _ ≤ 4 * C ^ 2 * K * Real.sqrt (n * m) * 2 ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left h2 h0
    _ = _ := by ring

end Pool.P0167
