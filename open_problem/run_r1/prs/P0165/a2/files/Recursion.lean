import Pool.Prelude

/-!
# The rate recursion of P0150 §4 (the real-analysis part of its open step N5)

P0150 (Design Z with thread rates and a self-recursive BASE) reduces the regret of one level to the inequality
`(★) R_{k+1}(T) ≤ C·√(nT/q) + K·R_k(qT)` for every admissible `q ∈ (0, u₀]`, starting from the trivial base
`R_0(m) = m`. This file proves what follows from `(★)`, as pure real analysis:

* `eps`: `ε₀ = 1/2`, `ε_{k+1} = ε_k/(2 + 2ε_k)` (so the T-exponent `1/2 + ε_k` is `1, 2/3, 4/7, 8/15, …`);
  `eps_pos`, `eps_le_half`, `eps_succ_le` (`ε_{k+1} ≤ ε_k/2`), `eps_le_pow` (`ε_k ≤ 2^{−(k+1)}`).
* `ustar C K ε Tp`: the explicit rate `(C/(K·A·Tp^ε))^{1/(1+ε)}`, `A = 4C²K`; `ustar_mem`: it is admissible,
  `0 < u* ≤ u₀`, when `C, K ≥ 1`, `0 < u₀ ≤ 1`, `C/K ≤ u₀²`, `0 < ε ≤ 1/2`, `Tp ≥ 1`.
* `stepAt`: one step at a horizon `m ≥ n`, assuming (★) only at `u = ustar C K ε (m/n)`; `step`: the same from (★)
  for every `u ∈ (0, u₀]`.
* `small_horizon`: horizons `m ≤ n` are covered by the trivial bound `R ≤ m`.
* `rate_rec_at` (explicit rates: (★) needed only at `u*(k, m)` and only for `m ≥ n`) and `rate_rec` (infimum form:
  (★) for every `u ∈ (0, u₀]`): `R k m ≤ 4C²K·√(n m)·(m/n)^{ε_k}` at every depth and horizon (constants do not
  compound). Both need the trivial bound `R k m ≤ m` at EVERY depth (any regret satisfies it).
* `rate_rec_sqrt_at`, `rate_rec_sqrt`: for `n ≤ m ≤ n·2^{2^{k+1}}`, `R k m ≤ 8C²K·√(n m)`.

**Real horizons.** `R k` is a function on real horizons and `stepAt` evaluates it at `u*·m`. A machine family has
integer horizons (or P0055's binomial average); its bound must be extended to real arguments by the user, e.g. as a
nondecreasing or concave function of the horizon (Jensen for P0055's `E[R(Bin(T, γ))]`). In
`rate_rec_at` only one rate per (depth, horizon) is used, `u*`; (★) is never needed at other rates, in particular not
for `u → 0`. The horizons at which depth `k` is evaluated are `u*·m`, possibly below `n`, where only `R k ≤ m` is
used.

Side condition: `C/K ≤ u₀²` (with `C, K ≥ 1`, `0 < u₀ ≤ 1`). It guarantees that the optimizing `u` is admissible.
P0150 §4 states the weaker `K ≥ C·SR/c₀`, i.e. `C/K ≤ u₀` with `u₀ = c₀/(SR)`, which only gives
`u^{1+ε} ≤ u₀` and hence `u ≤ u₀^{1/(1+ε)}`, larger than `u₀` when `u₀ < 1`. Since `K` is an upper bound, it can be
inflated to `C/u₀²`, which only changes polylog factors.
-/

open Real

namespace Pool.P0165

/-- `ε 0 = 1/2`, `ε (k+1) = ε k / (2 + 2 ε k)`. -/
noncomputable def eps : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => eps k / (2 + 2 * eps k)

lemma eps_pos : ∀ k, 0 < eps k
  | 0 => by norm_num [eps]
  | k + 1 => by
    have := eps_pos k
    simp only [eps]; positivity

lemma eps_le_half : ∀ k, eps k ≤ 1 / 2
  | 0 => by norm_num [eps]
  | k + 1 => by
    have h := eps_pos k
    have h2 := eps_le_half k
    simp only [eps]
    rw [div_le_iff₀ (by positivity)]; nlinarith

lemma eps_succ_le (k : ℕ) : eps (k + 1) ≤ eps k / 2 := by
  have h := eps_pos k
  simp only [eps]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

lemma eps_le_pow (k : ℕ) : eps k ≤ (1 / 2) ^ (k + 1) := by
  induction k with
  | zero => norm_num [eps]
  | succ k ih => calc eps (k + 1) ≤ eps k / 2 := eps_succ_le k
      _ ≤ (1 / 2) ^ (k + 1) / 2 := by linarith
      _ = (1 / 2) ^ (k + 1 + 1) := by ring


/-- For `0 < m ≤ n` and `0 < ε ≤ 1/2`: `m ≤ √(n m)·(m/n)^ε`. -/
lemma small_horizon {n m ε : ℝ} (hm : 0 < m) (hmn : m ≤ n) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    m ≤ sqrt (n * m) * (m / n) ^ ε := by
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hq : 0 < m / n := div_pos hm hn
  have hq1 : m / n ≤ 1 := (div_le_one hn).2 hmn
  have h1 : (m / n) ^ ((1 : ℝ) / 2) ≤ (m / n) ^ ε :=
    Real.rpow_le_rpow_of_exponent_ge hq hq1 hε2
  have h2 : sqrt (n * m) * (m / n) ^ ((1 : ℝ) / 2) = m := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    have : n * m * (m / n) = m * m := by field_simp
    rw [this, Real.sqrt_mul_self hm.le]
  calc m = sqrt (n * m) * (m / n) ^ ((1 : ℝ) / 2) := h2.symm
    _ ≤ sqrt (n * m) * (m / n) ^ ε := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)


/-- The explicit subsample rate used at a horizon with `m/n = Tp`, depth exponent `ε`:
`u* = (C/(K·A·Tp^ε))^{1/(1+ε)}` with `A = 4C²K`. -/
noncomputable def ustar (C K ε Tp : ℝ) : ℝ := (C / (K * (4 * C ^ 2 * K) * Tp ^ ε)) ^ (1 / (1 + ε))

/-- `u*` is admissible: `0 < u* ≤ u₀` when `C, K ≥ 1`, `0 < u₀ ≤ 1`, `C/K ≤ u₀²`, `0 < ε ≤ 1/2` and `Tp ≥ 1`. -/
theorem ustar_mem {C K u0 ε Tp : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) (hu0 : 0 < u0) (hu1 : u0 ≤ 1)
    (hCK : C / K ≤ u0 ^ 2) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hTp1 : 1 ≤ Tp) : 0 < ustar C K ε Tp ∧ ustar C K ε Tp ≤ u0 := by
  set A := 4 * C ^ 2 * K with hAdef
  have hTp0 : 0 < Tp := by linarith
  have hA1 : 1 ≤ A := by
    have : 1 ≤ C ^ 2 := one_le_pow₀ hC
    nlinarith
  have hTe : 1 ≤ Tp ^ ε := Real.one_le_rpow hTp1 hε.le
  set X := C / (K * A * Tp ^ ε) with hX
  have hX0 : 0 < X := by positivity
  have hp : 0 < 1 + ε := by linarith
  have hu0' : 0 < ustar C K ε Tp := Real.rpow_pos_of_pos hX0 _
  have hup : (ustar C K ε Tp) ^ (1 + ε) = X := by
    show (X ^ (1 / (1 + ε))) ^ (1 + ε) = X
    rw [← Real.rpow_mul hX0.le, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  have h1 : X ≤ C / K := by
    rw [hX]
    apply div_le_div_of_nonneg_left (by linarith) (by linarith)
    nlinarith [mul_le_mul hA1 hTe zero_le_one (by linarith)]
  have h2 : u0 ^ (2 : ℝ) ≤ u0 ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
  have h3 : u0 ^ (2 : ℝ) = u0 ^ 2 := Real.rpow_natCast u0 2
  have hXle : X ≤ u0 ^ (1 + ε) := by
    calc X ≤ C / K := h1
      _ ≤ u0 ^ 2 := hCK
      _ = u0 ^ (2 : ℝ) := h3.symm
      _ ≤ u0 ^ (1 + ε) := h2
  refine ⟨hu0', ?_⟩
  have : (ustar C K ε Tp) ^ (1 + ε) ≤ u0 ^ (1 + ε) := by rw [hup]; exact hXle
  exact (Real.rpow_le_rpow_iff hu0'.le hu0.le hp).1 this

/-- **One step of the recursion at the explicit rate `u*`** (horizons `m ≥ n`). If the depth-`k` bound is
`A·√(n m')·(m'/n)^ε` at every horizon and the depth-`(k+1)` bound at `m` satisfies (★) at the ONE rate
`u = ustar C K ε (m/n)`, then with `A = 4C²K` the depth-`(k+1)` bound at `m` is `≤ A·√(n m)·(m/n)^{ε/(2+2ε)}`.
(`ustar_mem` shows that this `u` is admissible.) -/
theorem stepAt {n m C K ε R' : ℝ} {Rk : ℝ → ℝ} (hn : 0 < n) (hnm : n ≤ m) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hRk : ∀ m' : ℝ, 0 < m' → Rk m' ≤ 4 * C ^ 2 * K * sqrt (n * m') * (m' / n) ^ ε)
    (hstep : R' ≤ C * sqrt (n * m / ustar C K ε (m / n)) + K * Rk (ustar C K ε (m / n) * m)) :
    R' ≤ 4 * C ^ 2 * K * sqrt (n * m) * (m / n) ^ (ε / (2 + 2 * ε)) := by
  set A := 4 * C ^ 2 * K with hAdef
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  set Tp := m / n with hTp
  have hTp1 : 1 ≤ Tp := (one_le_div hn).2 hnm
  have hTp0 : 0 < Tp := by linarith
  have hA1 : 1 ≤ A := by
    have : 1 ≤ C ^ 2 := one_le_pow₀ hC
    nlinarith
  have hTe : 1 ≤ Tp ^ ε := Real.one_le_rpow hTp1 hε.le
  set X := C / (K * A * Tp ^ ε) with hX
  have hX0 : 0 < X := by positivity
  have hp : 0 < 1 + ε := by linarith
  set u := X ^ (1 / (1 + ε)) with hu
  have hustar : ustar C K ε Tp = u := rfl
  rw [hustar] at hstep
  have hu0' : 0 < u := Real.rpow_pos_of_pos hX0 _
  have hup : u ^ (1 + ε) = X := by
    rw [hu, ← Real.rpow_mul hX0.le, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  -- the value at u
  have hval : C * sqrt (n * m / u) + K * (A * sqrt (n * (u * m)) * ((u * m) / n) ^ ε)
      = 2 * C * sqrt (n * m) / sqrt u := by
    have hsu : 0 < sqrt u := Real.sqrt_pos.2 hu0'
    have e1 : sqrt (n * m / u) = sqrt (n * m) / sqrt u := Real.sqrt_div' _ hu0'.le
    have e2 : sqrt (n * (u * m)) = sqrt (n * m) * sqrt u := by
      rw [show n * (u * m) = (n * m) * u by ring, Real.sqrt_mul (by positivity)]
    have e3 : ((u * m) / n) ^ ε = u ^ ε * Tp ^ ε := by
      rw [show (u * m) / n = u * Tp by rw [hTp]; ring, Real.mul_rpow hu0'.le hTp0.le]
    have e4 : K * A * Tp ^ ε * (u ^ ε * (sqrt u * sqrt u)) = C := by
      rw [Real.mul_self_sqrt hu0'.le, mul_comm (u ^ ε) u, ← Real.rpow_one_add' hu0'.le (by linarith), hup, hX]
      field_simp
    rw [e1, e2, e3]
    field_simp
    nlinarith [e4]
  -- bound 2C/√u
  have hinv : 1 / u = (K * A / C) ^ (1 / (1 + ε)) * Tp ^ (ε / (1 + ε)) := by
    rw [hu, one_div, ← Real.inv_rpow hX0.le]
    have : X⁻¹ = (K * A / C) * Tp ^ ε := by rw [hX]; field_simp
    rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hTp0.le]
    congr 2; ring
  have hKA : 1 ≤ K * A / C := by
    rw [le_div_iff₀ (by linarith)]
    rw [hAdef]; nlinarith [mul_le_mul hC hC zero_le_one (by linarith), mul_le_mul hK hK zero_le_one (by linarith)]
  have hpow : (K * A / C) ^ (1 / (1 + ε)) ≤ K * A / C := by
    calc (K * A / C) ^ (1 / (1 + ε)) ≤ (K * A / C) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hKA (by rw [div_le_one hp]; linarith)
      _ = K * A / C := Real.rpow_one _
  have hsq : sqrt (K * A / C) ≤ 2 * K * C := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [hAdef, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul hC hC zero_le_one (by linarith)]
  have hb : 2 * C / sqrt u ≤ A * Tp ^ (ε / (2 + 2 * ε)) := by
    have hsu : 0 < sqrt u := Real.sqrt_pos.2 hu0'
    have h1 : 1 / sqrt u = sqrt (1 / u) := by rw [Real.sqrt_div' _ hu0'.le, Real.sqrt_one]
    have h2 : sqrt (1 / u) ≤ sqrt (K * A / C) * Tp ^ (ε / (2 + 2 * ε)) := by
      rw [hinv, Real.sqrt_mul (by positivity)]
      have h3 : sqrt (Tp ^ (ε / (1 + ε))) = Tp ^ (ε / (2 + 2 * ε)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTp0.le]; congr 1; field_simp
      rw [h3]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpow) (by positivity)
    calc 2 * C / sqrt u = 2 * C * (1 / sqrt u) := by ring
      _ ≤ 2 * C * (sqrt (K * A / C) * Tp ^ (ε / (2 + 2 * ε))) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ 2 * C * (2 * K * C * Tp ^ (ε / (2 + 2 * ε))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = A * Tp ^ (ε / (2 + 2 * ε)) := by rw [hAdef]; ring
  calc R' ≤ C * sqrt (n * m / u) + K * Rk (u * m) := hstep
    _ ≤ C * sqrt (n * m / u) + K * (A * sqrt (n * (u * m)) * ((u * m) / n) ^ ε) := by
        have := hRk (u * m) (by positivity)
        nlinarith
    _ = 2 * C * sqrt (n * m) / sqrt u := hval
    _ = 2 * C / sqrt u * sqrt (n * m) := by ring
    _ ≤ A * Tp ^ (ε / (2 + 2 * ε)) * sqrt (n * m) :=
        mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)
    _ = A * sqrt (n * m) * Tp ^ (ε / (2 + 2 * ε)) := by ring


/-- **One step of the recursion** (horizons `m ≥ n`). If the depth-`k` bound is `A·√(n m')·(m'/n)^ε` at every horizon,
and the depth-`(k+1)` bound at `m` is `≤ C√(n m/u) + K·R_k(u m)` for every `u ∈ (0, u₀]`, then with `A = 4C²K` the depth-
`(k+1)` bound at `m` is `≤ A·√(n m)·(m/n)^{ε/(2+2ε)}`, provided `C, K ≥ 1`, `0 < u₀ ≤ 1` and `C/K ≤ u₀²`. -/
theorem step {n m C K u0 ε R' : ℝ} {Rk : ℝ → ℝ} (hn : 0 < n) (hnm : n ≤ m) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hu0 : 0 < u0) (hu1 : u0 ≤ 1) (hCK : C / K ≤ u0 ^ 2) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hRk : ∀ m' : ℝ, 0 < m' → Rk m' ≤ 4 * C ^ 2 * K * sqrt (n * m') * (m' / n) ^ ε)
    (hstep : ∀ u : ℝ, 0 < u → u ≤ u0 → R' ≤ C * sqrt (n * m / u) + K * Rk (u * m)) :
    R' ≤ 4 * C ^ 2 * K * sqrt (n * m) * (m / n) ^ (ε / (2 + 2 * ε)) := by
  have hmem := ustar_mem hC hK hu0 hu1 hCK hε hε2 ((one_le_div hn).2 hnm)
  exact stepAt hn hnm hC hK hε hε2 hRk (hstep _ hmem.1 hmem.2)

lemma base_eq {n m : ℝ} (hn : 0 < n) (hm : 0 < m) : sqrt (n * m) * (m / n) ^ ((1 : ℝ) / 2) = m := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
  have : n * m * (m / n) = m * m := by field_simp
  rw [this, Real.sqrt_mul_self hm.le]

/-- **The recursion of P0150 §4, at the explicit rates.** Let `R k m` be a regret bound at depth `k` and horizon `m`.
Assume the trivial bound `R k m ≤ m` at EVERY depth `k` (true for any regret, P0001's `regret_le`; it is used for
horizons `m ≤ n`), and P0150's one-level inequality (★) only at horizons `m ≥ n` and only at the ONE rate
`u = ustar C K ε_k (m/n)`: `R (k+1) m ≤ C√(n m/u) + K·R k (u m)`. If `C, K ≥ 1`, then
`R k m ≤ 4C²K·√(n m)·(m/n)^{ε_k}` at every depth `k` and horizon `m > 0`, with `ε₀ = 1/2`, `ε_{k+1} = ε_k/(2 + 2ε_k)`.
A machine family built with these rates must also check that they are admissible for its design: `ustar_mem`
gives `ustar ≤ u₀` when `0 < u₀ ≤ 1` and `C/K ≤ u₀²`. -/
theorem rate_rec_at {n C K : ℝ} (R : ℕ → ℝ → ℝ) (hn : 0 < n) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (htriv : ∀ k m, 0 < m → R k m ≤ m)
    (hstep : ∀ k m, n ≤ m → R (k + 1) m ≤ C * sqrt (n * m / ustar C K (eps k) (m / n)) +
      K * R k (ustar C K (eps k) (m / n) * m)) :
    ∀ k m, 0 < m → R k m ≤ 4 * C ^ 2 * K * sqrt (n * m) * (m / n) ^ eps k := by
  have hA1 : 1 ≤ 4 * C ^ 2 * K := by
    have : 1 ≤ C ^ 2 := one_le_pow₀ hC
    nlinarith
  intro k
  induction k with
  | zero =>
    intro m hm
    have h := htriv 0 m hm
    have hb : m = sqrt (n * m) * (m / n) ^ eps 0 := by rw [show eps 0 = 1 / 2 from rfl]; exact (base_eq hn hm).symm
    have hpos : 0 ≤ sqrt (n * m) * (m / n) ^ eps 0 := by positivity
    calc R 0 m ≤ m := h
      _ = 1 * (sqrt (n * m) * (m / n) ^ eps 0) := by rw [one_mul]; exact hb
      _ ≤ 4 * C ^ 2 * K * (sqrt (n * m) * (m / n) ^ eps 0) := mul_le_mul_of_nonneg_right hA1 hpos
      _ = 4 * C ^ 2 * K * sqrt (n * m) * (m / n) ^ eps 0 := by ring
  | succ k ih =>
    intro m hm
    rcases le_or_gt m n with hmn | hnm
    · have h1 := small_horizon hm hmn (eps_pos (k + 1)) (eps_le_half (k + 1))
      have hpos : 0 ≤ sqrt (n * m) * (m / n) ^ eps (k + 1) := by positivity
      calc R (k + 1) m ≤ m := htriv _ m hm
        _ ≤ 1 * (sqrt (n * m) * (m / n) ^ eps (k + 1)) := by rw [one_mul]; exact h1
        _ ≤ 4 * C ^ 2 * K * (sqrt (n * m) * (m / n) ^ eps (k + 1)) := mul_le_mul_of_nonneg_right hA1 hpos
        _ = 4 * C ^ 2 * K * sqrt (n * m) * (m / n) ^ eps (k + 1) := by ring
    · have := stepAt (Rk := R k) (R' := R (k + 1) m) hn hnm.le hC hK (eps_pos k) (eps_le_half k) ih
        (hstep k m hnm.le)
      simpa [eps] using this

/-- **The recursion of P0150 §4, infimum form.** As `rate_rec_at`, with (★) assumed for every `u ∈ (0, u₀]` at every
horizon. This is the form satisfied by an infimum-defined bound `R (k+1) m = min(m, inf_u …)`; a machine family built
with one rate per (depth, horizon) should use `rate_rec_at` instead. Needs `0 < u₀ ≤ 1` and `C/K ≤ u₀²`. -/
theorem rate_rec {n C K u0 : ℝ} (R : ℕ → ℝ → ℝ) (hn : 0 < n) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hu0 : 0 < u0) (hu1 : u0 ≤ 1) (hCK : C / K ≤ u0 ^ 2)
    (htriv : ∀ k m, 0 < m → R k m ≤ m)
    (hstep : ∀ k m, 0 < m → ∀ u, 0 < u → u ≤ u0 → R (k + 1) m ≤ C * sqrt (n * m / u) + K * R k (u * m)) :
    ∀ k m, 0 < m → R k m ≤ 4 * C ^ 2 * K * sqrt (n * m) * (m / n) ^ eps k := by
  refine rate_rec_at R hn hC hK htriv (fun k m hnm => ?_)
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  have hmem := ustar_mem hC hK hu0 hu1 hCK (eps_pos k) (eps_le_half k) ((one_le_div hn).2 hnm)
  exact hstep k m hm _ hmem.1 hmem.2

/-- From the depth-`k` bound to `√(n m)`: for `n ≤ m ≤ n·2^{2^{k+1}}`, `(m/n)^{ε_k} ≤ 2`. -/
lemma pow_eps_le_two {n m : ℝ} (hn : 0 < n) (k : ℕ) (hnm : n ≤ m) (hmk : m ≤ n * 2 ^ (2 ^ (k + 1) : ℕ)) :
    (m / n) ^ eps k ≤ 2 := by
  have hq1 : 1 ≤ m / n := (one_le_div hn).2 hnm
  have hq2 : m / n ≤ (2 : ℝ) ^ (2 ^ (k + 1) : ℕ) := (div_le_iff₀ hn).2 (by linarith [mul_comm n ((2 : ℝ) ^ (2 ^ (k + 1) : ℕ))])
  calc (m / n) ^ eps k ≤ (m / n) ^ ((1 / 2 : ℝ) ^ (k + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hq1 (eps_le_pow k)
    _ ≤ ((2 : ℝ) ^ (2 ^ (k + 1) : ℕ)) ^ ((1 / 2 : ℝ) ^ (k + 1)) :=
        Real.rpow_le_rpow (by linarith) hq2 (by positivity)
    _ = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have : ((2 ^ (k + 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1) = 1 := by
          push_cast; rw [← mul_pow]; norm_num
        rw [this, Real.rpow_one]

/-- **Depth `k` suffices up to `m = n·2^{2^{k+1}}`** (explicit-rate form): there `R k m ≤ 8C²K·√(n m)`. In particular
`k = ⌈log₂ log₂ (T/n)⌉` gives `Õ(√(nT))` at horizon `T`. -/
theorem rate_rec_sqrt_at {n C K : ℝ} (R : ℕ → ℝ → ℝ) (hn : 0 < n) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (htriv : ∀ k m, 0 < m → R k m ≤ m)
    (hstep : ∀ k m, n ≤ m → R (k + 1) m ≤ C * sqrt (n * m / ustar C K (eps k) (m / n)) +
      K * R k (ustar C K (eps k) (m / n) * m))
    (k : ℕ) {m : ℝ} (hnm : n ≤ m) (hmk : m ≤ n * 2 ^ (2 ^ (k + 1) : ℕ)) :
    R k m ≤ 8 * C ^ 2 * K * sqrt (n * m) := by
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  have h := rate_rec_at R hn hC hK htriv hstep k m hm
  have hA : 0 ≤ 4 * C ^ 2 * K * sqrt (n * m) := by positivity
  calc R k m ≤ 4 * C ^ 2 * K * sqrt (n * m) * (m / n) ^ eps k := h
    _ ≤ 4 * C ^ 2 * K * sqrt (n * m) * 2 := mul_le_mul_of_nonneg_left (pow_eps_le_two hn k hnm hmk) hA
    _ = 8 * C ^ 2 * K * sqrt (n * m) := by ring

/-- **Depth `k` suffices up to `m = n·2^{2^{k+1}}`** (infimum form, as `rate_rec`). -/
theorem rate_rec_sqrt {n C K u0 : ℝ} (R : ℕ → ℝ → ℝ) (hn : 0 < n) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hu0 : 0 < u0) (hu1 : u0 ≤ 1) (hCK : C / K ≤ u0 ^ 2)
    (htriv : ∀ k m, 0 < m → R k m ≤ m)
    (hstep : ∀ k m, 0 < m → ∀ u, 0 < u → u ≤ u0 → R (k + 1) m ≤ C * sqrt (n * m / u) + K * R k (u * m))
    (k : ℕ) {m : ℝ} (hnm : n ≤ m) (hmk : m ≤ n * 2 ^ (2 ^ (k + 1) : ℕ)) :
    R k m ≤ 8 * C ^ 2 * K * sqrt (n * m) := by
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  have h := rate_rec R hn hC hK hu0 hu1 hCK htriv hstep k m hm
  have hA : 0 ≤ 4 * C ^ 2 * K * sqrt (n * m) := by positivity
  calc R k m ≤ 4 * C ^ 2 * K * sqrt (n * m) * (m / n) ^ eps k := h
    _ ≤ 4 * C ^ 2 * K * sqrt (n * m) * 2 := mul_le_mul_of_nonneg_left (pow_eps_le_two hn k hnm hmk) hA
    _ = 8 * C ^ 2 * K * sqrt (n * m) := by ring

end Pool.P0165
