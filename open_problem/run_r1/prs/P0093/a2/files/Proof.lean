import Pool.P0093.Statement
import Pool.P0087.Assembly
import Pool.P0015.Reduction
import Pool.P0021.Proof

/-!
# Proof of `QuarterRate`: from P0087's K-query regret bound to a single-query rate

For `2 ≤ n` with `n⁵ ≤ T`:
* `Bbf n T = ⌊(T/n)^{1/4}⌋` (`Nat.sqrt ∘ Nat.sqrt`), the block length of P0015's reduction (`≥ n`).
* `B = Bbf²` days per epoch, and `NEf n T = (T/Bbf − 1)/B` epochs, so `(NE·B + 1)·Bbf ≤ T` with slack `≤ Bbf³`
  (`Bbf_facts`, `NEf_facts`).
* `kmach n T`: P0078's K-query machine with P0079's parameters and `η = 1/Bbf`.
* `smach n T`: P0015's `blockMachine` on it, with P0001's `withClock T`.

The regret chain is: P0001 `regret_withClock`; P0015 `regret_le_regret_add` (padding) and `regret_blockMachine_le`
(blocking); P0087 `regret_concrete` (the K-query bound); `params_le` (P0079's parameters are `O(log^5)`); `bad_le`
(the failure term is `O(B·log²)`); `arith_bound` (all terms are `O(log⁶)·(T/Bbf + n·Bbf³)`, and both scales are
`≤ 2·n^{1/4}T^{3/4}` by comparing fourth powers, `le_of_pow4`, `quarter_pow4`).
This gives `smach_regret`. `smach_memBits` adds up P0084's `memBits_mach_le`, P0015's `memBits_blockMachine`
and the clock. Otherwise (`n = 1` or `n⁵ > T`), the family uses P0021's `trivialMachine`.
-/

open Finset Real Pool.P0001 Pool.P0079

namespace Pool.P0093

/-- `Nat.log 2` against the natural logarithm. -/
theorem natLog_le (x : ℕ) : (Nat.log 2 x : ℝ) ≤ 2 * Real.log x := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; simp
  have hpow : (2 : ℝ) ^ Nat.log 2 x ≤ x := by exact_mod_cast Nat.pow_log_le_self 2 h.ne'
  have hl : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log x := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h0 : (0 : ℝ) ≤ Nat.log 2 x := Nat.cast_nonneg _
  nlinarith


section Params

variable (n NE Bd : ℕ) (Λ : ℝ)

/-- Polylogarithmic bounds on P0079's parameters, from bounds on the logarithms involved. -/
theorem params_le (hΛ : 1 ≤ Λ) (h1 : (Nat.log 2 NE : ℝ) ≤ 2 * Λ) (h2 : (Nat.log 2 (Bd * NE) : ℝ) ≤ 2 * Λ)
    (h3 : Real.log (NE * n + 1) ≤ 2 * Λ) (h4 : Real.log (NE + 1) ≤ 2 * Λ) :
    (Lp NE : ℝ) + 2 ≤ 5 * Λ ∧ (Kp NE Bd : ℝ) ≤ 16 * Λ ∧ (Sp n NE Bd : ℝ) ≤ 402000 * Λ ^ 5 := by
  have hLp : (Lp NE : ℝ) ≤ 2 * Λ + 1 := by unfold Lp; push_cast; linarith
  have hRp : (Rp NE Bd : ℝ) ≤ 2 * Λ + 2 := by unfold Rp; push_cast; linarith
  have hRp1 : (1 : ℝ) ≤ Rp NE Bd := by exact_mod_cast Rp_pos NE Bd
  have hlog0 : 0 ≤ Real.log (NE * n + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ NE * n := by positivity
    linarith)
  have hl2R : Real.log (2 * Rp NE Bd) ≤ 2 * Rp NE Bd := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * Rp NE Bd by positivity); linarith
  have hpp : 1 / pp NE Bd = 64 * Rp NE Bd * (Lp NE + 1) := by unfold pp; field_simp
  have hkk : (kkp n NE Bd : ℝ) ≤ 25000 * Λ ^ 4 := by
    unfold kkp
    have hc := Nat.ceil_lt_add_one (show 0 ≤ ((Rp NE Bd + 4) * Real.log (NE * n + 1) + Real.log (2 * Rp NE Bd)) /
      pp NE Bd by
        apply div_nonneg _ (pp_pos NE Bd).le
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * Rp NE Bd by linarith)
        positivity)
    have hnum : (Rp NE Bd + 4) * Real.log (NE * n + 1) + Real.log (2 * Rp NE Bd) ≤
        (2 * Λ + 6) * (2 * Λ) + (4 * Λ + 4) := by
      have : (Rp NE Bd : ℝ) + 4 ≤ 2 * Λ + 6 := by linarith
      nlinarith
    have hdiv : ((Rp NE Bd + 4) * Real.log (NE * n + 1) + Real.log (2 * Rp NE Bd)) / pp NE Bd =
        ((Rp NE Bd + 4) * Real.log (NE * n + 1) + Real.log (2 * Rp NE Bd)) * (64 * Rp NE Bd * (Lp NE + 1)) := by
      rw [← hpp]; ring
    rw [hdiv] at hc ⊢
    have hLp0 : (0 : ℝ) ≤ Lp NE := Nat.cast_nonneg _
    have hfac : 64 * (Rp NE Bd : ℝ) * (Lp NE + 1) ≤ 64 * (2 * Λ + 2) * (2 * Λ + 2) := by
      have : (0 : ℝ) ≤ Rp NE Bd := by linarith
      have h' : (Lp NE : ℝ) + 1 ≤ 2 * Λ + 2 := by linarith
      have := mul_le_mul hRp h' (by positivity) (by linarith)
      nlinarith
    have hnum0 : 0 ≤ (Rp NE Bd + 4) * Real.log (NE * n + 1) + Real.log (2 * Rp NE Bd) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * Rp NE Bd by linarith)
      positivity
    have hprod : ((Rp NE Bd + 4) * Real.log (NE * n + 1) + Real.log (2 * Rp NE Bd)) * (64 * Rp NE Bd * (Lp NE + 1))
        ≤ ((2 * Λ + 6) * (2 * Λ) + (4 * Λ + 4)) * (64 * (2 * Λ + 2) * (2 * Λ + 2)) :=
      mul_le_mul hnum hfac (by positivity) (by positivity)
    have hpoly : ((2 * Λ + 6) * (2 * Λ) + (4 * Λ + 4)) * (64 * (2 * Λ + 2) * (2 * Λ + 2)) + 1 ≤ 25000 * Λ ^ 4 := by
      have h2 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ (by norm_num)
      have h3 : Λ ^ 3 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ (by norm_num)
      have h1 : Λ ≤ Λ ^ 4 := by
        calc Λ = Λ ^ 1 := (pow_one Λ).symm
          _ ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ (by norm_num)
      have h0 : (1 : ℝ) ≤ Λ ^ 4 := one_le_pow₀ hΛ
      nlinarith
    linarith
  have hM0 : M0p n NE Bd ≤ 401000 * Λ ^ 5 := by
    unfold M0p
    have hk0 : (0 : ℝ) ≤ kkp n NE Bd := Nat.cast_nonneg _
    have hR0 : (0 : ℝ) ≤ Rp NE Bd := by linarith
    have e1 : 16 * (Rp NE Bd : ℝ) ≤ 16 * (2 * Λ + 2) := by linarith
    have e2 : 4 * (Rp NE Bd : ℝ) * kkp n NE Bd ≤ 4 * (2 * Λ + 2) * (25000 * Λ ^ 4) := by
      have := mul_le_mul hRp hkk hk0 (by linarith)
      linarith
    have e3 : 96 * (Rp NE Bd : ℝ) * Real.log (NE * n + 1) ≤ 96 * (2 * Λ + 2) * (2 * Λ) := by
      have := mul_le_mul hRp h3 hlog0 (by linarith)
      linarith
    have h5 : Λ ^ 4 ≤ Λ ^ 5 := pow_le_pow_right₀ hΛ (by norm_num)
    have h2 : Λ ^ 2 ≤ Λ ^ 5 := pow_le_pow_right₀ hΛ (by norm_num)
    have h1 : Λ ≤ Λ ^ 5 := by
      calc Λ = Λ ^ 1 := (pow_one Λ).symm
        _ ≤ Λ ^ 5 := pow_le_pow_right₀ hΛ (by norm_num)
    have h0 : (1 : ℝ) ≤ Λ ^ 5 := one_le_pow₀ hΛ
    have : Λ * Λ ^ 4 = Λ ^ 5 := by ring
    nlinarith
  have hs0 : (s0p NE : ℝ) ≤ 6 * Λ := by
    unfold s0p
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * Real.log (NE + 1) by
      have := Real.log_nonneg (show (1 : ℝ) ≤ NE + 1 by have : (0:ℝ) ≤ NE := Nat.cast_nonneg _; linarith)
      positivity)
    push_cast
    linarith
  refine ⟨by linarith, by unfold Kp; push_cast; linarith, ?_⟩
  unfold Sp
  have hc := Nat.ceil_lt_add_one (M0p_nonneg n NE Bd)
  push_cast
  have h1 : Λ ≤ Λ ^ 5 := by
    calc Λ = Λ ^ 1 := (pow_one Λ).symm
      _ ≤ Λ ^ 5 := pow_le_pow_right₀ hΛ (by norm_num)
  have h0 : (1 : ℝ) ≤ Λ ^ 5 := one_le_pow₀ hΛ
  linarith

end Params


section Arith

/-- The failure term of the concrete bound is `O(B·(Lp+1)·Kp)`. -/
theorem bad_le (n NE B : ℕ) (hn : 1 ≤ n) (hNE : 1 ≤ NE) :
    3 * NE * B * (NE * exp (exp 1 - 2 - s0p NE) +
        NE * (Lp NE + 1) * Kp NE B * (2 * exp (-(3 * Real.log ((NE * n : ℕ) + 1))))) ≤
      3 * B + 6 * B * ((Lp NE + 1) * Kp NE B) := by
  have hNE1 : (1 : ℝ) ≤ NE := by exact_mod_cast hNE
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hLK : (0 : ℝ) ≤ (Lp NE + 1) * Kp NE B := by positivity
  -- first part
  have hs : 2 * Real.log (NE + 1) + 1 ≤ (s0p NE : ℝ) := by
    unfold s0p; push_cast
    linarith [Nat.le_ceil (2 * Real.log ((NE : ℝ) + 1))]
  have he1 : exp (exp 1 - 2 - s0p NE) ≤ 1 / ((NE : ℝ) + 1) ^ 2 := by
    have h3 : exp 1 - 2 - (s0p NE : ℝ) ≤ -(2 * Real.log (NE + 1)) := by
      have := Real.exp_one_lt_d9; linarith
    calc exp (exp 1 - 2 - s0p NE) ≤ exp (-(2 * Real.log (NE + 1))) := Real.exp_le_exp.mpr h3
      _ = 1 / ((NE : ℝ) + 1) ^ 2 := by
          have : (2 : ℝ) * Real.log (NE + 1) = Real.log (((NE : ℝ) + 1) ^ 2) := by
            rw [Real.log_pow]; norm_num
          rw [this, Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hA : (NE : ℝ) * (NE * exp (exp 1 - 2 - s0p NE)) ≤ 1 := by
    have : (NE : ℝ) * (NE * (1 / ((NE : ℝ) + 1) ^ 2)) ≤ 1 := by
      rw [show (NE : ℝ) * (NE * (1 / ((NE : ℝ) + 1) ^ 2)) = (NE / (NE + 1)) ^ 2 by field_simp]
      have : (NE : ℝ) / (NE + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith [div_nonneg (Nat.cast_nonneg NE : (0 : ℝ) ≤ NE) (by positivity : (0:ℝ) ≤ NE + 1)]
    calc (NE : ℝ) * (NE * exp (exp 1 - 2 - s0p NE)) ≤ (NE : ℝ) * (NE * (1 / ((NE : ℝ) + 1) ^ 2)) := by
          gcongr
      _ ≤ 1 := this
  -- second part
  have he2 : exp (-(3 * Real.log ((NE * n : ℕ) + 1))) = 1 / (((NE * n : ℕ) : ℝ) + 1) ^ 3 := by
    have : (3 : ℝ) * Real.log (((NE * n : ℕ) : ℝ) + 1) = Real.log ((((NE * n : ℕ) : ℝ) + 1) ^ 3) := by
      rw [Real.log_pow]; norm_num
    rw [this, Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hB2 : (NE : ℝ) * NE * (1 / (((NE * n : ℕ) : ℝ) + 1) ^ 3) ≤ 1 := by
    have hge : (NE : ℝ) * NE ≤ (((NE * n : ℕ) : ℝ) + 1) ^ 3 := by
      push_cast
      have : (NE : ℝ) ≤ NE * n := by nlinarith
      have h1 : (NE : ℝ) ≤ NE * n + 1 := by linarith
      nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ NE) h1 2]
    rw [mul_one_div, div_le_one (by positivity)]
    exact hge
  rw [he2]
  have : 3 * NE * B * (NE * (Lp NE + 1) * Kp NE B * (2 * (1 / (((NE * n : ℕ) : ℝ) + 1) ^ 3))) =
      6 * B * ((Lp NE + 1) * Kp NE B) * ((NE : ℝ) * NE * (1 / (((NE * n : ℕ) : ℝ) + 1) ^ 3)) := by ring
  have hC : 6 * B * ((Lp NE + 1) * Kp NE B) * ((NE : ℝ) * NE * (1 / (((NE * n : ℕ) : ℝ) + 1) ^ 3)) ≤
      6 * B * ((Lp NE + 1) * Kp NE B) := by
    have := mul_le_mul_of_nonneg_left hB2 (show (0 : ℝ) ≤ 6 * B * ((Lp NE + 1) * Kp NE B) by positivity)
    linarith
  have hD : 3 * NE * B * (NE * exp (exp 1 - 2 - s0p NE)) ≤ 3 * B := by
    have := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ 3 * B by positivity)
    nlinarith
  nlinarith

/-- `x ≤ y` from `x⁴ ≤ y⁴` for nonnegative reals. -/
theorem le_of_pow4 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 4 ≤ y ^ 4) : x ≤ y :=
  (pow_le_pow_iff_left₀ hx hy (by norm_num)).mp h

/-- `(n^{1/4} T^{3/4})^4 = n T³`. -/
theorem quarter_pow4 {n T : ℝ} (hn : 0 ≤ n) (hT : 0 ≤ T) :
    (n ^ ((1 : ℝ) / 4) * T ^ ((3 : ℝ) / 4)) ^ 4 = n * T ^ 3 := by
  rw [mul_pow, ← Real.rpow_natCast (n ^ _), ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hn,
    ← Real.rpow_mul hT]
  norm_num

end Arith


section Choice

/-- Block length `⌊(T/n)^{1/4}⌋`. -/
def Bbf (n T : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (T / n))

/-- Number of epochs. -/
def NEf (n T : ℕ) : ℕ := (T / Bbf n T - 1) / (Bbf n T) ^ 2

theorem Bbf_facts {n T : ℕ} (hn : 2 ≤ n) (h5 : n ^ 5 ≤ T) :
    n ≤ Bbf n T ∧ (Bbf n T) ^ 4 ≤ T / n ∧ T / n < (Bbf n T + 1) ^ 4 := by
  set q := T / n
  have hq : n ^ 4 ≤ q := by
    rw [Nat.le_div_iff_mul_le (by omega)]; calc n ^ 4 * n = n ^ 5 := by ring
      _ ≤ T := h5
  refine ⟨?_, ?_, ?_⟩
  · have h1 : n ^ 2 ≤ Nat.sqrt q := by
      have := Nat.sqrt_le_sqrt hq
      rwa [show n ^ 4 = (n ^ 2) * (n ^ 2) by ring, Nat.sqrt_eq] at this
    have := Nat.sqrt_le_sqrt h1
    rwa [show n ^ 2 = n * n by ring, Nat.sqrt_eq] at this
  · have h1 := Nat.sqrt_le' (Nat.sqrt q)
    have h2 := Nat.sqrt_le' q
    calc (Bbf n T) ^ 4 = ((Nat.sqrt (Nat.sqrt q)) ^ 2) ^ 2 := by unfold Bbf; ring
      _ ≤ (Nat.sqrt q) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ q := h2
  · have h1 := Nat.lt_succ_sqrt' q
    have h2 := Nat.lt_succ_sqrt' (Nat.sqrt q)
    have h3 : Nat.sqrt q + 1 ≤ (Bbf n T + 1) ^ 2 := h2
    calc q < (Nat.sqrt q + 1) ^ 2 := h1
      _ ≤ ((Bbf n T + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (Bbf n T + 1) ^ 4 := by ring

theorem NEf_facts {n T : ℕ} (hn : 2 ≤ n) (h5 : n ^ 5 ≤ T) :
    1 ≤ NEf n T ∧ (NEf n T * (Bbf n T) ^ 2 + 1) * Bbf n T ≤ T ∧
      T - (NEf n T * (Bbf n T) ^ 2 + 1) * Bbf n T ≤ (Bbf n T) ^ 3 ∧
      NEf n T * (Bbf n T) ^ 2 * Bbf n T ≤ T := by
  obtain ⟨hnB, h4, -⟩ := Bbf_facts hn h5
  set Bb := Bbf n T
  have hB2 : 2 ≤ Bb := le_trans hn hnB
  have hT : n * (T / n) ≤ T := Nat.mul_div_le T n
  have hB3 : Bb ≤ Bb ^ 3 := by nlinarith [Nat.pow_le_pow_left (show 1 ≤ Bb by omega) 2]
  have hB31 : 1 ≤ Bb ^ 3 := by omega
  have hBb4 : 2 * Bb ^ 4 ≤ T := by
    calc 2 * Bb ^ 4 ≤ n * (T / n) := Nat.mul_le_mul hn h4
      _ ≤ T := hT
  have hdiv : 2 * Bb ^ 3 ≤ T / Bb := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 2 * Bb ^ 3 * Bb = 2 * Bb ^ 4 := by ring
      _ ≤ T := hBb4
  have hsq : Bb ^ 2 ≤ T / Bb - 1 := by
    have : Bb ^ 2 + 1 ≤ 2 * Bb ^ 3 := by nlinarith [Nat.pow_le_pow_left hB2 2]
    omega
  have hNE1 : 1 ≤ NEf n T := by
    unfold NEf
    rw [Nat.le_div_iff_mul_le (by positivity)]
    simpa using hsq
  have hNEB : NEf n T * Bb ^ 2 ≤ T / Bb - 1 := Nat.div_mul_le_self _ _
  have hT1 : (NEf n T * Bb ^ 2 + 1) ≤ T / Bb := by omega
  have hle : (NEf n T * Bb ^ 2 + 1) * Bb ≤ T :=
    le_trans (Nat.mul_le_mul_right Bb hT1) (Nat.div_mul_le_self T Bb)
  refine ⟨hNE1, hle, ?_, ?_⟩
  · have hlt1 : T < T / Bb * Bb + Bb := Nat.lt_div_mul_add (by omega)
    have hlt2 : T / Bb - 1 < NEf n T * Bb ^ 2 + Bb ^ 2 := by
      have := Nat.lt_div_mul_add (a := T / Bb - 1) (b := Bb ^ 2) (by positivity)
      unfold NEf; exact this
    have h1 : 1 ≤ T / Bb := by omega
    have h3 : T / Bb ≤ NEf n T * Bb ^ 2 + Bb ^ 2 := by omega
    have h4 : T / Bb * Bb ≤ (NEf n T * Bb ^ 2 + Bb ^ 2) * Bb := Nat.mul_le_mul_right Bb h3
    have h5 : (NEf n T * Bb ^ 2 + Bb ^ 2) * Bb = (NEf n T * Bb ^ 2 + 1) * Bb + (Bb ^ 3 - Bb) := by
      have : Bb ≤ Bb ^ 3 := by nlinarith [Nat.pow_le_pow_left (show 1 ≤ Bb by omega) 2]
      have e : Bb ^ 2 * Bb = Bb ^ 3 := by ring
      rw [add_mul, add_mul, one_mul, e]
      omega
    omega
  · calc NEf n T * Bb ^ 2 * Bb ≤ (NEf n T * Bb ^ 2 + 1) * Bb := Nat.mul_le_mul_right Bb (Nat.le_succ _)
      _ ≤ T := hle

end Choice


section Final1

/-- The final arithmetic. -/
theorem arith_bound (L Bb NE n T lg P Ns LK bad slack Q : ℝ) (hL : 1 ≤ L) (hBb : 2 ≤ Bb) (hn : 2 ≤ n)
    (hNE : 1 ≤ NE) (hlg0 : 0 ≤ lg) (hlg : lg ≤ L) (hP0 : 0 ≤ P) (hP : P ≤ 2010005 * L ^ 6)
    (hNs0 : 0 ≤ Ns) (hNs : Ns ≤ 2010000 * L ^ 6) (hLK0 : 0 ≤ LK) (hLK : LK ≤ 80 * L ^ 2)
    (hbad : bad ≤ 3 * Bb ^ 2 + 6 * Bb ^ 2 * LK) (hslack : slack ≤ Bb ^ 3)
    (hNEB : NE * Bb ^ 2 * Bb ≤ T) (hT16 : T ≤ 16 * n * Bb ^ 4) (hnB : n * Bb ^ 4 ≤ T)
    (hQ0 : 0 ≤ Q) (hQ : Q ^ 4 = n * T ^ 3) :
    Bb * (1 + (1 + (lg / (1 / Bb) + 1 / Bb / 2 * Bb ^ 2)) * NE + 2 * n * Bb ^ 2 * P + bad) +
        Ns * (NE * Bb ^ 2 + 1) + slack ≤ 20000000 * L ^ 6 * Q := by
  have hBb0 : 0 < Bb := by linarith
  have hT0 : 0 < T := by nlinarith [pow_pos hBb0 4]
  set X := T / Bb with hX
  have hX0 : 0 ≤ X := by positivity
  have hNEX : NE * Bb ^ 2 ≤ X := by rw [hX, le_div_iff₀ hBb0]; linarith
  -- the two scales
  have hXQ : X ≤ 2 * Q := by
    apply le_of_pow4 hX0 (by positivity)
    rw [mul_pow, hQ, hX, div_pow]
    rw [div_le_iff₀ (by positivity)]
    have : T ^ 4 = T * T ^ 3 := by ring
    rw [this]
    have hT3 : 0 ≤ T ^ 3 := by positivity
    nlinarith
  have hBQ : n * Bb ^ 3 ≤ Q := by
    apply le_of_pow4 (by positivity) hQ0
    rw [hQ]
    have h1 : (n * Bb ^ 4) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by positivity) hnB 3
    have hn0 : 0 < n := by linarith
    calc (n * Bb ^ 3) ^ 4 = n * (n ^ 3 * Bb ^ 12) := by ring
      _ = n * (n * Bb ^ 4) ^ 3 := by ring
      _ ≤ n * T ^ 3 := mul_le_mul_of_nonneg_left h1 hn0.le
  -- simplify the regret expression
  have e1 : lg / (1 / Bb) = lg * Bb := by field_simp
  have e2 : 1 / Bb / 2 * Bb ^ 2 = Bb / 2 := by field_simp
  rw [e1, e2]
  have hb3 : 1 ≤ Bb ^ 3 := one_le_pow₀ (by linarith)
  have hB3 : Bb ^ 3 ≤ n * Bb ^ 3 := le_mul_of_one_le_left (by positivity) (by linarith)
  have hnb1 : 1 ≤ n * Bb ^ 3 := le_trans hb3 hB3
  have hL6 : L ≤ L ^ 6 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 6 := pow_le_pow_right₀ hL (by norm_num)
  have hL2 : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ hL (by norm_num)
  have hL1 : 1 ≤ L ^ 6 := one_le_pow₀ hL
  have hBbB3 : Bb ≤ Bb ^ 3 := by
    calc Bb = Bb ^ 1 := (pow_one Bb).symm
      _ ≤ Bb ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  -- term by term
  have t1 : Bb * ((1 + (lg * Bb + Bb / 2)) * NE) ≤ 3 * L * X := by
    have : Bb * ((1 + (lg * Bb + Bb / 2)) * NE) = NE * Bb + lg * (NE * Bb ^ 2) + NE * Bb ^ 2 / 2 := by ring
    rw [this]
    have hNB : NE * Bb ≤ NE * Bb ^ 2 := by nlinarith
    have : lg * (NE * Bb ^ 2) ≤ L * X := mul_le_mul hlg hNEX (by positivity) (by linarith)
    nlinarith
  have t2 : Bb * (2 * n * Bb ^ 2 * P) ≤ 2 * 2010005 * L ^ 6 * (n * Bb ^ 3) := by
    have : Bb * (2 * n * Bb ^ 2 * P) = 2 * P * (n * Bb ^ 3) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hP (show 0 ≤ n * Bb ^ 3 by positivity)
    nlinarith
  have t3 : Bb * bad ≤ 483 * L ^ 6 * (n * Bb ^ 3) := by
    have h1 : Bb * bad ≤ Bb * (3 * Bb ^ 2 + 6 * Bb ^ 2 * LK) := mul_le_mul_of_nonneg_left hbad hBb0.le
    have h2 : Bb * (3 * Bb ^ 2 + 6 * Bb ^ 2 * LK) = Bb ^ 3 * (3 + 6 * LK) := by ring
    have h3 : 3 + 6 * LK ≤ 483 * L ^ 6 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Bb ^ 3 by positivity)
    nlinarith
  have t4 : Ns * (NE * Bb ^ 2 + 1) ≤ 2010000 * L ^ 6 * (X + n * Bb ^ 3) := by
    have h1 : NE * Bb ^ 2 + 1 ≤ X + n * Bb ^ 3 := by linarith
    have := mul_le_mul hNs h1 (by positivity) (by positivity)
    linarith
  have hnL : n * Bb ^ 3 ≤ L ^ 6 * (n * Bb ^ 3) := le_mul_of_one_le_left (by positivity) hL1
  have t5 : Bb * 1 ≤ L ^ 6 * (n * Bb ^ 3) := by linarith
  have t6 : slack ≤ L ^ 6 * (n * Bb ^ 3) := by linarith
  have hsum : Bb * (1 + (1 + (lg * Bb + Bb / 2)) * NE + 2 * n * Bb ^ 2 * P + bad) +
      Ns * (NE * Bb ^ 2 + 1) + slack ≤
      (3 * L + 2010000 * L ^ 6) * X + (2 * 2010005 + 483 + 2010000 + 2) * L ^ 6 * (n * Bb ^ 3) := by
    have : Bb * (1 + (1 + (lg * Bb + Bb / 2)) * NE + 2 * n * Bb ^ 2 * P + bad) =
        Bb * 1 + Bb * ((1 + (lg * Bb + Bb / 2)) * NE) + Bb * (2 * n * Bb ^ 2 * P) + Bb * bad := by ring
    rw [this]
    linarith
  have hfin1 : (3 * L + 2010000 * L ^ 6) * X ≤ 2010003 * L ^ 6 * (2 * Q) := by
    have h1 : 3 * L + 2010000 * L ^ 6 ≤ 2010003 * L ^ 6 := by linarith
    exact mul_le_mul h1 hXQ hX0 (by positivity)
  have hfin2 : (2 * 2010005 + 483 + 2010000 + 2) * L ^ 6 * (n * Bb ^ 3) ≤
      (2 * 2010005 + 483 + 2010000 + 2) * L ^ 6 * Q :=
    mul_le_mul_of_nonneg_left hBQ (by positivity)
  linarith

end Final1


section Instance

open Pool.P0015 Pool.P0078 Pool.P0087

/-- The K-query machine for `(n, T)`: P0078's `mach` with P0079's parameters, `NE = NEf n T` epochs of
`B = (Bbf n T)²` days, rate `η = 1/Bbf n T`. -/
noncomputable def kmach (n T : ℕ) [NeZero n] :
    QMachine n ((Lp (NEf n T) + 2) * Sp n (NEf n T) ((Bbf n T) ^ 2)) :=
  (mach (n := n) (NE := NEf n T) (B := (Bbf n T) ^ 2) (Lt := Lp (NEf n T) + 1)
    (K := Kp (NEf n T) ((Bbf n T) ^ 2)) (R := Rp (NEf n T) ((Bbf n T) ^ 2))
    ((Lp (NEf n T) + 2) * Sp n (NEf n T) ((Bbf n T) ^ 2)) 1 (1 / (Bbf n T : ℝ))
    (Pool.P0062.levPR (Lp (NEf n T))) (ps_mem n)
    ⟨(pp_pos (NEf n T) ((Bbf n T) ^ 2)).le, pp_le_one (NEf n T) ((Bbf n T) ^ 2)⟩).toQ

theorem Bbf_pos {n T : ℕ} (hn : 2 ≤ n) (h5 : n ^ 5 ≤ T) : 0 < Bbf n T :=
  lt_of_lt_of_le (by omega) (Bbf_facts hn h5).1

/-- The single-query machine: P0015's block machine on `kmach`, with P0001's clock. -/
noncomputable def smach (n T : ℕ) [NeZero n] (hn : 2 ≤ n) (h5 : n ^ 5 ≤ T) : Machine n :=
  (blockMachine (Bbf_facts hn h5).1 (Bbf_pos hn h5) (kmach n T)).withClock T

theorem logs_le {n T NE : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T) (hNE : 1 ≤ NE) (hNET : NE ≤ T) :
    Real.log (NE * n) ≤ Real.log (n * T) ∧ Real.log (NE * n + 1) ≤ 2 * Real.log (n * T) ∧
      Real.log (NE + 1) ≤ 2 * Real.log (n * T) := by
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
  have hNE1 : (1 : ℝ) ≤ NE := by exact_mod_cast hNE
  have hNET' : (NE : ℝ) ≤ T := by exact_mod_cast hNET
  have hnT4 : (4 : ℝ) ≤ n * T := by nlinarith
  have h2 : Real.log ((n : ℝ) * T) * 2 = Real.log (((n : ℝ) * T) ^ 2) := by rw [Real.log_pow]; ring
  refine ⟨Real.log_le_log (by positivity) (by nlinarith), ?_, ?_⟩
  · rw [mul_comm 2, h2]
    exact Real.log_le_log (by positivity) (by nlinarith)
  · rw [mul_comm 2, h2]
    exact Real.log_le_log (by positivity) (by nlinarith)

set_option maxHeartbeats 1000000 in
/-- **Regret of the single-query machine** for `2 ≤ n` and `n⁵ ≤ T`. -/
theorem smach_regret (n T : ℕ) [NeZero n] (hn : 2 ≤ n) (h5 : n ^ 5 ≤ T) (ℓ : LossSeq n) :
    regret (smach n T hn h5) ℓ T ≤
      20000000 * Real.log (n * T) ^ 6 * ((n : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4)) := by
  have hnT : n ≤ T := le_trans (by nlinarith [Nat.pow_le_pow_left (show 1 ≤ n by omega) 4]) h5
  obtain ⟨hnB, hB4, hB4'⟩ := Bbf_facts hn h5
  obtain ⟨hNE1, hle, hslack, hNEB⟩ := NEf_facts hn h5
  set Bb := Bbf n T with hBbdef
  set NE := NEf n T with hNEdef
  have hBb2 : 2 ≤ Bb := le_trans hn hnB
  have hBbpos : 0 < Bb := by omega
  -- regret chain
  unfold smach
  rw [regret_withClock]
  have h1 := regret_le_regret_add (M := blockMachine hnB hBbpos (kmach n T)) ℓ hle
  have hR : ∀ ℓ' : LossSeq n, (kmach n T).regret ℓ' (NE * Bb ^ 2 + 1) ≤
      1 + (1 + (Real.log (NE * n) / (1 / (Bb : ℝ)) + 1 / (Bb : ℝ) / 2 * ((Bb ^ 2 : ℕ) : ℝ))) * NE +
        2 * n * ((Bb ^ 2 : ℕ) : ℝ) * ((Lp NE + 2) * (Sp n NE (Bb ^ 2) + 1) : ℕ) +
        3 * NE * ((Bb ^ 2 : ℕ) : ℝ) * (NE * Real.exp (Real.exp 1 - 2 - s0p NE) +
          NE * (Lp NE + 1) * Kp NE (Bb ^ 2) * (2 * Real.exp (-(3 * Real.log ((NE * n : ℕ) + 1))))) := by
    intro ℓ'
    have := regret_concrete (n := n) NE (Bb ^ 2) (by positivity) (η := 1 / (Bb : ℝ)) (by positivity) ℓ'
    exact this
  have h2 := regret_blockMachine_le hnB hBbpos (kmach n T) (NE * Bb ^ 2 + 1) _ hR ℓ
  -- parameters
  set L := Real.log (n * T) with hLdef
  have hL : 1 ≤ L := Pool.P0021.one_le_log_nT hn hnT
  have hBNE : Bb ^ 2 * NE ≤ T := by
    have : Bb ^ 2 * NE ≤ NE * Bb ^ 2 * Bb := by
      calc Bb ^ 2 * NE = NE * Bb ^ 2 * 1 := by ring
        _ ≤ NE * Bb ^ 2 * Bb := Nat.mul_le_mul_left _ (by omega)
    omega
  have hNET : NE ≤ T := by
    have : NE ≤ Bb ^ 2 * NE := Nat.le_mul_of_pos_left NE (by positivity)
    omega
  obtain ⟨hl1, hl2, hl3⟩ := logs_le hn hnT hNE1 hNET
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hnatlog1 : (Nat.log 2 NE : ℝ) ≤ 2 * L := by
    have := natLog_le NE
    have h' : Real.log NE ≤ L := Real.log_le_log (by exact_mod_cast hNE1) (by
      have : (NE : ℝ) ≤ T := by exact_mod_cast hNET
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith)
    linarith
  have hnatlog2 : (Nat.log 2 (Bb ^ 2 * NE) : ℝ) ≤ 2 * L := by
    have := natLog_le (Bb ^ 2 * NE)
    have h' : Real.log ((Bb ^ 2 * NE : ℕ) : ℝ) ≤ L := Real.log_le_log (by
      have : 1 ≤ Bb ^ 2 * NE := by nlinarith
      exact_mod_cast (show 0 < Bb ^ 2 * NE by omega)) (by
      have : ((Bb ^ 2 * NE : ℕ) : ℝ) ≤ T := by exact_mod_cast hBNE
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith)
    linarith
  obtain ⟨hLp, hKp, hSp⟩ := params_le n NE (Bb ^ 2) L hL hnatlog1 hnatlog2 hl2 hl3
  have hbad := bad_le n NE (Bb ^ 2) (by omega) hNE1
  -- scales
  have hnBb : n * Bb ^ 4 ≤ T := le_trans (Nat.mul_le_mul_left n hB4) (Nat.mul_div_le T n)
  have hT16 : T ≤ 16 * n * Bb ^ 4 := by
    have h1 : T < T / n * n + n := Nat.lt_div_mul_add (by omega)
    have h2 : T / n + 1 ≤ (Bb + 1) ^ 4 := hB4'
    have h3 : (Bb + 1) ^ 4 ≤ 16 * Bb ^ 4 := by
      have : Bb + 1 ≤ 2 * Bb := by omega
      calc (Bb + 1) ^ 4 ≤ (2 * Bb) ^ 4 := Nat.pow_le_pow_left this 4
        _ = 16 * Bb ^ 4 := by ring
    have h4 : T / n * n + n ≤ 16 * Bb ^ 4 * n := by
      calc T / n * n + n = (T / n + 1) * n := by ring
        _ ≤ (Bb + 1) ^ 4 * n := Nat.mul_le_mul_right n h2
        _ ≤ 16 * Bb ^ 4 * n := Nat.mul_le_mul_right n h3
    have : 16 * Bb ^ 4 * n = 16 * n * Bb ^ 4 := by ring
    omega
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hQ := quarter_pow4 hn0 hT0.le
  have hLK : ((Lp NE : ℝ) + 1) * Kp NE (Bb ^ 2) ≤ 80 * L ^ 2 := by
    have h1 : (Lp NE : ℝ) + 1 ≤ 5 * L := by linarith
    have := mul_le_mul h1 hKp (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have hP : (((Lp NE + 2) * (Sp n NE (Bb ^ 2) + 1) : ℕ) : ℝ) ≤ 2010005 * L ^ 6 := by
    push_cast
    have h1 := mul_le_mul hLp (show (Sp n NE (Bb ^ 2) : ℝ) + 1 ≤ 402000 * L ^ 5 + 1 by linarith)
      (by positivity) (by linarith)
    have hL5 : L ≤ L ^ 6 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 6 := pow_le_pow_right₀ hL (by norm_num)
    have e : 5 * L * (402000 * L ^ 5 + 1) = 2010000 * L ^ 6 + 5 * L := by ring
    linarith
  have hNs : (((Lp NE + 2) * Sp n NE (Bb ^ 2) : ℕ) : ℝ) ≤ 2010000 * L ^ 6 := by
    push_cast
    have h1 := mul_le_mul hLp hSp (Nat.cast_nonneg _) (by linarith)
    have e : 5 * L * (402000 * L ^ 5) = 2010000 * L ^ 6 := by ring
    linarith
  have key := arith_bound L Bb NE n T (Real.log (NE * n)) (((Lp NE + 2) * (Sp n NE (Bb ^ 2) + 1) : ℕ) : ℝ)
    (((Lp NE + 2) * Sp n NE (Bb ^ 2) : ℕ) : ℝ) (((Lp NE : ℝ) + 1) * Kp NE (Bb ^ 2))
    (3 * NE * ((Bb ^ 2 : ℕ) : ℝ) * (NE * Real.exp (Real.exp 1 - 2 - s0p NE) +
          NE * (Lp NE + 1) * Kp NE (Bb ^ 2) * (2 * Real.exp (-(3 * Real.log ((NE * n : ℕ) + 1))))))
    ((T - (NE * Bb ^ 2 + 1) * Bb : ℕ) : ℝ) ((n : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4))
    hL (by exact_mod_cast hBb2) (by exact_mod_cast hn) (by exact_mod_cast hNE1)
    (Real.log_nonneg (by
      have : (1 : ℝ) ≤ NE := by exact_mod_cast hNE1
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith)) hl1 (Nat.cast_nonneg _) hP (Nat.cast_nonneg _) hNs (by positivity) hLK
    (by push_cast at hbad ⊢; linarith) (by exact_mod_cast hslack)
    (by exact_mod_cast hNEB) (by exact_mod_cast hT16) (by exact_mod_cast hnBb) (by positivity) hQ
  push_cast at h1 h2 key ⊢
  linarith


set_option maxHeartbeats 1000000 in
/-- **Memory of the single-query machine** (clock included). -/
theorem smach_memBits (n T : ℕ) [NeZero n] (hn : 2 ≤ n) (h5 : n ^ 5 ≤ T) :
    (smach n T hn h5).memBits ≤ 20000000000000 * Real.log (n * T) ^ 13 := by
  have hnT : n ≤ T := le_trans (by nlinarith [Nat.pow_le_pow_left (show 1 ≤ n by omega) 4]) h5
  obtain ⟨hnB, hB4, -⟩ := Bbf_facts hn h5
  obtain ⟨hNE1, -, -, hNEB⟩ := NEf_facts hn h5
  set Bb := Bbf n T with hBbdef
  set NE := NEf n T with hNEdef
  have hBb2 : 2 ≤ Bb := le_trans hn hnB
  have hBbpos : 0 < Bb := by omega
  have hBNE : Bb ^ 2 * NE ≤ T := by
    have : Bb ^ 2 * NE ≤ NE * Bb ^ 2 * Bb := by
      calc Bb ^ 2 * NE = NE * Bb ^ 2 * 1 := by ring
        _ ≤ NE * Bb ^ 2 * Bb := Nat.mul_le_mul_left _ (by omega)
    omega
  have hNET : NE ≤ T := by
    have : NE ≤ Bb ^ 2 * NE := Nat.le_mul_of_pos_left NE (by positivity)
    omega
  have hBbT : Bb ^ 2 ≤ T := by
    have : Bb ^ 2 ≤ Bb ^ 2 * NE := Nat.le_mul_of_pos_right _ (by omega)
    omega
  set L := Real.log (n * T) with hLdef
  have hL : 1 ≤ L := Pool.P0021.one_le_log_nT hn hnT
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
  have hNE1' : (1 : ℝ) ≤ NE := by exact_mod_cast hNE1
  have hNET' : (NE : ℝ) ≤ T := by exact_mod_cast hNET
  have hBbT' : ((Bb : ℝ)) ^ 2 ≤ T := by exact_mod_cast hBbT
  have hBNE' : ((Bb : ℝ)) ^ 2 * NE ≤ T := by exact_mod_cast hBNE
  obtain ⟨hl1, hl2, hl3⟩ := logs_le hn hnT hNE1 hNET
  have hTnT : (T : ℝ) ≤ n * T := by nlinarith
  have hp1 : 2 * (T : ℝ) ≤ n * T := by nlinarith
  have hp2 : (n : ℝ) * T ≤ ((n : ℝ) * T) ^ 2 := by nlinarith
  have hT1sq : (T : ℝ) + 1 ≤ ((n : ℝ) * T) ^ 2 := by linarith
  have hBbleT : (Bb : ℝ) ≤ T := by
    have : (Bb : ℝ) ≤ (Bb : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ Bb := by exact_mod_cast (show 1 ≤ Bb by omega)
      nlinarith
    linarith
  have hnatlog1 : (Nat.log 2 NE : ℝ) ≤ 2 * L := by
    have := natLog_le NE
    have h' : Real.log NE ≤ L := Real.log_le_log (by linarith) (by linarith)
    linarith
  have hnatlog2 : (Nat.log 2 (Bb ^ 2 * NE) : ℝ) ≤ 2 * L := by
    have := natLog_le (Bb ^ 2 * NE)
    have h' : Real.log ((Bb ^ 2 * NE : ℕ) : ℝ) ≤ L := Real.log_le_log (by
      exact_mod_cast (show 0 < Bb ^ 2 * NE by positivity)) (by push_cast; nlinarith)
    linarith
  obtain ⟨hLp, hKp, hSp⟩ := params_le n NE (Bb ^ 2) L hL hnatlog1 hnatlog2 hl2 hl3
  have hNs : (((Lp NE + 2) * Sp n NE (Bb ^ 2) : ℕ) : ℝ) ≤ 2010000 * L ^ 6 := by
    push_cast
    have h1 := mul_le_mul hLp hSp (Nat.cast_nonneg _) (by linarith)
    have e : 5 * L * (402000 * L ^ 5) = 2010000 * L ^ 6 := by ring
    linarith
  set Ns := (Lp NE + 2) * Sp n NE (Bb ^ 2) with hNsdef
  -- the memory decomposition
  unfold smach
  rw [Machine.memBits_withClock, memBits_blockMachine _ _ _ (by omega)]
  have hm := Pool.P0084.memBits_mach_le (n := n) (NE := NE) (B := Bb ^ 2) (Lt := Lp NE + 1) (K := Kp NE (Bb ^ 2))
    (R := Rp NE (Bb ^ 2)) Ns 1 (1 / (Bb : ℝ)) (Pool.P0062.levPR (Lp NE)) (ps_mem n)
    ⟨(pp_pos NE (Bb ^ 2)).le, pp_le_one NE (Bb ^ 2)⟩
  have hk : (kmach n T).memBits ≤ Ns * Real.logb 2 (NE * n * 2 ^ (Lp NE + 1 + 1) * ((Bb ^ 2 : ℕ) + 1) + 1) +
      (Ns * Ns) * Real.logb 2 (NE * (Bb ^ 2 : ℕ) + 1) := hm
  -- logarithms
  have hlb : ∀ y : ℝ, 1 ≤ y → Real.logb 2 y ≤ 2 * Real.log y := fun y hy => Pool.P0021.logb_two_le hy
  have hL2 : Real.log ((n : ℝ) * T) * 2 = Real.log (((n : ℝ) * T) ^ 2) := by rw [Real.log_pow]; ring
  have hL3 : Real.log ((n : ℝ) * T) * 3 = Real.log (((n : ℝ) * T) ^ 3) := by rw [Real.log_pow]; ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hA : Real.logb 2 (NE * n * 2 ^ (Lp NE + 1 + 1) * ((Bb ^ 2 : ℕ) + 1) + 1) ≤ 16 * L := by
    have hy1 : (1 : ℝ) ≤ NE * n * 2 ^ (Lp NE + 1 + 1) * ((Bb ^ 2 : ℕ) + 1) + 1 := by
      have : (0 : ℝ) ≤ NE * n * 2 ^ (Lp NE + 1 + 1) * ((Bb ^ 2 : ℕ) + 1) := by positivity
      linarith
    refine (hlb _ hy1).trans ?_
    set k2 := Lp NE + 1 + 1 with hk2
    have h2p : (1 : ℝ) ≤ 2 ^ k2 := one_le_pow₀ (by norm_num)
    have hB1 : (((Bb ^ 2 : ℕ) : ℝ) + 1) ≤ 2 * T := by
      have : ((Bb ^ 2 : ℕ) : ℝ) = (Bb : ℝ) ^ 2 := by push_cast; ring
      rw [this]; linarith
    have hin : (NE : ℝ) * n * ((Bb ^ 2 : ℕ) + 1) + 1 ≤ ((n : ℝ) * T) ^ 3 := by
      have h1 : (NE : ℝ) * n * ((Bb ^ 2 : ℕ) + 1) ≤ T * n * (2 * T) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hNET' (by linarith)) hB1 (by positivity) (by positivity)
      have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h8 : (8 : ℝ) ≤ (n : ℝ) ^ 2 * T := by nlinarith
      have hnT2 : (1 : ℝ) ≤ n * T ^ 2 := by nlinarith
      have e : ((n : ℝ) * T) ^ 3 = (n * T ^ 2) * ((n : ℝ) ^ 2 * T) := by ring
      have h9 : (n * T ^ 2) * 8 ≤ (n * T ^ 2) * ((n : ℝ) ^ 2 * T) :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
      have e2 : T * n * (2 * T) = 2 * (n * T ^ 2) := by ring
      linarith
    have hsplit : (NE : ℝ) * n * 2 ^ k2 * ((Bb ^ 2 : ℕ) + 1) + 1 ≤ 2 ^ k2 * ((n : ℝ) * T) ^ 3 := by
      have e : (NE : ℝ) * n * 2 ^ k2 * ((Bb ^ 2 : ℕ) + 1) + 1 ≤ 2 ^ k2 * ((NE : ℝ) * n * ((Bb ^ 2 : ℕ) + 1) + 1) := by
        have : (NE : ℝ) * n * 2 ^ k2 * ((Bb ^ 2 : ℕ) + 1) = 2 ^ k2 * ((NE : ℝ) * n * ((Bb ^ 2 : ℕ) + 1)) := by ring
        rw [this, mul_add, mul_one]; linarith
      exact e.trans (mul_le_mul_of_nonneg_left hin (by positivity))
    have hlog : Real.log ((NE : ℝ) * n * 2 ^ k2 * ((Bb ^ 2 : ℕ) + 1) + 1) ≤ (k2 : ℝ) * Real.log 2 + 3 * L := by
      have h := Real.log_le_log (by positivity) hsplit
      have e1 : Real.log (2 ^ k2 * ((n : ℝ) * T) ^ 3) = (k2 : ℝ) * Real.log 2 + 3 * L := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
      linarith
    have hk2' : (k2 : ℝ) = (Lp NE : ℝ) + 2 := by rw [hk2]; push_cast; ring
    have : (k2 : ℝ) * Real.log 2 ≤ 5 * L := by
      have h0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      rw [hk2']
      have := mul_le_mul hLp hlog2 h0 (by linarith)
      linarith
    linarith
  have hB : Real.logb 2 ((NE : ℝ) * ((Bb ^ 2 : ℕ) : ℝ) + 1) ≤ 4 * L := by
    have hc : ((Bb ^ 2 : ℕ) : ℝ) = (Bb : ℝ) ^ 2 := by push_cast; ring
    have hy1 : (1 : ℝ) ≤ (NE : ℝ) * ((Bb ^ 2 : ℕ) : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (NE : ℝ) * ((Bb ^ 2 : ℕ) : ℝ) := by positivity
      linarith
    have h1 := hlb _ hy1
    have h2 : (NE : ℝ) * ((Bb ^ 2 : ℕ) : ℝ) + 1 ≤ ((n : ℝ) * T) ^ 2 := by
      rw [hc]
      have : (NE : ℝ) * (Bb : ℝ) ^ 2 ≤ T := by linarith
      linarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [← hL2] at h3
    linarith
  have hlogn : Real.logb 2 n ≤ 2 * L :=
    (hlb _ (by linarith)).trans (by
      have := Real.log_le_log (by linarith) (show (n : ℝ) ≤ n * T by nlinarith)
      linarith)
  have hlogBb : Real.logb 2 Bb ≤ 2 * L :=
    (hlb _ (by exact_mod_cast (show 1 ≤ Bb by omega))).trans (by
      have hBb1 : (1 : ℝ) ≤ Bb := by exact_mod_cast (show 1 ≤ Bb by omega)
      have := Real.log_le_log (by linarith) (show (Bb : ℝ) ≤ n * T by linarith)
      linarith)
  have hlogT : Real.logb 2 ((T : ℝ) + 1) ≤ 4 * L :=
    (hlb _ (by linarith)).trans (by
      have := Real.log_le_log (by positivity) hT1sq
      rw [← hL2] at this
      linarith)
  -- assemble
  have hNs0 : (0 : ℝ) ≤ Ns := Nat.cast_nonneg _
  have hNsR : (Ns : ℝ) ≤ 2010000 * L ^ 6 := hNs
  have hL13 : ∀ j ≤ 13, L ^ j ≤ L ^ 13 := fun j hj => pow_le_pow_right₀ hL hj
  have h7 : L ^ 6 * L ≤ L ^ 13 := by rw [← pow_succ]; exact hL13 7 (by norm_num)
  have h13 : L ^ 6 * L ^ 6 * L ≤ L ^ 13 := by rw [← pow_add, ← pow_succ]
  have t1 : (Ns : ℝ) * Real.logb 2 (NE * n * 2 ^ (Lp NE + 1 + 1) * ((Bb ^ 2 : ℕ) + 1) + 1) ≤
      2010000 * 16 * L ^ 13 := by
    have hA0 : 0 ≤ Real.logb 2 (NE * n * 2 ^ (Lp NE + 1 + 1) * ((Bb ^ 2 : ℕ) + 1) + 1) :=
      Real.logb_nonneg (by norm_num) (by
        have : (0 : ℝ) ≤ NE * n * 2 ^ (Lp NE + 1 + 1) * ((Bb ^ 2 : ℕ) + 1) := by positivity
        linarith)
    have := mul_le_mul hNsR hA hA0 (by positivity)
    nlinarith
  have t2 : ((Ns : ℝ) * Ns) * Real.logb 2 (NE * (Bb ^ 2 : ℕ) + 1) ≤ 2010000 ^ 2 * 4 * L ^ 13 := by
    have hB0 : 0 ≤ Real.logb 2 (NE * (Bb ^ 2 : ℕ) + 1) := Real.logb_nonneg (by norm_num) (by
      have : (0 : ℝ) ≤ NE * (Bb ^ 2 : ℕ) := by positivity
      linarith)
    have hsq : (Ns : ℝ) * Ns ≤ (2010000 * L ^ 6) * (2010000 * L ^ 6) := mul_le_mul hNsR hNsR hNs0 (by positivity)
    have := mul_le_mul hsq hB hB0 (by positivity)
    nlinarith
  have t3 : ((Ns : ℝ) + 1) * Real.logb 2 n ≤ (2010000 * L ^ 6 + 1) * (2 * L) := by
    have h0 : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
    exact mul_le_mul (by linarith) hlogn h0 (by positivity)
  have hL1 : L ≤ L ^ 13 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 13 := hL13 1 (by norm_num)
  have hL6 : L ^ 6 ≤ L ^ 13 := hL13 6 (by norm_num)
  have h1' : (1 : ℝ) ≤ L ^ 13 := one_le_pow₀ hL
  have hL7 : L ^ 7 ≤ L ^ 13 := hL13 7 (by norm_num)
  have e3 : (2010000 * L ^ 6 + 1) * (2 * L) = 4020000 * L ^ 7 + 2 * L := by ring
  linarith [hk, t1, t2, t3, hlogBb, hlogT, hNsR, hL1, hL6, h1', hL7]

end Instance


section Family

open Pool.P0015

/-- The family: the clocked block machine on the K-query pool learner when `2 ≤ n` and `n⁵ ≤ T`, the trivial
machine otherwise. -/
noncomputable def fam : Family := fun n T hn =>
  if h : 2 ≤ n ∧ n ^ 5 ≤ T then @smach n T ⟨by omega⟩ h.1 h.2 else @Pool.P0021.trivialMachine n ⟨by omega⟩

theorem quarterRate : QuarterRate := by
  refine ⟨fam, ?_, ⟨20000000000000, 13, ?_⟩, ⟨20000000, 6, ?_⟩⟩
  · intro n T hn
    simp only [fam]
    split_ifs with h
    · exact Machine.withClock_isHomogeneous _ _
    · exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  · intro n T hn hnT
    have hL0 : 0 ≤ Real.log (n * T) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
      nlinarith)
    simp only [fam]
    split_ifs with h
    · exact @smach_memBits n T ⟨by omega⟩ h.1 h.2
    · have : (@Pool.P0021.trivialMachine n ⟨by omega⟩).memBits = 0 := by simp [Machine.memBits]
      rw [this]
      positivity
  · intro n T hn hnT ℓ
    simp only [fam]
    split_ifs with h h' h'
    · haveI : NeZero n := ⟨by omega⟩
      have := smach_regret n T h.1 h.2 ℓ
      have e : (20000000 : ℝ) * Real.log (n * T) ^ 6 * ((n : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4)) =
          20000000 * ((n : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4)) * Real.log (n * T) ^ 6 := by ring
      linarith
    · exact absurd h.2 h'
    · have hn1 : n = 1 := by
        by_contra hne
        exact h ⟨by omega, h'⟩
      subst hn1
      rw [Pool.P0021.regret_one]
      have hL0 : 0 ≤ Real.log ((1 : ℕ) * T) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ T := by exact_mod_cast hnT
        push_cast; linarith)
      positivity
    · exact @regret_le n _ ℓ T

end Family

end Pool.P0093
