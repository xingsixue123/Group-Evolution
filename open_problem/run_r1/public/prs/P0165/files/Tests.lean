import Pool.P0165.Recursion

/-!
# Tests for P0165

* The exponents: `ε₁ = 1/6` (T-exponent 2/3, i.e. n^{1/3}T^{2/3}) and `ε₂ = 1/14` (T-exponent 4/7).
* **Informative instance** `Rrec`: the recursion itself, `R 0 m = m` (the trivial base, exactly) and, for `m ≥ n`,
  `R (k+1) m = min(m, C√(nm/u*) + K·R k (u* m))` at the explicit rate `u* = ustar C K ε_k (m/n)` (C = K = 1). It
  satisfies the hypotheses of `rate_rec_at` with (★) only at `u*`, and `rate_rec_at` bounds it. At depth 1 it is NOT
  `≤ √(nm)` (`Rrec_one_not_sqrt`: `R 1 64 > 8 = √(1·64)` at `n = 1`), so the factor `(m/n)^{ε_k}` in the conclusion is
  needed and the bound is not trivially true for this instance; the conclusion `4·√64·64^{1/6} = 64` holds
  (`rate_rec_at_instance`).
* `Rmin n k m := min m √(n m)` (n ≥ 1) satisfies the hypotheses of the infimum form `rate_rec` with `C = K = u₀ = 1`.
  This only checks that those hypotheses are satisfiable (Rmin already satisfies the conclusion trivially).
* Negative control: the trivial bound `m` is not `≤ √(n m)·(m/n)^{1/6}` (`n = 1, m = 64`): the recursion must start at
  `ε₀ = 1/2`.
-/

open Real

namespace Pool.P0165.Tests

example : eps 1 = 1 / 6 := by norm_num [eps]
example : eps 2 = 1 / 14 := by norm_num [eps]

/-- The recursion at the explicit rates, from the trivial base, with `C = K = 1`. -/
noncomputable def Rrec (n : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun m => m
  | k + 1 => fun m => if n ≤ m then
      min m (1 * sqrt (n * m / ustar 1 1 (eps k) (m / n)) + 1 * Rrec n k (ustar 1 1 (eps k) (m / n) * m))
    else m

lemma Rrec_triv (n : ℝ) : ∀ k m, 0 < m → Rrec n k m ≤ m
  | 0, m, _ => le_rfl
  | k + 1, m, _ => by
    simp only [Rrec]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl

lemma Rrec_step (n : ℝ) (k : ℕ) (m : ℝ) (hnm : n ≤ m) :
    Rrec n (k + 1) m ≤ 1 * sqrt (n * m / ustar 1 1 (eps k) (m / n)) +
      1 * Rrec n k (ustar 1 1 (eps k) (m / n) * m) := by
  simp only [Rrec, if_pos hnm]
  exact min_le_right _ _

theorem rate_rec_at_instance {n : ℝ} (hn : 0 < n) (k : ℕ) (m : ℝ) (hm : 0 < m) :
    Rrec n k m ≤ 4 * 1 ^ 2 * 1 * sqrt (n * m) * (m / n) ^ eps k :=
  rate_rec_at (Rrec n) hn le_rfl le_rfl (Rrec_triv n) (fun k m hnm => Rrec_step n k m hnm) k m hm

/-- For every `u > 0`, `√(64/u) + 64u > 8`. -/
lemma key_gt (u : ℝ) (hu : 0 < u) : 8 < sqrt (64 / u) + 64 * u := by
  rcases le_or_gt u (1 / 8) with h | h
  · have h1 : (8 : ℝ) * 8 < 64 / u := by
      rw [lt_div_iff₀ hu]; nlinarith
    have h2 : (8 : ℝ) < sqrt (64 / u) := by
      rw [show (8 : ℝ) = sqrt (8 * 8) by rw [Real.sqrt_mul_self (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) h1
    nlinarith
  · have : 0 ≤ sqrt (64 / u) := Real.sqrt_nonneg _
    nlinarith

/-- **The instance is informative**: at depth 1 it exceeds `√(n m)` (`n = 1`, `m = 64`). -/
theorem Rrec_one_not_sqrt : sqrt (1 * 64) < Rrec 1 1 64 := by
  have hu : 0 < ustar 1 1 (eps 0) (64 / 1) := by
    unfold ustar; apply Real.rpow_pos_of_pos; norm_num [eps]
  have h8 : sqrt (1 * 64 : ℝ) = 8 := by
    rw [one_mul, show (64 : ℝ) = 8 * 8 by norm_num, Real.sqrt_mul_self (by norm_num)]
  rw [h8]
  simp only [Rrec, show (1 : ℝ) ≤ 64 by norm_num, ite_true, one_mul]
  refine lt_min (by norm_num) ?_
  have := key_gt _ hu
  linarith [mul_comm (ustar 1 1 (eps 0) (64 / 1)) 64]

/-- A satisfiability instance for the infimum form. -/
noncomputable def Rmin (n : ℝ) : ℕ → ℝ → ℝ := fun _ m => min m (sqrt (n * m))

lemma Rmin_triv (n : ℝ) (k : ℕ) (m : ℝ) (_ : 0 < m) : Rmin n k m ≤ m := min_le_left _ _

lemma Rmin_step {n : ℝ} (_hn : 1 ≤ n) (k : ℕ) (m : ℝ) (_hm : 0 < m) (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) :
    Rmin n (k + 1) m ≤ 1 * sqrt (n * m / u) + 1 * Rmin n k (u * m) := by
  have h1 : Rmin n (k + 1) m ≤ sqrt (n * m) := min_le_right _ _
  have h2 : sqrt (n * m) ≤ sqrt (n * m / u) :=
    Real.sqrt_le_sqrt (le_div_self (by positivity) hu hu1)
  have h3 : 0 ≤ Rmin n k (u * m) := le_min (by positivity) (Real.sqrt_nonneg _)
  linarith

theorem rate_rec_instance {n : ℝ} (hn : 1 ≤ n) (k : ℕ) (m : ℝ) (hm : 0 < m) :
    Rmin n k m ≤ 4 * 1 ^ 2 * 1 * sqrt (n * m) * (m / n) ^ eps k :=
  rate_rec (Rmin n) (by linarith) le_rfl le_rfl one_pos le_rfl (by norm_num)
    (fun k m hm => Rmin_triv n k m hm) (fun k m hm u hu hu' => Rmin_step hn k m hm u hu hu') k m hm

theorem rate_rec_sqrt_instance {n : ℝ} (hn : 1 ≤ n) (k : ℕ) {m : ℝ} (hnm : n ≤ m)
    (hmk : m ≤ n * 2 ^ (2 ^ (k + 1) : ℕ)) : Rmin n k m ≤ 8 * 1 ^ 2 * 1 * sqrt (n * m) :=
  rate_rec_sqrt (Rmin n) (by linarith) le_rfl le_rfl one_pos le_rfl (by norm_num)
    (fun k m hm => Rmin_triv n k m hm) (fun k m hm u hu hu' => Rmin_step hn k m hm u hu hu') k hnm hmk

/-- Negative control: the trivial bound `m` exceeds `√(n m)·(m/n)^{1/6}` at `n = 1`, `m = 64`
(`√64·64^{1/6} = 8·2 = 16 < 64`). -/
theorem trivial_not_eps1 : sqrt (1 * 64) * ((64 : ℝ) / 1) ^ ((1 : ℝ) / 6) < 64 := by
  have h1 : sqrt (1 * 64 : ℝ) = 8 := by
    rw [one_mul, show (64 : ℝ) = 8 * 8 by norm_num, Real.sqrt_mul_self (by norm_num)]
  have h2 : ((64 : ℝ) / 1) ^ ((1 : ℝ) / 6) = 2 := by
    rw [div_one, show (64 : ℝ) = 2 ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h1, h2]; norm_num

end Pool.P0165.Tests
