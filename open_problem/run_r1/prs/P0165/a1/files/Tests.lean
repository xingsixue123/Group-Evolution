import Pool.P0165.Recursion

/-!
# Tests for P0165

* The exponents: `ε₁ = 1/6` (T-exponent 2/3, i.e. n^{1/3}T^{2/3}) and `ε₂ = 1/14` (T-exponent 4/7).
* Non-vacuity: `R k m := min m √(n m)` with `n ≥ 1` satisfies every hypothesis of `rate_rec` with `C = K = u₀ = 1`
  (it is not the zero function), and `rate_rec_sqrt` applies to it.
* Negative control for `eps_le_half`'s role: at depth 0 the conclusion of `rate_rec` is `R ≤ 4C²K·m` (exponent 1/2),
  and the trivial bound `R ≤ m` is NOT of the form `√(n m)·(m/n)^ε` for a smaller `ε` (here `ε = 1/6` fails at
  `n = 1, m = 64`): the recursion must start at `ε₀ = 1/2`.
-/

open Real

namespace Pool.P0165.Tests

example : eps 1 = 1 / 6 := by norm_num [eps]
example : eps 2 = 1 / 14 := by norm_num [eps]

/-- A non-trivial instance of the hypotheses. -/
noncomputable def Rmin (n : ℝ) : ℕ → ℝ → ℝ := fun _ m => min m (sqrt (n * m))

lemma Rmin_triv (n : ℝ) (k : ℕ) (m : ℝ) (_ : 0 < m) : Rmin n k m ≤ m := min_le_left _ _

lemma Rmin_step {n : ℝ} (hn : 1 ≤ n) (k : ℕ) (m : ℝ) (hm : 0 < m) (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) :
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
