import Pool.P0169.Recur

namespace Pool.P0169.Tests
open Real Pool.P0169

/-- The exponents: `ε 1 = 1/6` (n^{1/3}T^{2/3}), `ε 2 = 1/14` (n^{3/7}T^{4/7}). -/
example : eps 1 = 1 / 6 := by unfold eps; norm_num
example : eps 2 = 1 / 14 := by unfold eps; norm_num

/-- Depth 1 is exactly the `n^{1/3} m^{2/3}` rate. -/
lemma rate_one (n m : ℝ) (hn : 0 < n) (hm : 0 < m) :
    sqrt (n * m) * (m / n) ^ (eps 1) = n ^ ((1/3:ℝ)) * m ^ ((2/3:ℝ)) := by
  have h1 : eps 1 = 1 / 6 := by unfold eps; norm_num
  rw [h1, sqrt_eq_rpow, mul_rpow hn.le hm.le, div_rpow hm.le hn.le]
  have hn' : n ^ ((1/6:ℝ)) ≠ 0 := (rpow_pos_of_pos hn _).ne'
  field_simp
  rw [mul_assoc, ← rpow_add hm, ← rpow_add hn]
  norm_num

/-- Positive control: the hypotheses are satisfiable (the zero family). -/
example (n C K q0 : ℝ) (hn : 0 < n) (hC : 0 < C) (hK : 0 < K) (hq0 : 0 < q0) (hq01 : q0 ≤ 1) :
    ∀ k m, n ≤ m → (fun (_ : ℕ) (_ : ℝ) => (0:ℝ)) k m ≤
      Aconst C K q0 * sqrt (n * m) * (m / n) ^ (eps k) :=
  recursion_bound_forall n C K q0 hn hC hK hq0 hq01 _ (fun _ m hm => hm)
    (fun _ _ _ _ _ _ => by positivity)

/-- The base case is the trivial rate: at depth `0` the normalised bound `√(n m)·(m/n)^(ε 0)` equals `m`,
so the trivial family `R k m = m` meets it exactly (up to the factor `A ≥ 1`). -/
example (n m : ℝ) (hn : 0 < n) (hm : n ≤ m) :
    sqrt (n * m) * (m / n) ^ (eps 0) = m := by
  have hm0 : 0 < m := lt_of_lt_of_le hn hm
  rw [eps_zero, ← sqrt_eq_rpow, ← sqrt_mul (by positivity),
    show n * m * (m / n) = m * m by field_simp]
  exact sqrt_mul_self hm0.le

/-- Negative control: the trivial bound `R k m ≤ m` cannot be dropped. With `R k m = 2·A·m`
(which satisfies no `htriv`), the conclusion fails at depth 0 and `m = n = 1`. -/
example (C K q0 : ℝ) (hC : 0 < C) (hK : 0 < K) (hq0 : 0 < q0) :
    ¬ ((2 * Aconst C K q0 * 1 : ℝ) ≤ Aconst C K q0 * sqrt (1 * 1) * (1 / 1) ^ (eps 0)) := by
  obtain ⟨hA1, -, -, -⟩ := Aconst_props (q0 := q0) hC hK hq0
  simp only [mul_one, one_mul, sqrt_one, div_one, one_rpow]
  linarith

end Pool.P0169.Tests
