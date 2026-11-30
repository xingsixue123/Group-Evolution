import Pool.P0167.Recur

/-!
# Tests for `Pool.P0167.Recur`

* `eps 1 = 1/6`, `eps 2 = 1/14`: the T-exponents `1/2 + eps k` are P0150's `σ_k = 2/3, 4/7`.
* The hypotheses are satisfiable: a degenerate instance (every level ≥ 1 is `0`) and a non-degenerate one (`Rt`:
  level `k+1` is the balancing-rate bound itself, capped by `m`).
* Negative control: the trivial bound `R k m ≤ m` alone does NOT give the conclusion (at `k = 1`, `n = C = K = 1`,
  `m = 4096`: `4096 > 4·√4096·4096^{1/6} = 1024`), so the recursion hypothesis is used.
-/

namespace Pool.P0167

example : eps 1 = 1 / 6 := by norm_num [eps]
example : eps 2 = 1 / 14 := by norm_num [eps]

/-- A satisfiable instance of the hypotheses. -/
example : ∀ k m, 0 ≤ m →
    (fun k m => if k = 0 then m else 0 : ℕ → ℝ → ℝ) k m ≤
      4 * 1 ^ 2 * 1 * Real.sqrt (1 * m) * (m / 1) ^ eps k := by
  refine recursion_bound (n := 1) (C := 1) (K := 1) (q0 := 1) le_rfl le_rfl le_rfl ?_ _ ?_ ?_
  · have : (4 * 1 * (1 : ℝ) ^ 2)⁻¹ ≤ 1 := by norm_num
    exact Real.rpow_le_one (by norm_num) this (by norm_num)
  · intro k m hm; split_ifs <;> simp [hm]
  · intro k m q hm hq _
    simp only [Nat.add_one_ne_zero, if_false]
    have : 0 ≤ (if k = 0 then q * m else 0 : ℝ) := by split_ifs <;> positivity
    positivity

/-- A NON-degenerate instance: level `k+1` is the bound at the balancing rate itself, capped by `m`
(exercises `recursion_bound_at`'s hypothesis with equality on the second branch of the `min`). -/
noncomputable def Rt : ℕ → ℝ → ℝ
  | 0, m => m
  | k + 1, m => if 1 < m then min m (1 * Real.sqrt (1 * m / rate 1 1 1 k m) + 1 * Rt k (rate 1 1 1 k m * m))
      else m

example : ∀ k m, 0 ≤ m → Rt k m ≤ 4 * 1 ^ 2 * 1 * Real.sqrt (1 * m) * (m / 1) ^ eps k := by
  refine recursion_bound_at (n := 1) (C := 1) (K := 1) le_rfl le_rfl le_rfl Rt ?_ ?_
  · intro k m _
    cases k with
    | zero => simp [Rt]
    | succ k => simp only [Rt]; split_ifs
                · exact min_le_left _ _
                · exact le_rfl
  · intro k m hm
    simp only [Rt, if_pos hm]
    exact min_le_right _ _

/-- Negative control: without the recursion, the trivial machine (`R k m = m`) violates the bound. -/
example : ¬ (∀ k m, 0 ≤ m → (m : ℝ) ≤ 4 * 1 ^ 2 * 1 * Real.sqrt (1 * m) * (m / 1) ^ eps k) := by
  intro h
  have h1 := h 1 4096 (by norm_num)
  have e1 : eps 1 = 1 / 6 := by norm_num [eps]
  have hs : Real.sqrt (1 * 4096) = 64 := by
    rw [show (1 : ℝ) * 4096 = 64 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hr : ((4096 : ℝ) / 1) ^ ((1 : ℝ) / 6) = 4 := by
    rw [show (4096 : ℝ) / 1 = 4 ^ (6 : ℕ) by norm_num, show (1 : ℝ) / 6 = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  rw [e1, hs, hr] at h1
  norm_num at h1

end Pool.P0167
