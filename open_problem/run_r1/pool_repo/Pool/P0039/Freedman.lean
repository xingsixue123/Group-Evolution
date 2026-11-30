import Pool.P0023.Concentration

/-!
# A Freedman-type (variance-adaptive) bound on the state law of P0001 machines

Let `Z t s` be a real function of round and state (for instance a ghost-carried running sum, P0023's `augment`), and
`V t s` an accumulated variance budget. Fix `κ > 0`. Suppose that at every round `t < T` and every reachable state `s`,
along every transition of positive probability:
* the increment `D = Z (t+1) s' - Z t s` satisfies `κ D ≤ 1` (an upper bound only: increments may be very negative);
* `V` grows by at least `v t s`, a quantity fixed by the current state (predictable);
and that from `s` the increment has conditional mean `≤ 0` and conditional second moment `≤ v t s`. If moreover
`Z 0 - κ V 0 ≤ c` on the support of the initial law, then for every `x`

  `P(Z_T - κ V_T ≥ c + x/κ) ≤ exp(-x)`   (`freedman`).

So with probability at least `1 - δ`, `Z_T ≤ c + κ V_T + log(1/δ)/κ`. This is the bound needed for importance-weighted
estimates with predictable (adaptive) sampling rates. The increment of `Z = Σ(ℓ - ℓ̂)` (the underestimation of an
estimate `ℓ̂ = ℓ·1[probed]/r`) is at most `1`, while its conditional variance is `ℓ²(1/r - 1)`, which is large when the
rate `r` is small.
-/

open Real Finset Pool.P0001 Pool.P0012 Pool.P0023
open scoped ENNReal

namespace Pool.P0039

variable {n : ℕ}

/-- **Freedman-type bound on the state law.** -/
theorem freedman (M : Machine n) (ℓ : LossSeq n) (Z V v : ℕ → M.State → ℝ) (c κ x : ℝ) {T : ℕ}
    (hκ : 0 < κ)
    (h0 : ∀ s, M.init s ≠ 0 → Z 0 s - κ * V 0 s ≤ c)
    (hbd : ∀ t, t < T → ∀ s, M.stateDist ℓ t s ≠ 0 → ∀ a s', M.act t s a ≠ 0 →
      M.next t s a (ℓ t a) s' ≠ 0 → κ * (Z (t + 1) s' - Z t s) ≤ 1)
    (hV : ∀ t, t < T → ∀ s, M.stateDist ℓ t s ≠ 0 → ∀ a s', M.act t s a ≠ 0 →
      M.next t s a (ℓ t a) s' ≠ 0 → v t s ≤ V (t + 1) s' - V t s)
    (hmean : ∀ t, t < T → ∀ s, M.stateDist ℓ t s ≠ 0 →
      stepExp M ℓ t s (fun s' => Z (t + 1) s' - Z t s) ≤ 0)
    (hvar : ∀ t, t < T → ∀ s, M.stateDist ℓ t s ≠ 0 →
      stepExp M ℓ t s (fun s' => (Z (t + 1) s' - Z t s) ^ 2) ≤ v t s) :
    probGe M ℓ T (fun s => Z T s - κ * V T s) (c + x / κ) ≤ exp (-x) := by
  set W : ℕ → M.State → ℝ := fun t s => κ * (Z t s - κ * V t s) with hW
  have hsup : ∀ t, t < T → ∀ s, M.stateDist ℓ t s ≠ 0 →
      stepExp M ℓ t s (fun s' => exp (1 * W (t + 1) s')) ≤ exp (1 * W t s) := by
    intro t ht s hs
    set p : Fin n × M.State → ℝ :=
      fun q => (M.act t s q.1).toReal * (M.next t s q.1 (ℓ t q.1) q.2).toReal
    set D : Fin n × M.State → ℝ := fun q => Z (t + 1) q.2 - Z t s
    have hp : ∀ q, 0 ≤ p q := fun q => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hp1 : ∑ q, p q = 1 := sum_pair_prob M ℓ t s
    have hsupp : ∀ q, p q ≠ 0 → M.act t s q.1 ≠ 0 ∧ M.next t s q.1 (ℓ t q.1) q.2 ≠ 0 := by
      intro q hq
      refine ⟨fun h => hq (by simp [p, h]), fun h => hq (by simp [p, h])⟩
    have hm : ∑ q, p q * D q ≤ 0 := by
      have := hmean t ht s hs; rw [stepExp_eq_sum_pair] at this; simpa [p, D] using this
    have hv : ∑ q, p q * D q ^ 2 ≤ v t s := by
      have := hvar t ht s hs; rw [stepExp_eq_sum_pair] at this; simpa [p, D] using this
    have hstep := sum_exp_le p hp hp1 D (κ := κ) (fun q hq => by
      obtain ⟨ha, hb⟩ := hsupp q hq
      exact hbd t ht s hs q.1 q.2 ha hb)
    have hterm : ∀ q, p q * exp (1 * W (t + 1) q.2) ≤
        exp (W t s - κ ^ 2 * v t s) * (p q * exp (κ * D q)) := by
      intro q
      by_cases hq : p q = 0
      · simp [hq]
      obtain ⟨ha, hb⟩ := hsupp q hq
      have hVq := hV t ht s hs q.1 q.2 ha hb
      rw [show exp (W t s - κ ^ 2 * v t s) * (p q * exp (κ * D q)) =
          p q * exp (W t s - κ ^ 2 * v t s + κ * D q) by rw [exp_add]; ring]
      apply mul_le_mul_of_nonneg_left _ (hp q)
      apply exp_le_exp.mpr
      simp only [W, D, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left hVq (sq_nonneg κ)]
    calc stepExp M ℓ t s (fun s' => exp (1 * W (t + 1) s'))
        = ∑ q, p q * exp (1 * W (t + 1) q.2) := by rw [stepExp_eq_sum_pair]
      _ ≤ ∑ q, exp (W t s - κ ^ 2 * v t s) * (p q * exp (κ * D q)) :=
          Finset.sum_le_sum fun q _ => hterm q
      _ = exp (W t s - κ ^ 2 * v t s) * ∑ q, p q * exp (κ * D q) := by rw [Finset.mul_sum]
      _ ≤ exp (W t s - κ ^ 2 * v t s) *
            exp (κ * ∑ q, p q * D q + κ ^ 2 * ∑ q, p q * D q ^ 2) :=
          mul_le_mul_of_nonneg_left hstep (exp_pos _).le
      _ = exp (W t s - κ ^ 2 * v t s + (κ * ∑ q, p q * D q + κ ^ 2 * ∑ q, p q * D q ^ 2)) := by
          rw [← exp_add]
      _ ≤ exp (1 * W t s) := by
          apply exp_le_exp.mpr
          have h1 : κ * ∑ q, p q * D q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le hm
          have h2 : κ ^ 2 * ∑ q, p q * D q ^ 2 ≤ κ ^ 2 * v t s :=
            mul_le_mul_of_nonneg_left hv (sq_nonneg κ)
          linarith
  have hE := expect_exp_le M ℓ W 1 T hsup
  have hE0 : expect M ℓ 0 (fun s => exp (1 * W 0 s)) ≤ exp (κ * c) := by
    unfold Pool.P0012.expect
    calc ∑ s, (M.stateDist ℓ 0 s).toReal * exp (1 * W 0 s)
        ≤ ∑ s, (M.stateDist ℓ 0 s).toReal * exp (κ * c) := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hs : M.init s = 0
          · have : M.stateDist ℓ 0 s = 0 := hs
            simp [this]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          apply exp_le_exp.mpr
          simp only [W, one_mul]
          exact mul_le_mul_of_nonneg_left (h0 s hs) hκ.le
      _ = exp (κ * c) := by
          rw [← Finset.sum_mul]
          rw [← ENNReal.toReal_sum (fun s _ => PMF.apply_ne_top _ s),
            ← tsum_fintype (L := .unconditional _) (fun s => M.stateDist ℓ 0 s), PMF.tsum_coe,
            ENNReal.toReal_one, one_mul]
  have hM := probGe_le_expect_exp M ℓ T (fun s => Z T s - κ * V T s) (c + x / κ) hκ.le
  have hrel : expect M ℓ T (fun s => exp (κ * ((Z T s - κ * V T s) - (c + x / κ)))) =
      exp (-(κ * c) - x) * expect M ℓ T (fun s => exp (1 * W T s)) := by
    unfold Pool.P0012.expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_left_comm, ← exp_add]
    congr 2
    simp only [W]
    field_simp
    ring
  rw [hrel] at hM
  calc probGe M ℓ T (fun s => Z T s - κ * V T s) (c + x / κ)
      ≤ exp (-(κ * c) - x) * expect M ℓ T (fun s => exp (1 * W T s)) := hM
    _ ≤ exp (-(κ * c) - x) * exp (κ * c) :=
        mul_le_mul_of_nonneg_left (hE.trans hE0) (exp_pos _).le
    _ = exp (-x) := by rw [← exp_add]; ring_nf

/-- **High-probability form.** For `0 < δ ≤ 1`: `P(Z_T - κ V_T ≥ c + log(1/δ)/κ) ≤ δ`. -/
theorem freedman_delta (M : Machine n) (ℓ : LossSeq n) (Z V v : ℕ → M.State → ℝ) (c κ δ : ℝ) {T : ℕ}
    (hκ : 0 < κ) (hδ : 0 < δ)
    (h0 : ∀ s, M.init s ≠ 0 → Z 0 s - κ * V 0 s ≤ c)
    (hbd : ∀ t, t < T → ∀ s, M.stateDist ℓ t s ≠ 0 → ∀ a s', M.act t s a ≠ 0 →
      M.next t s a (ℓ t a) s' ≠ 0 → κ * (Z (t + 1) s' - Z t s) ≤ 1)
    (hV : ∀ t, t < T → ∀ s, M.stateDist ℓ t s ≠ 0 → ∀ a s', M.act t s a ≠ 0 →
      M.next t s a (ℓ t a) s' ≠ 0 → v t s ≤ V (t + 1) s' - V t s)
    (hmean : ∀ t, t < T → ∀ s, M.stateDist ℓ t s ≠ 0 →
      stepExp M ℓ t s (fun s' => Z (t + 1) s' - Z t s) ≤ 0)
    (hvar : ∀ t, t < T → ∀ s, M.stateDist ℓ t s ≠ 0 →
      stepExp M ℓ t s (fun s' => (Z (t + 1) s' - Z t s) ^ 2) ≤ v t s) :
    probGe M ℓ T (fun s => Z T s - κ * V T s) (c + log (1 / δ) / κ) ≤ δ := by
  have h := freedman M ℓ Z V v c κ (log (1 / δ)) hκ h0 hbd hV hmean hvar
  have he : exp (-log (1 / δ)) = δ := by
    rw [log_div one_ne_zero hδ.ne', log_one, zero_sub, neg_neg, exp_log hδ]
  rwa [he] at h

end Pool.P0039
