import Pool.P0250.WalkParam
import Pool.P0207.Tests

/-!
# Tests for the walk-shape parameter family
-/

namespace Pool.P0250.Tests

open Pool.P0250 Real

/-- A two-thread schedule: `Bt 0 = 4`, `Bt 1 = 1` (P0065's `BtHyp` shape with `D = 2`). -/
def bt4 : ℕ → ℕ := fun j => if j = 0 then 4 else 1

theorem bt4_pos : ∀ j, 0 < bt4 j := fun j => by unfold bt4; split_ifs <;> norm_num

theorem sqrt4 : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem sqrt9 : √(9 : ℝ) = 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Positive control of `hbig_P`: `A = B = 1`, thread 0 (`Bt = 4`), record length `m = 9`:
`f(9) = 1 + 3 = 4 ≤ 9·(1/4 + 1/2) = 27/4`. -/
example : ffP 1 1 9 ≤ (9 : ℕ) * aaP 1 1 bt4 0 :=
  hbig_P zero_le_one zero_le_one bt4_pos 0 9 (by decide)

theorem ffP_9 : ffP 1 1 9 = 4 := by
  unfold ffP; push_cast; rw [sqrt9]; norm_num

theorem aaP_0 : aaP 1 1 bt4 0 = 3 / 4 := by
  unfold aaP bt4; simp only [if_pos rfl]; push_cast; rw [sqrt4]; norm_num

/-- **Negative control** (the hypothesis `Bt j ≤ m` of `hbig_P` is needed): for a record SHORTER than the thread's
epoch (`m = 1 < Bt 0 = 4`), `f(1) = 2 > 1·aa 0 = 3/4`. Short records are charged through `c` (`hsmall_P`) and the
finer threads instead. -/
theorem hbig_fails_short : ¬ (ffP 1 1 1 ≤ (1 : ℕ) * aaP 1 1 bt4 0) := by
  rw [aaP_0]; unfold ffP; push_cast; rw [Real.sqrt_one]; norm_num

/-- `hsmall_P` at the finest thread of `bt4` (`Bt 1 = 1`, so only `m = 0`): `f(0) = A ≤ c = A + B`. -/
example : ffP 1 1 0 ≤ ccP 1 1 bt4 2 := hsmall_P zero_le_one 0 (by decide)

/-- `hfB_P` on `bt4` (`Bt (D−1) = 1`, `A + B = 2 ≥ 1`). -/
example : (1 : ℝ) * bt4 (2 - 1) ≤ ffP 1 1 (bt4 (2 - 1)) := hfB_P (by decide) (by norm_num)

/-- **Scale check** (arithmetic only): with `T = 10⁶`, `n = 100`, coarsest epoch `Bt 0 = T/n = 10⁴`, constant part
`A = √(T/n) = 100` and `B = 1`, the horizon part of the bound is `T·(A/Bt 0 + B/√(Bt 0)) = 2·10⁴ = 2·√(nT)`. -/
example : (10 ^ 6 : ℝ) * (100 / 10 ^ 4 + 1 / √(10 ^ 4 : ℝ)) = 2 * √((100 : ℝ) * 10 ^ 6) := by
  have h1 : √(10 ^ 4 : ℝ) = 100 := by
    rw [show (10 ^ 4 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : √((100 : ℝ) * 10 ^ 6) = 10 ^ 4 := by
    rw [show ((100 : ℝ) * 10 ^ 6) = (10 ^ 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, h2]; norm_num

/-- `Wocc_le` at a concrete point (positive control, `L = M = 1`, `xmin = 1`, `Θ = 0`): `Wocc(4) ≤ 2 + 2·√4`. -/
example : Pool.P0222.Wocc 1 1 1 1 1 1 0 4 ≤ (2 * 1 / 1 + 2 * √(1 * (0 * (1 * 1 / 1)))) + 2 * √(1 * 1) * √((4 : ℕ) : ℝ) :=
  Wocc_le zero_le_one zero_le_one (by norm_num) 4

open Pool.P0194 Pool.P0194.Tests in
/-- **`alg_expect_of` instantiated** on P0194's test instance `par` (horizon `2`, arm `0`) with the trivial event
`G = True` and the trivial pathwise bound `rest = 2` (`aPol ≤ 1`, losses `≥ 0`): `algTerm ≤ wE·2 + 0`. -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool) (φ : ℕ → ℕ → ℕ → Fin par.K → Fin 1 → Bool) (rc0 : RC par) :
    Pool.P0234.algTerm par ℓ ωs φ rc0 2 0 ≤
      par.wE * ∑ ω : Fin 2 → RC par, Pool.P0202.pw (wR par) ω * (if True then (2 : ℝ) else 0) +
        par.wE * (2 : ℕ) * ∑ ω : Fin 2 → RC par, Pool.P0202.pw (wR par) ω * (if True then 0 else 1) :=
  alg_expect_of par ℓ ωs φ rc0 Pool.P0207.Tests.par_isLaw (by decide) (by norm_num [par]) 2 0 (fun _ => True)
    (fun _ => 2) (fun ω _ => by
      have h : ∀ u ∈ Finset.range 2, aPol par ℓ ωs φ (Pool.P0210.extR par rc0 ω) u - ((ℓ u 0).toNat : ℝ) ≤ 1 :=
        fun u _ => by
          have := Pool.P0228.aPol_le_one par ℓ ωs φ (Pool.P0210.extR par rc0 ω) u
          have : (0 : ℝ) ≤ ((ℓ u 0).toNat : ℝ) := Nat.cast_nonneg _
          linarith
      calc _ ≤ ∑ _u ∈ Finset.range 2, (1 : ℝ) := Finset.sum_le_sum h
        _ = 2 := by simp)

/-- **The margin budget is thread-dependent** (issue: a uniform budget forces coarse-scale margins on fine threads).
On `bt4` (`A = B = 1`, `D = 2`): the finest thread's budget is only `c = A + B·√(Bt 1) = 2`, while the coarsest
thread's is `Bt 0·a 1 + c = 4·(1 + 1) + 2 = 10`. -/
theorem wP_fine : wP 1 1 bt4 2 1 = 2 := by
  unfold wP ccP bt4
  simp; norm_num

theorem wP_coarse : wP 1 1 bt4 2 0 = 10 := by
  unfold wP ccP aaP bt4
  simp
  norm_num

theorem wP_fine_lt_coarse : wP 1 1 bt4 2 1 < wP 1 1 bt4 2 0 := by
  rw [wP_fine, wP_coarse]; norm_num

/-- `rhs_le_thread` instantiated on `bt4` (`ρ = 4`, horizon `8`, counts `1`): the per-thread weight is
`4·(1 + √1)·1 + (1 + √1)·1 = 10` (charging every thread at the coarsest scale `√(Bt 0) = 2` would give
`4·(1 + 2)·2 = 24`). -/
example : (8 : ℝ) * aaP 1 1 bt4 0 + ∑ j ∈ Finset.Ico 1 2, (bt4 (j - 1) : ℝ) * 1 * aaP 1 1 bt4 j +
    1 * ccP 1 1 bt4 2 ≤ 8 * (1 / bt4 0 + 1 / √(bt4 0 : ℝ)) + walkW 1 1 bt4 2 4 (fun _ => 1) :=
  rhs_le_thread zero_le_one zero_le_one bt4_pos
    (fun j hj => by
      unfold bt4
      rcases Nat.lt_or_ge j 2 with h | h
      · interval_cases j; norm_num
      · have h1 : j ≠ 0 := by omega
        have h2 : j - 1 ≠ 0 := by omega
        simp [h1, h2])
    8 (fun _ => 1) (fun _ => zero_le_one)

theorem walkW_bt4 : walkW 1 1 bt4 2 4 (fun _ => 1) = 10 := by
  unfold walkW ccP bt4
  simp
  norm_num

end Pool.P0250.Tests
