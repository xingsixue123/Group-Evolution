import Pool.P0267.WalkBad
import Pool.P0250.Tests
import Pool.P0231.Tests

/-! Tests for the per-thread bad counts of P0250's walk weight. -/

open Finset

namespace Pool.P0267.Tests

/-- Every round bad: thread `0` with epoch `2` below `T = 8` has exactly the `4` epoch starts `0, 2, 4, 6`. -/
theorem nBadB_all_bad : Pool.P0135.nBadB 8 (fun _ => 2) (fun _ _ => Pool.P0135.Out.bad) 0 = 4 := by
  unfold Pool.P0135.nBadB; decide

/-- Positive control: `4 ≤ 8/2 + 1`. -/
example : Pool.P0135.nBadB 8 (fun _ => 2) (fun _ _ => Pool.P0135.Out.bad) 0 ≤ 8 / 2 + 1 :=
  Pool.P0267.nBadB_le 8 _ _ 0 (by norm_num)

/-- Negative control: the `+ 1` is needed (`T = 7`: starts `0, 2, 4, 6`, but `7 / 2 = 3`). -/
theorem plus_one_needed :
    ¬ Pool.P0135.nBadB 7 (fun _ => 2) (fun _ _ => Pool.P0135.Out.bad) 0 ≤ 7 / 2 := by
  unfold Pool.P0135.nBadB; decide

/-- `walkW_le_count` applies to P0250's test weight (`walkW 1 1 bt4 2 4 (fun _ => 1) = 10`, `T = 4`, `K = 1`):
`10 ≤ 2·4·(1 + (√4 + √4)) = 40`. -/
example : Pool.P0250.walkW 1 1 Pool.P0250.Tests.bt4 2 4 (fun _ => 1) ≤
    (2 : ℕ) * max 4 1 * (1 * 1 + 1 * (√(4 * 1) + √(Pool.P0250.Tests.bt4 0 : ℝ))) :=
  Pool.P0267.walkW_le_count (by norm_num) zero_le_one zero_le_one (by norm_num) zero_le_one (by norm_num)
    Pool.P0250.Tests.bt4_pos
    (fun i j hij hj => by unfold Pool.P0250.Tests.bt4; split_ifs <;> omega)
    (fun _ => 1) (fun _ => zero_le_one)
    (fun j => by
      have : (0 : ℝ) ≤ 4 / (Pool.P0250.Tests.bt4 j : ℝ) := by positivity
      linarith)
    (fun _ => le_rfl)

/-- Negative control (both caps violated at once; see `K_cap_needed` and `T_cap_needed` for each cap alone). With counts `nb = 3`
(above `K = 1` and above `T/Bt + 1 = 1` for `T = 0`) the weight `walkW 1 1 bt4 2 4 (fun _ => 3) = 30` exceeds
`2·4·(1 + (√(T·K) + √(Bt 0))) = 24`. -/
theorem cap_needed : ¬ Pool.P0250.walkW 1 1 Pool.P0250.Tests.bt4 2 4 (fun _ => 3) ≤
    (2 : ℕ) * max 4 1 * (1 * 1 + 1 * (√(0 * 1) + √(Pool.P0250.Tests.bt4 0 : ℝ))) := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : √(1 : ℝ) = 1 := Real.sqrt_one
  unfold Pool.P0250.walkW Pool.P0250.ccP Pool.P0250.Tests.bt4
  simp [h4, h1]
  norm_num

/-- Negative control (only the `K` cap violated): with `T = 100` the counts `nb = 3` satisfy `nb ≤ T/Bt j + 1`
(`≥ 26`), but not `nb ≤ K = 0`; the bound with `K = 0` is `2·4·(0 + 1·(0 + 2)) = 16 < 30`. So `hKj` is needed. -/
theorem K_cap_needed :
    (∀ j, (3 : ℝ) ≤ (100 : ℝ) / Pool.P0250.Tests.bt4 j + 1) ∧
    ¬ Pool.P0250.walkW 1 1 Pool.P0250.Tests.bt4 2 4 (fun _ => 3) ≤
      (2 : ℕ) * max 4 1 * (1 * 0 + 1 * (√(100 * 0) + √(Pool.P0250.Tests.bt4 0 : ℝ))) := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : √(1 : ℝ) = 1 := Real.sqrt_one
  refine ⟨fun j => ?_, ?_⟩
  · unfold Pool.P0250.Tests.bt4; split_ifs <;> norm_num
  · unfold Pool.P0250.walkW Pool.P0250.ccP Pool.P0250.Tests.bt4
    simp [h4, h1]
    norm_num

/-- Negative control (only the `T/Bt + 1` cap violated): with `T = 0`, `K = 10`, `A = 0`, `B = ρ = 1`, the counts
`nb = 10` satisfy `nb ≤ K` but not `nb ≤ T/Bt j + 1 = 1`; then `walkW 0 1 bt4 2 1 (fun _ => 10) = 20` exceeds the
bound `2·1·(0 + (√(0·10) + √4)) = 4`. So `hN` is needed. -/
theorem T_cap_needed :
    (∀ j, ¬ ((10 : ℝ) ≤ (0 : ℝ) / Pool.P0250.Tests.bt4 j + 1)) ∧
    ¬ Pool.P0250.walkW 0 1 Pool.P0250.Tests.bt4 2 1 (fun _ => 10) ≤
      (2 : ℕ) * max 1 1 * (0 * 10 + 1 * (√(0 * 10) + √(Pool.P0250.Tests.bt4 0 : ℝ))) := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : √(1 : ℝ) = 1 := Real.sqrt_one
  refine ⟨fun j => ?_, ?_⟩
  · unfold Pool.P0250.Tests.bt4; split_ifs <;> norm_num
  · unfold Pool.P0250.walkW Pool.P0250.ccP Pool.P0250.Tests.bt4
    simp [h4, h1]
    norm_num

/-- **`exp_walkW_le` with two-point weights** (`w = (1/2, 1/2)`, counts `nb ω j = ω` for `ω ∈ {0, 1}`) on `bt4`,
`T = 4`: `E[walkW] ≤ 2·max(4,1)·(1·Kb + 1·(√(4·Kb) + √4))` with `Kb = E[Σ_{k<2} nb_k]`. -/
example : ∑ ω : Fin 2, (1 / 2 : ℝ) * Pool.P0250.walkW 1 1 Pool.P0250.Tests.bt4 2 4 (fun _ => ((ω : ℕ) : ℝ)) ≤
    (2 : ℕ) * max 4 1 * (1 * (∑ ω : Fin 2, (1 / 2 : ℝ) * ∑ k ∈ range 2, (fun _ => ((ω : ℕ) : ℝ)) k)
      + 1 * (√((4 : ℕ) * ∑ ω : Fin 2, (1 / 2 : ℝ) * ∑ k ∈ range 2, (fun _ => ((ω : ℕ) : ℝ)) k)
        + √(Pool.P0250.Tests.bt4 0 : ℝ))) :=
  Pool.P0267.exp_walkW_le (Ω := Fin 2) (fun _ => 1 / 2) (fun _ => by norm_num) (by simp) (by norm_num) zero_le_one
    zero_le_one (by norm_num) (Nat.cast_nonneg 4) Pool.P0250.Tests.bt4_pos
    (fun i j hij hj => by unfold Pool.P0250.Tests.bt4; split_ifs <;> omega)
    (fun ω _ => ((ω : ℕ) : ℝ)) (fun ω _ => Nat.cast_nonneg _)
    (fun ω j => by
      have h1 : ((ω : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp ω.2
      have : (0 : ℝ) ≤ ((4 : ℕ) : ℝ) / Pool.P0250.Tests.bt4 j := by positivity
      linarith)

/-- **`exp_walkW_nbad` instantiates** on P0231's `withAlgG` test instance (P0194's `par`: `D = 1`, `Bt = 1`), with
`IsLaw`, `N > 0` and `BtHyp` discharged: the hypotheses are jointly satisfiable. -/
noncomputable example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (Pool.P0225.withAlgG Pool.P0194.Tests.par 1 1 2 1 1 (1 / 4)
      (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))).K → Fin 1 → Bool)
    (rc0 : Pool.P0194.RC (Pool.P0225.withAlgG Pool.P0194.Tests.par 1 1 2 1 1 (1 / 4)
      (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)))) (cstar : ℕ → ℕ → Fin 1) :=
  Pool.P0267.exp_walkW_nbad Pool.P0194.Tests.par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ
    ωs φ 3 rc0 Pool.P0207.Tests.par_isLaw (by decide) ⟨Nat.one_pos, fun _ => Nat.one_pos, fun r hr => absurd hr (by show ¬ r + 1 < 1; omega), rfl⟩ (A := 1) (B := 1) (ρ := 1) zero_le_one zero_le_one zero_le_one cstar

end Pool.P0267.Tests
