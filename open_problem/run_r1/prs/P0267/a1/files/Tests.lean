import Pool.P0267.WalkBad
import Pool.P0250.Tests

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

/-- Negative control: without the count cap `K` the bound can fail. With counts `nb = 3` (above `K = 1`) the
weight `walkW 1 1 bt4 2 4 (fun _ => 3) = 30` exceeds `2·4·(1 + (√(T·K) + √(Bt 0)))` for `T = 0`, `K = 1` (both count hypotheses fail: `3 > K` and `3 > T/Bt + 1 = 1`)
(`= 2·4·(1 + 0 + 2) = 24`). -/
theorem cap_needed : ¬ Pool.P0250.walkW 1 1 Pool.P0250.Tests.bt4 2 4 (fun _ => 3) ≤
    (2 : ℕ) * max 4 1 * (1 * 1 + 1 * (√(0 * 1) + √(Pool.P0250.Tests.bt4 0 : ℝ))) := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : √(1 : ℝ) = 1 := Real.sqrt_one
  unfold Pool.P0250.walkW Pool.P0250.ccP Pool.P0250.Tests.bt4
  simp [h4, h1]
  norm_num

end Pool.P0267.Tests
