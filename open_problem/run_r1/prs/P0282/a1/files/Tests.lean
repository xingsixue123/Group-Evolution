import Pool.P0282.MargBound

/-! Tests for the thread arithmetic of P0261's family. -/

namespace Pool.P0282.Tests

open Finset Pool.P0261 Pool.P0282

/-- `Bm 1 16 = 4`, so the floor of `n = 1`, `T = 16`, `Kc = 1` is `xf = 1/4`. -/
theorem xf_16 : xf 1 16 1 = 1 / 4 := by
  unfold xf Bm; norm_num [Nat.log]

/-- Thread 1 (`Bt = 8`) has rate `1/2 > xf` and `x·T/Bt = 1 ≤ 2n`. -/
theorem thread1_16 : xr 1 16 1 1 = 1 / 2 ∧ xr 1 16 1 1 * ((16 : ℕ) / (Bt 16 1 : ℝ)) = 1 := by
  have hk : kx 1 16 1 1 = 2 := by unfold kx Bm Bt Dp; norm_num [Nat.log]
  unfold xr; rw [hk]
  have : Bt 16 1 = 8 := by unfold Bt Dp; norm_num [Nat.log]
  rw [this]; norm_num

/-- **Negative control**: at the floor (thread 4, `Bt = 1`, rate `1/4 = xf`) the per-thread bound fails:
`x·T/Bt = 4 > 2n = 2`. So `xr_mul_le` needs `xf < x_j`. -/
theorem floor_thread_16 : xr 1 16 1 4 = xf 1 16 1 ∧ 2 * (1 : ℝ) < xr 1 16 1 4 * ((16 : ℕ) / (Bt 16 4 : ℝ)) := by
  have hk : kx 1 16 1 4 = 4 := by unfold kx Bm Bt Dp; norm_num [Nat.log]
  have hb : Bt 16 4 = 1 := by unfold Bt Dp; norm_num [Nat.log]
  refine ⟨?_, ?_⟩
  · unfold xr; rw [hk, xf_16]; norm_num
  · unfold xr; rw [hk, hb]; norm_num

/-- Multiples of `4` below `10` are `0, 4, 8`: `3 ≤ 10/4 + 1`. -/
example : ((range 10).filter (fun t => 4 ∣ t)).card = 3 := by decide

example : ((((range 10).filter (fun t => 4 ∣ t)).card : ℕ) : ℝ) ≤ (10 : ℕ) / (4 : ℕ) + 1 :=
  card_dvd_le 10 4 (by norm_num)

/-- `lenOf 4 16 (Bt 16) 1 = 16 + 8 + 4 + 2 = 30 ≤ 4·Bt 1 = 32` (nearly tight). -/
theorem lenOf_16 : Pool.P0238.lenOf 4 16 (Bt 16) 1 = 30 := by
  unfold Pool.P0238.lenOf Bt Dp; norm_num [Nat.log]; decide

example : Pool.P0238.lenOf 4 16 (Bt 16) 1 ≤ 4 * Bt 16 1 :=
  lenOf_le 16 16 4 (by unfold Dp; norm_num [Nat.log]) 1 le_rfl

/-- `T < 4n·Bm²` at `n = 1`, `T = 16`: `16 < 64`. -/
example : 16 < 4 * 1 * (Bm 1 16 * Bm 1 16) := T_lt_Bm_sq 1 16 le_rfl

end Pool.P0282.Tests
