import Pool.P0264.WalkLvl

namespace Pool.P0264.Tests

open Pool.P0264

/-- Multiples of `4` below `10`: `0, 4, 8`, i.e. `3 ≤ 10/4 + 1 = 3` (tight). -/
example : ((Finset.range 10).filter (fun s => 4 ∣ s)).card = 3 := by decide

theorem card_mult_example : ((Finset.range 10).filter (fun s => 4 ∣ s)).card ≤ 10 / 4 + 1 := card_mult_le 10 4 (by norm_num)

/-- **Why per level.** With a total count `Kb = 100` (e.g. `n·polylog`), the coarsest level of a horizon `NE = 64` with
epoch `Bt = 64` has at most `64/64 + 1 = 2` epoch starts, so it is charged `min(100, 2) = 2` bad starts instead of
`100`. -/
example : min (100 : ℝ) (((64 / 64 : ℕ) : ℝ) + 1) = 2 := by norm_num

end Pool.P0264.Tests
