import Pool.P0294.Statement

/-! Tests: the pieces of the probing bound on concrete values. -/

namespace Pool.P0294.Tests

open Pool.P0294

/-- The abstract final arithmetic at the all-ones point (`Λ = Q = n = 1`, every term at its bound or zero). -/
example : (0 : ℝ) * 0 * ((4 * 1 + 2) * 0 + 5 * 0 * 0) + 0 * 0 + 0 * (0 * 0 * (2 * 0 * (2 * 1 + 1) + 1) +
    0 * (2 * 1 + 1) * 0) + 0 * 0 ≤ 100000000000000000 * 1 ^ 30 * 1 :=
  good_final_arith 1 1 0 0 1 0 0 0 0 0 0 0 le_rfl le_rfl le_rfl (by norm_num) le_rfl (by norm_num) le_rfl le_rfl
    le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl le_rfl
    (by norm_num)

/-- A non-degenerate point (`Λ = 2`, `Q = 4`, `n = 2`, every term positive): the final arithmetic still applies. -/
example : (1 : ℝ) * 1 * ((4 * 2 + 2) * 1 + 5 * 1 * 1) + 1 * 1 + 1 * (1 * 1 * (2 * 1 * (2 * 2 + 1) + 1) +
    1 * (2 * 2 + 1) * 1) + 1 * 1 ≤ 100000000000000000 * 2 ^ 30 * 4 :=
  good_final_arith 2 4 1 1 2 1 1 1 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `Wocc` at age `0` with zero widths is its occupancy constant `2L/xmin`. -/
example : Pool.P0222.Wocc 1 1 0 0 1 0 0 0 ≤ 2 * 1 / 1 + 2 * Real.sqrt (1 * (0 * (0 * 0 / 1))) + 4 * Real.sqrt (1 * 0) *
    Real.sqrt 0 := Wocc_le4 (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)

/-- The main theorem's type. -/
example : Pool.P0001.MinimaxPolylogAchievable := main

end Pool.P0294.Tests
