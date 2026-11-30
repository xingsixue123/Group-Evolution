import Pool.P0266.Arr

/-!
# Tests for P0266
-/

namespace Pool.P0266.Tests

open Pool.P0266

/-- Two threads: `Bt 0 = 4`, `Bt 1 = 1`. -/
def bt4 : ℕ → ℕ := fun j => if j = 0 then 4 else 1

theorem bt4_pos : ∀ j, 0 < bt4 j := fun j => by unfold bt4; split_ifs <;> norm_num

/-- **`walkW_eq` instantiated** (`A = B = ρ = 1`, `D = 2`, counts `nb 0 = 3`, `nb 1 = 5`, horizon `8`): both sides
equal `walkW = (1 + √1)·3 + (1 + √1)·5 = 16`. -/
example : Pool.P0250.walkW 1 1 bt4 2 1 (fun j => ((if j = 0 then 3 else 5 : ℕ) : ℝ)) =
    Pool.P0259.walkRHS 8 2 bt4 (fun j => if j = 0 then 3 else 5) (aW 1 1 bt4 1) (Pool.P0250.ccP 1 1 bt4 2) :=
  walkW_eq bt4_pos 8 2 _

theorem walkW_value : Pool.P0250.walkW 1 1 bt4 2 1 (fun j => ((if j = 0 then 3 else 5 : ℕ) : ℝ)) = 16 := by
  simp [Pool.P0250.walkW, Pool.P0250.ccP, bt4]
  norm_num

/-- **Negative control** (`walkW_eq` needs `0 < Bt j`): with an epoch length `0` the weight `aW` divides by zero, and
the two sides differ (`walkW = 2`, `walkRHS = 0`). -/
theorem walkW_eq_fails_zero :
    Pool.P0250.walkW 1 1 (fun _ => 0) 2 1 (fun j => ((if j = 0 then 1 else 0 : ℕ) : ℝ)) ≠
      Pool.P0259.walkRHS 8 2 (fun _ => 0) (fun j => if j = 0 then 1 else 0) (aW 1 1 (fun _ => 0) 1)
        (Pool.P0250.ccP 1 1 (fun _ => 0) 2) := by
  simp [Pool.P0250.walkW, Pool.P0259.walkRHS, Pool.P0250.ccP, aW]

/-- **`avg_le` instantiated** on two equally likely arrays (`F = X = 1`, `Y = Q = 0`, `W = C = 1`, `T₀ = 0`):
`Σ w·F = 1 ≤ 1·(1 + 1) + 0 + 0`. -/
example : ∑ a : Fin 2, (1 / 2 : ℝ) * 1 ≤ 1 * (1 + ∑ a : Fin 2, (1 / 2 : ℝ) * 1) + 1 * ∑ a : Fin 2, (1 / 2 : ℝ) * 0 +
    1 * 0 * ∑ a : Fin 2, (1 / 2 : ℝ) * 0 :=
  avg_le (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num) (fun _ => 1) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) (fun _ => by norm_num)

open Classical in
/-- `find_congr` on equal predicates (positive control). -/
example : (if hp : ∃ y : ℕ, y = 3 then some (Nat.find hp) else none) =
    (if hq : ∃ y : ℕ, 3 = y then some (Nat.find hq) else none) :=
  find_congr (funext fun y => propext eq_comm)

/-- `aW` at level `0` is `0`, at level `1` it is `ρ(A + B√(Bt 1))/Bt 0`. -/
example : aW 1 1 bt4 2 0 = 0 ∧ aW 1 1 bt4 2 1 = 1 := by
  refine ⟨by simp [aW], ?_⟩
  simp [aW, bt4]; norm_num

end Pool.P0266.Tests
