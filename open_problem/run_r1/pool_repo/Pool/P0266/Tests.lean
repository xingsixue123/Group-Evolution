import Pool.P0266.Arr
import Pool.P0207.Tests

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


/-! ### Joint satisfiability of `exp_walkW`, `sum_notFit_le` and `exp_budget`: P0225's `withAlgG` on P0207's instance
`parBig` (horizon `T = 2`, one thread, `D = 1`, `Lv = 2`, entry-order layout, schedule `levTh 0`, `ps = 1`, `q = 0`).
Each theorem below applies the PR's statement with EVERY hypothesis discharged (`have h := …`); the conclusion `True`
only records that the application type-checks (a term-mode `example` exceeds the recursion depth while elaborating
the inferred type). -/

open Pool.P0207.Tests2

attribute [local instance] Pool.P0082.coinFintype

/-- `withAlgG` on `parBig` (`η = 1`, `L = 2`, `N = 1`, `G = 1`, `γ = 1`, `wE = 1/4`, no perturbation). -/
noncomputable abbrev QB : Pool.P0194.ParD 2 (Fin 2) :=
  Pool.P0225.withAlgG parBig 1 2 1 1 1 (1 / 4) (fun _ _ _ _ => 0)

/-- `withAlgG` changes only ALG's fields, so `parBig`'s law carries over. -/
theorem QB_isLaw : QB.IsLaw := parBig_isLaw

open Classical in
/-- **`exp_budget` instantiated** (`κ = 1`, horizon `2 ≤ 2^2`, `P.wE = wE = 1/4`): every hypothesis discharged. -/
theorem exp_budget_inst (ℓ : Pool.P0001.LossSeq 2) (rc0 : Pool.P0194.RC QB) (ωs : Fin 2 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin QB.K → Fin 2 → Bool) : True := by
  have h := exp_budget parBig 1 2 1 1 1 (1 / 4) (fun _ _ _ _ => 0) ℓ ωs φ 2 rc0 QB_isLaw (by show 0 < 1; norm_num) (by norm_num [Pool.P0225.withAlgG]) rfl
    (by norm_num [Pool.P0225.withAlgG]) (by norm_num [Pool.P0225.withAlgG]) le_rfl (Ls := 1) (Lb := 1) (Lc := 1) (Lt := 1) (κ := 1) (by norm_num [Pool.P0225.withAlgG]) (by norm_num [Pool.P0225.withAlgG])
    (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num [Pool.P0225.withAlgG])⟩)
  trivial

open Classical in
/-- **`exp_walkW` instantiated** (`A = 1`, `B = 0`, `ρ = 1`, `M = 1`, no coarse level): every hypothesis
discharged. -/
theorem exp_walkW_inst (ℓ : Pool.P0001.LossSeq 2) (rc0 : Pool.P0194.RC QB) : True := by
  have h := exp_walkW parBig 1 2 1 1 1 (1 / 4) (fun _ _ _ _ => 0) ℓ 2 rc0 (A := 1) (B := 0) (ρ := 1) (by norm_num [Pool.P0225.withAlgG]) le_rfl
    (by norm_num [Pool.P0225.withAlgG]) rfl QB_isLaw (by show 0 < 1; norm_num) parBig_bt (Ld := 0) (Lf := 0) rfl (by norm_num [Pool.P0225.withAlgG]) le_rfl
    (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num [Pool.P0225.withAlgG])⟩)
    (fun _ a _ _ ha => by show a % 2 = a; exact Nat.mod_eq_of_lt ha)
    (fun _ a hj _ _ => by show 0 = _; simp [Pool.P0225.withAlgG] at hj; omega)
    (ps := 1) (q := 0) (by norm_num [Pool.P0225.withAlgG]) le_rfl le_rfl (by norm_num [Pool.P0225.withAlgG]) (fun a b h => by simpa [Pool.P0225.withAlgG] using h)
    (xmin := 1 / 106) (by norm_num [Pool.P0225.withAlgG]) (fun _ => le_rfl) (by norm_num [Pool.P0225.withAlgG]) le_rfl (by norm_num [Pool.P0225.withAlgG]) 16 0 (by norm_num [Pool.P0225.withAlgG])
    (by norm_num [Pool.P0225.withAlgG]) (by norm_num [Pool.P0225.withAlgG]) 2 0 (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F _ => ?_)
      have hF : F.card ≤ 2 := by
        have := Finset.card_le_univ F; simpa using this
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero]) 16 (by norm_num [Pool.P0225.withAlgG]) (by norm_num [Pool.P0225.withAlgG]) (fun _ => by show _ ≤ ((53 : ℕ) : ℝ); norm_num [Pool.P0225.withAlgG])
    1 (by norm_num [Pool.P0225.withAlgG]) (fun _ => False) (fun j hj1 hjD _ => by simp [Pool.P0225.withAlgG] at hjD; omega)
    (by simp [Pool.P0250.ccP, Pool.P0225.withAlgG])
  trivial

open Classical in
/-- **`sum_notFit_le` instantiated** (same instance and merge/sampling parameters): every hypothesis discharged. -/
theorem sum_notFit_le_inst (ℓ : Pool.P0001.LossSeq 2) (rc0 : Pool.P0194.RC QB) : True := by
  have h := sum_notFit_le parBig 1 2 1 1 1 (1 / 4) (fun _ _ _ _ => 0) ℓ 2 rc0 rfl QB_isLaw (by show 0 < 1; norm_num) (Lf := 0)
    (ps := 1) (q := 0) ⟨by norm_num [Pool.P0225.withAlgG], le_rfl⟩ le_rfl (by norm_num [Pool.P0225.withAlgG]) (fun a b h => by simpa [Pool.P0225.withAlgG] using h) parBig_bt
    (by norm_num [Pool.P0225.withAlgG]) (fun r a => by
      show Pool.P0085.levTh 0 (fun _ => 1) r a + 1 < 2
      unfold Pool.P0085.levTh
      have := Pool.P0062.levPR_le 0 ((a + 1) / (fun _ => 1) r - 1); omega)
    (xmin := 1 / 106) (by norm_num [Pool.P0225.withAlgG]) (fun _ => le_rfl) (by norm_num [Pool.P0225.withAlgG]) le_rfl (by norm_num [Pool.P0225.withAlgG]) 16 0 (by norm_num [Pool.P0225.withAlgG])
    (by norm_num [Pool.P0225.withAlgG]) (by norm_num [Pool.P0225.withAlgG])
    (fun a _ r _ => by
      show Pool.P0085.levTh 0 (fun _ => 1) r a ≤ 0
      unfold Pool.P0085.levTh; exact Pool.P0062.levPR_le _ _)
    2 0 (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F _ => ?_)
      have hF : F.card ≤ 2 := by
        have := Finset.card_le_univ F; simpa using this
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero]) 16 (by norm_num [Pool.P0225.withAlgG]) (by norm_num [Pool.P0225.withAlgG]) (fun _ => by show _ ≤ ((53 : ℕ) : ℝ); norm_num [Pool.P0225.withAlgG]) (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num [Pool.P0225.withAlgG])⟩)
  trivial

end Pool.P0266.Tests
