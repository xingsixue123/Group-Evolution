import Pool.P0259.LevelSplit
import Pool.P0207.Tests

/-!
# Tests for the per-level split
-/

namespace Pool.P0259.Tests

open Pool.P0259

/-! ### Three levels, `Bt = (4, 2, 1)`, `NE = 8`, every epoch start bad: `nb = (2, 4, 8)`. -/

def Bt3 : ℕ → ℕ := fun j => if j = 0 then 4 else if j = 1 then 2 else 1

def nb3 : ℕ → ℕ := fun j => if j = 0 then 2 else if j = 1 then 4 else 8

/-- A heavy level-1 weight (a coarse level): `a = (0, 100, 1)`, `c = 1`. -/
noncomputable def a3 : ℕ → ℝ := fun j => if j = 1 then 100 else if j = 0 then 0 else 1

/-- The actual right-hand side: `4·2·100 + 2·4·1 + 8·1 = 816`. -/
theorem walkRHS_a3 : walkRHS 8 3 Bt3 nb3 a3 1 = 816 := by
  simp [walkRHS, Bt3, nb3, a3, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
  norm_num

/-- The all-bad counts are the level caps: `Bt_j · nb_j ≤ NE + Bt_j` (here `8 ≤ 12`, `8 ≤ 10`, `8 ≤ 9`). -/
theorem cap3 : ∀ j ∈ Finset.Ico 1 3, (fun j => j = 1) j →
    (Bt3 (j - 1) : ℝ) * (nb3 (j - 1) : ℝ) ≤ 8 + Bt3 (j - 1) := by
  intro j hj h; subst h; norm_num [Bt3, nb3]

/-- The split with level 1 coarse: `816 ≤ 16 + 1200`, where the fine part keeps only level 2 and `c`. -/
example : walkRHS 8 3 Bt3 nb3 a3 1 ≤
    walkRHS 8 3 Bt3 nb3 (aFine (fun j => j = 1) a3) 1 + coarseSum 8 3 Bt3 (fun j => j = 1) a3 :=
  walkRHS_split 8 3 Bt3 nb3 a3 1 (fun j => j = 1)
    (fun j => by unfold a3; split_ifs <;> norm_num) cap3

theorem split_values :
    walkRHS 8 3 Bt3 nb3 (aFine (fun j => j = 1) a3) 1 = 16 ∧
    coarseSum 8 3 Bt3 (fun j => j = 1) a3 = 1200 := by
  constructor
  · simp [walkRHS, aFine, Bt3, nb3, a3, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]; norm_num
  · simp [coarseSum, Bt3, a3, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]; norm_num

/-- With ONE weight `M` for all levels (P0197/P0207), `M ≥ Bt_0·a_1 = 400`, so `M·Σ nb = 400·14 = 5600`; with the
split the fine weight is `max(Bt_1·a_2, c) = 2`, so `M_fine·Σ nb + coarseSum = 28 + 1200`. -/
example : (400 : ℝ) * (2 + 4 + 8) = 5600 ∧ (2 : ℝ) * (2 + 4 + 8) + 1200 = 1228 := by norm_num

/-- **Negative control: the level cap is needed.** With level-0 count `100` (more than the `2` epoch starts below
`8`), the split's conclusion FAILS. -/
theorem cap_needed :
    ¬ (walkRHS 8 3 Bt3 (fun j => if j = 0 then 100 else nb3 j) a3 1 ≤
      walkRHS 8 3 Bt3 (fun j => if j = 0 then 100 else nb3 j) (aFine (fun j => j = 1) a3) 1 +
        coarseSum 8 3 Bt3 (fun j => j = 1) a3) := by
  simp [walkRHS, aFine, coarseSum, Bt3, nb3, a3, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
  norm_num

/-- `card_dvd_range_le` is attained: the multiples of `2` below `5` are `0, 2, 4` (`= 5/2 + 1`). -/
example : ((Finset.range 5).filter fun s => 2 ∣ s).card = 5 / 2 + 1 := by decide

/-- With no coarse level the split is P0207's bound: `aFine` is `a` and `coarseSum` is `0`. -/
example (a : ℕ → ℝ) : aFine (fun _ => False) a = a ∧ coarseSum 8 3 Bt3 (fun _ => False) a = 0 := by
  refine ⟨funext fun j => by simp [aFine], by simp [coarseSum]⟩

/-! ### Joint satisfiability of `exp_walkRHS_split`: P0207's instance `parBig` (one level), with every level
coarse. -/

open Pool.P0207.Tests2 in
example (ℓ : Pool.P0001.LossSeq 2) :=
  exp_walkRHS_split parBig ℓ parBig_isLaw (by norm_num) parBig_bt (Ld := 0) (NE := 2) (Lt := 0) (by norm_num)
    le_rfl
    (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩)
    (fun _ a _ _ ha => by show a % 2 = a; exact Nat.mod_eq_of_lt ha)
    (fun _ a hj _ _ => by show 0 = _; simp at hj; omega)
    (ps := 1) (q := 0) (by norm_num) le_rfl le_rfl (by norm_num) (fun a b h => by simpa using h)
    (xmin := 1 / 106) (by norm_num) (fun _ => le_rfl) (by norm_num) le_rfl (by norm_num) 16 0 (by norm_num)
    (by norm_num) (by norm_num) 2 0
    (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F _ => ?_)
      have hF : F.card ≤ 2 := by
        have := Finset.card_le_univ F; simpa using this
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero])
    16 (by norm_num) (by norm_num) (fun _ => by norm_num) (fun _ => 1) 1 1 (by norm_num) (fun _ => True)
    (fun _ => by norm_num) (fun j _ _ h => absurd trivial h) le_rfl

end Pool.P0259.Tests
