import Pool.P0159.Dwell

/-! Tests for the dwell bound: a two-thread schedule `Bt = (2, 1)`. -/

namespace Pool.P0159.Tests

open Pool.P0065 Pool.P0159

/-- Two threads with epochs `2` and `1`. -/
def Bt2 : ℕ → ℕ := fun r => if r = 0 then 2 else 1

theorem hB2 : BtHyp 2 Bt2 := ⟨by norm_num, fun r => by unfold Bt2; split_ifs <;> norm_num,
  fun r hr => by unfold Bt2; split_ifs <;> simp_all, by simp [Bt2]⟩

theorem canonT_one : canonT 2 Bt2 1 = 1 := by
  apply le_antisymm (canonT_le_of_dvd (by simp [Bt2]))
  by_contra h
  have h0 : canonT 2 Bt2 1 = 0 := by omega
  have := hB2.canonT_dvd 1
  rw [h0] at this; simp [Bt2] at this

theorem canonT_two : canonT 2 Bt2 2 = 0 := Nat.le_zero.mp (canonT_le_of_dvd (by simp [Bt2]))

/-- One copy entering thread 1 at unit 0. -/
theorem cur0 (u : ℕ) (hu : u ≤ 1) : curT (fun _ : Fin 1 => 0) (fun _ => 1) 2 Bt2 0 u = 1 := by
  interval_cases u
  · rfl
  · rw [curT_succ (by simp), canonT_one]; rfl

theorem cur2 : curT (fun _ : Fin 1 => 0) (fun _ => 1) 2 Bt2 0 2 = 0 := by
  rw [curT_succ (by simp), cur0 1 le_rfl, canonT_two]; rfl

/-- **The dwell bound is attained**: the copy spends exactly `Bt 0 = 2` units (0 and 1) in thread 1. -/
theorem dwell_tight :
    ((Finset.Ico 0 3).filter (fun u => (fun _ : Fin 1 => 0) 0 ≤ u ∧
      curT (fun _ : Fin 1 => 0) (fun _ => 1) 2 Bt2 0 u = 1)).card = Bt2 0 := by
  have : (Finset.Ico 0 3).filter (fun u => (fun _ : Fin 1 => 0) 0 ≤ u ∧
      curT (fun _ : Fin 1 => 0) (fun _ => 1) 2 Bt2 0 u = 1) = {0, 1} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, h3⟩, -, h⟩
      interval_cases u <;> simp_all [cur2]
    · rintro (rfl | rfl)
      · exact ⟨by norm_num, le_rfl, cur0 0 (by norm_num)⟩
      · exact ⟨by norm_num, by norm_num, cur0 1 le_rfl⟩
  rw [this]; simp [Bt2]

/-- The general bound instantiates (and is attained here). -/
example : ((Finset.Ico 0 3).filter (fun u => (fun _ : Fin 1 => 0) 0 ≤ u ∧
    curT (fun _ : Fin 1 => 0) (fun _ => 1) 2 Bt2 0 u = 1)).card ≤ Bt2 (1 - 1) :=
  card_dwell_le (ι := Fin 1) (E := fun _ => 0) (thr0 := fun _ => 1) hB2 0 le_rfl 0 3

/-- **Positive control for `sum_weight_le`** (unit weights, threshold `i0 = 1`, `W = 1`) on the same copy:
the left side is `3` (three alive units), the bound `Bt 0·1 + 3·1 = 5`. -/
example : ∑ u ∈ (Finset.Ico 0 3).filter (fun u => (fun _ : Fin 1 => 0) 0 ≤ u),
      (fun _ : ℕ => (1 : ℝ)) (curT (fun _ : Fin 1 => 0) (fun _ => 1) 2 Bt2 0 u) ≤
    ∑ i ∈ Finset.Icc 1 ((fun _ : Fin 1 => 1) 0), (Bt2 (i - 1) : ℝ) * (fun _ : ℕ => (1 : ℝ)) i +
      ((3 - 0 : ℕ) : ℝ) * 1 :=
  sum_weight_le (ι := Fin 1) (E := fun _ => 0) (thr0 := fun _ => 1) hB2 0 (fun _ => 1) (fun _ => by norm_num)
    le_rfl (fun _ _ => le_rfl) 0 3

/-- **Positive control for `sum_weight_le'`** with `K0 = Bt 0 = 2`. -/
example : ∑ u ∈ (Finset.Ico 0 3).filter (fun u => (fun _ : Fin 1 => 0) 0 ≤ u),
      (fun _ : ℕ => (1 : ℝ)) (curT (fun _ : Fin 1 => 0) (fun _ => 1) 2 Bt2 0 u) ≤
    (((fun _ : Fin 1 => 1) 0 + 1 - 1 : ℕ) : ℝ) * 2 + ((3 - 0 : ℕ) : ℝ) * 1 :=
  sum_weight_le' (ι := Fin 1) (E := fun _ => 0) (thr0 := fun _ => 1) hB2 0 (fun _ => 1) (fun _ => by norm_num)
    le_rfl (fun _ _ => le_rfl)
    (fun i _ => by
      have : Bt2 (i - 1) ≤ 2 := by unfold Bt2; split_ifs <;> norm_num
      have h' : ((Bt2 (i - 1) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast this
      simpa using h') 0 3

/-- **Negative control: `1 ≤ i` cannot be dropped.** A copy entering the coarsest thread 0 stays there forever, so
it spends all 3 units of `[0, 3)` in thread 0, more than `Bt (0 − 1) = Bt 0 = 2`. -/
theorem thread0_unbounded :
    ¬ (((Finset.Ico 0 3).filter (fun u => (fun _ : Fin 1 => 0) 0 ≤ u ∧
      curT (fun _ : Fin 1 => 0) (fun _ => 0) 2 Bt2 0 u = 0)).card ≤ Bt2 (0 - 1)) := by
  have hall : (Finset.Ico 0 3).filter (fun u => (fun _ : Fin 1 => 0) 0 ≤ u ∧
      curT (fun _ : Fin 1 => 0) (fun _ => 0) 2 Bt2 0 u = 0) = Finset.Ico 0 3 := by
    apply Finset.filter_true_of_mem
    intro u _
    exact ⟨Nat.zero_le u, Nat.le_zero.mp (curT_le_thr0 (E := fun _ : Fin 1 => 0) (thr0 := fun _ => 0) 0 u)⟩
  rw [hall]; simp [Bt2]

end Pool.P0159.Tests
