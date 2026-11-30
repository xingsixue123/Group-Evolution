-- evidence: other Ev.wP_ge_horizon
import Pool.P0250.WalkParam

open Pool.P0250

/-- With at least two threads, `0 ≤ A`, `0 ≤ B`, positive epochs and `Bt 1 ≤ Bt 0`, the uniform margin budget
`wP` (which `ΛP` adds to EVERY thread's margin, its thread argument being unused) is at least `B·√(Bt 0)`, i.e.
horizon-scale when the coarsest epoch `Bt 0` is of order `T`. -/
theorem Ev.wP_ge_horizon {A B : ℝ} {Bt : ℕ → ℕ} {D : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hpos : ∀ j, 0 < Bt j)
    (h10 : Bt 1 ≤ Bt 0) (hD : 2 ≤ D) : B * Real.sqrt (Bt 0 : ℝ) ≤ wP A B Bt D := by
  unfold wP
  have hb0 : (0 : ℝ) < Bt 0 := by exact_mod_cast hpos 0
  have hb1 : (0 : ℝ) < Bt 1 := by exact_mod_cast hpos 1
  have h1mem : 1 ∈ Finset.Ico 1 D := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  have hsum : (Bt (1 - 1) : ℝ) * aaP A B Bt 1 ≤ ∑ j ∈ Finset.Ico 1 D, (Bt (j - 1) : ℝ) * aaP A B Bt j :=
    Finset.single_le_sum (f := fun j => (Bt (j - 1) : ℝ) * aaP A B Bt j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (aaP_nonneg hA hB j)) h1mem
  have hcc : 0 ≤ ccP A B Bt D := ccP_nonneg hA hB
  have hkey : B * Real.sqrt (Bt 0 : ℝ) ≤ (Bt 0 : ℝ) * aaP A B Bt 1 := by
    unfold aaP
    have hs1 : 0 < Real.sqrt (Bt 1 : ℝ) := Real.sqrt_pos.2 hb1
    have hs10 : Real.sqrt (Bt 1 : ℝ) ≤ Real.sqrt (Bt 0 : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast h10)
    have hs0 : Real.sqrt (Bt 0 : ℝ) * Real.sqrt (Bt 0 : ℝ) = Bt 0 := Real.mul_self_sqrt hb0.le
    have ha : 0 ≤ (Bt 0 : ℝ) * (A / Bt 1) := mul_nonneg hb0.le (div_nonneg hA hb1.le)
    have hbb : B * Real.sqrt (Bt 0 : ℝ) ≤ (Bt 0 : ℝ) * (B / Real.sqrt (Bt 1 : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hs1]
      have := mul_le_mul_of_nonneg_left hs10 (mul_nonneg hB (Real.sqrt_nonneg (Bt 0 : ℝ)))
      nlinarith
    nlinarith
  simp only [Nat.sub_self] at hsum
  linarith
