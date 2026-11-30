import Pool.P0097.SlotConc

/-! Tests for `Pool.P0097`. -/

open Real Finset

namespace Pool.P0097.Tests

/-- A fair `±1` coin: the per-round increment has mean `0`, second moment `1`. -/
noncomputable def pm : (u : ℕ) → (Fin u → Bool) → Bool → ℝ := fun _ _ y => if y then 1 else -1

theorem pm_mean (u : ℕ) (p : Fin u → Bool) : ∑ y : Bool, (1 / 2 : ℝ) * pm u p y = 0 := by
  simp [pm, Fintype.sum_bool]

/-- Non-vacuity: `tail_abs_adSum` applies to a fair `±1` random walk of length `4`, at deviation `x = 4`
(`x ≤ 2V/c = 8`): `P(|S₄| ≥ 4) ≤ 2 e^{−1}`. -/
example : ∑ ω : Fin 4 → Bool, Pool.P0070.wR (fun _ => (1 / 2 : ℝ)) ω *
    (if (4 : ℝ) ≤ |adSum pm 4 ω| then 1 else 0) ≤ 2 * exp (-((4 : ℝ) ^ 2 / (4 * 4))) :=
  tail_abs_adSum (c := 1) (V := 4) (x := 4) (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (by simp)
    pm (fun _ => 1) (by norm_num) (by norm_num) pm_mean
    (fun u p => by simp [pm])
    (fun u p y => by unfold pm; split_ifs <;> simp) 4 (by simp) (by norm_num) (by norm_num)

/-- **Negative control:** the mean hypothesis cannot be dropped. With the constant increment `1` (mean `1`), the sum
after `4` rounds is `4` surely, so `P(adSum ≥ 4) = 1`, which exceeds the bound `exp(−4²/(4·4)) = e^{−1}` that
`tail_adSum` would give. -/
example : (1 : ℝ) = ∑ ω : Fin 4 → Bool, Pool.P0070.wR (fun _ => (1 / 2 : ℝ)) ω *
    (if (4 : ℝ) ≤ adSum (fun _ _ _ => (1 : ℝ)) 4 ω then 1 else 0) ∧ exp (-((4 : ℝ) ^ 2 / (4 * 4))) < 1 := by
  constructor
  · have h : ∀ ω : Fin 4 → Bool, adSum (fun _ _ _ => (1 : ℝ)) 4 ω = 4 := by
      intro ω; simp [adSum]; norm_num
    simp only [h, le_refl, if_true, mul_one]
    rw [sum_wR (fun _ => (1 / 2 : ℝ)) (by simp) 4]
  · rw [exp_lt_one_iff]; norm_num

/-- `covered_of_close` with identical data and `w = 0` recovers the original cover. -/
example {ι : Type} [LinearOrder ι] (E : ι → ℕ) (C : ι → ℕ → ℝ) (t : ℕ) (θ : ℝ)
    (F : Finset ι) (j : ι) (len : ℕ) (h : Pool.P0030.Covered E C t θ F j len) :
    Pool.P0030.Covered E C t (θ + (len + 1) * 0) F j len :=
  covered_of_close E t le_rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) h

/-- The plain and copy-last orders satisfy `GoodOrd`. -/
example : GoodOrd (Pool.P0088.ordPlain (ι := Fin 3)) := goodOrd_plain
example : GoodOrd (Pool.P0088.ordLast (2 : Fin 3)) := goodOrd_last 2

end Pool.P0097.Tests
