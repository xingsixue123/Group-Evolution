import Pool.P0097.SlotConc

/-! Tests for `Pool.P0097`. -/

open Real Finset

namespace Pool.P0097.Tests

/-- A fair `±1` coin: the per-round increment has mean `0`, second moment `1`. -/
noncomputable def pm : (u : ℕ) → (Fin u → Bool) → Bool → ℝ := fun _ _ y => if y then 1 else -1

theorem pm_mean (u : ℕ) (p : Fin u → Bool) : ∑ y : Bool, (1 / 2 : ℝ) * pm u p y = 0 := by
  simp [pm, Fintype.sum_bool]

/-- Non-vacuity: `tail_abs_adSum_all` applies to a fair `±1` random walk of length `4`, at deviation `x = 4`:
`P(|S₄| ≥ 4) ≤ 2 exp(−min(4²/(4·4), 4/2))`. -/
example : ∑ ω : Fin 4 → Bool, Pool.P0070.wR (fun _ => (1 / 2 : ℝ)) ω *
    (if (4 : ℝ) ≤ |adSum pm 4 ω| then 1 else 0) ≤ 2 * exp (-(min ((4 : ℝ) ^ 2 / (4 * 4)) (4 / (2 * 1)))) :=
  tail_abs_adSum_all (c := 1) (V := 4) (x := 4) (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (by simp)
    pm (fun _ => 1) (by norm_num) (by norm_num) pm_mean
    (fun u p => by simp [pm])
    (fun u p y => by unfold pm; split_ifs <;> simp) 4 (by simp) (by norm_num)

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

/-! ### `trueOn` / `Ctrue` on a concrete process: two copies of arm `0` and `1`, both entering at epoch `0`. -/

/-- The epoch-`0` start pool has both copies as members. -/
theorem members_start0 (S : ℕ) (ℓ : ℕ → Fin 2 → ℝ) (y : ℕ → ℕ) :
    Pool.P0088.members (Pool.P0088.startOf (fun _ : Fin 2 => 0) (fun _ => true)
      (Pool.P0088.runO (fun _ : Fin 2 => 0) 0 2 1 (fun c => c) ℓ 3 S (fun _ => 0) Pool.P0088.ordPlain
        (fun _ => true) (fun _ _ _ _ => false) y 0) 0) = Finset.univ := by
  classical
  ext x
  simp only [Finset.mem_univ, iff_true]
  unfold Pool.P0088.members
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, 0, ?_⟩
  simp [Pool.P0088.startOf, Pool.P0088.runO, Pool.P0052.newAt]

/-- **Positive control:** with `S = 2` slots the pool fits, and `trueOn` over epoch `0` is the copy's true loss over
the epoch's `B = 3` rounds. -/
example (ℓ : ℕ → Fin 2 → ℝ) (y : ℕ → ℕ) (x : Fin 2) :
    trueOn (fun _ : Fin 2 => 0) 0 2 1 (fun c => c) ℓ 3 2 (fun _ => 0) Pool.P0088.ordPlain (fun _ => true)
      (fun _ _ _ _ => false) y x 0 1 = ∑ r ∈ range 3, ℓ (0 * 3 + r) x := by
  rw [trueOn_eq_of_present _ _ _ _ _ _ _ _ _ _ _ _ goodOrd_plain y x 0 1]
  · simp
  · intro a ha
    have : a = 0 := by simp at ha; omega
    subst this
    rw [members_start0]
    exact ⟨Finset.mem_univ x, by simp⟩

/-- **Negative control:** with `S = 1` slot the epoch-`0` pool overflows, nothing is observed, and `trueOn` is `0`
whatever the true losses. So `Ctrue` is the true loss only on slot-occupied epochs. -/
example (ℓ : ℕ → Fin 2 → ℝ) (y : ℕ → ℕ) (x : Fin 2) :
    trueOn (fun _ : Fin 2 => 0) 0 2 1 (fun c => c) ℓ 3 1 (fun _ => 0) Pool.P0088.ordPlain (fun _ => true)
      (fun _ _ _ _ => false) y x 0 1 = 0 := by
  apply trueOn_eq_zero_of_overflow
  intro a ha
  have : a = 0 := by simp at ha; omega
  subst this
  rw [members_start0]
  simp

/-- `tail_err` instantiated on the concrete process (`S = 2` slots, `B = 3`, one epoch, window `[0, 1)`). -/
example (ℓ : ℕ → Fin 2 → ℝ) (hℓ : ∀ u i, 0 ≤ ℓ u i ∧ ℓ u i ≤ 1) (x : Fin 2) (z : ℝ) (hz : 0 ≤ z) :
    ∑ ω : Fin (1 * 3) → Fin 2, Pool.P0070.wR (fun _ => (1 : ℝ) / 2) ω *
        (if z ≤ |errE (fun _ : Fin 2 => 0) 0 2 1 (fun c => c) ℓ 3 2 (fun _ => 0) Pool.P0088.ordPlain
          (fun _ => true) (fun _ _ _ _ => false) ω x 0 1| then 1 else 0) ≤
      2 * Real.exp (-(min (z ^ 2 / (4 * ((2 : ℕ) * (((1 - 0) * 3 : ℕ) : ℝ)))) (z / (2 * (2 : ℕ))))) :=
  tail_err _ _ _ _ _ _ _ _ _ _ _ _ goodOrd_plain hℓ (by norm_num) (by norm_num) x 0 1 1 (by norm_num) le_rfl z hz

end Pool.P0097.Tests
