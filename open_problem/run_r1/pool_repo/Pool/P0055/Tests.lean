import Pool.P0055.Subsample

/-!
# Tests for subsampled play

* `Sub_isHomogeneous`, `Sub_memBits`: the subsampled machine is homogeneous and uses exactly `A`'s memory.
* `cnt_all_true`: with all flags set, `cnt f T = T` (no off-by-one in the counter).
* `regret_Sub_const`: non-vacuity. For the one-state constant machine (homogeneous, regret ≤ m on length-`m`
  sequences), the hypotheses of `regret_Sub_le` hold. The theorem then gives `regret ≤ (1/γ)·E[#learning rounds] = T`.
-/

open Pool.P0001 Finset

namespace Pool.P0055

variable {n : ℕ}

lemma Sub_isHomogeneous (A : Machine n) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : (Sub A γ h0 h1).IsHomogeneous :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

lemma Sub_memBits (A : Machine n) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : (Sub A γ h0 h1).memBits = A.memBits := rfl

lemma cnt_all_true (T : ℕ) : cnt (fun _ => true) T = T := by
  induction T with
  | zero => rfl
  | succ T ih => simp [cnt, ih]

/-- The one-state machine that always pulls arm `0`. -/
noncomputable def constM (n : ℕ) [NeZero n] : Machine n where
  State := Unit
  init := PMF.pure ()
  act _ _ := PMF.pure 0
  next _ _ _ _ := PMF.pure ()

lemma constM_isHomogeneous (n : ℕ) [NeZero n] : (constM n).IsHomogeneous :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

lemma regret_Sub_const [NeZero n] (ℓ : LossSeq n) (T : ℕ) {γ : ℝ} (hγ : 0 < γ) (h1 : γ ≤ 1) :
    regret (Sub (constM n) γ hγ.le h1) ℓ T ≤ T := by
  have h := regret_Sub_le (constM n) (constM_isHomogeneous n) hγ h1 ℓ T (fun m => (m : ℝ))
    (fun ℓ' m _ => regret_le (constM n) ℓ' m)
  rw [sum_wt_cnt] at h
  calc regret (Sub (constM n) γ hγ.le h1) ℓ T ≤ 1 / γ * (γ * T) := h
    _ = T := by field_simp

end Pool.P0055
