import Pool.P0047.IX

/-!
# Tests for the IX concentration lemma

* `ix_step_instance`: the one-step bound at `ℓ = 1`, `p = 1/2`, `γ = 1/4`.
* `ix_concentration_nonvacuous`: the hypotheses of `ix_concentration` are satisfiable by a machine with genuine
  randomness. Two arms are pulled uniformly at random, the state records the last pulled arm, and arm `0` has loss `1`
  on round `0`. The process `Z` is `0` before round `0`, and after it is the IX increment of the arm actually pulled
  (positive if arm `0` was pulled, negative otherwise).
-/

open Real Finset Pool.P0001 Pool.P0012 Pool.P0023

namespace Pool.P0047

lemma ix_step_instance : (1 / 2 : ℝ) * exp (2 * (1 / 4) * 1 / (1 / 2 + 1 / 4)) + (1 - 1 / 2) ≤
    exp (2 * (1 / 4) * 1) :=
  ix_step (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The uniform law on two arms. -/
noncomputable def coin : PMF (Fin 2) := PMF.ofFintype (fun _ => 2⁻¹) (by simp [ENNReal.mul_inv_cancel])

/-- Uniform pulls; the state is the last pulled arm. -/
noncomputable def lastArm : Machine 2 where
  State := Fin 2
  init := PMF.pure 0
  act _ _ := coin
  next _ _ a _ := PMF.pure a

/-- Arm `0` has loss `1` on round `0`, everything else is `0`. -/
def ℓ0 : LossSeq 2 := fun t i => decide (t = 0 ∧ i = 0)

/-- The state as an arm (definitional). -/
def toArm (s : lastArm.State) : Fin 2 := s

/-- `Z 0 = 0`; afterwards, the IX increment (for arm `0`, at round `0`) of the last pulled arm. -/
noncomputable def Zx (γ : ℝ) (t : ℕ) (s : lastArm.State) : ℝ :=
  if t = 0 then 0 else ixIncr lastArm ℓ0 γ 0 0 (toArm s) (toArm s)

lemma ixIncr_indep (γ : ℝ) (s s' : lastArm.State) (a : Fin 2) :
    ixIncr lastArm ℓ0 γ 0 0 s a = ixIncr lastArm ℓ0 γ 0 0 s' a := rfl

lemma next_eq (t : ℕ) (s s' : lastArm.State) (a : Fin 2) (b : Bool) (h : lastArm.next t s a b s' ≠ 0) :
    toArm s' = a := by
  change (PMF.pure a) (toArm s') ≠ 0 at h
  rw [PMF.pure_apply] at h
  by_contra hne; exact h (if_neg hne)

lemma ix_concentration_nonvacuous {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    probGe lastArm ℓ0 1 (Zx γ 1) (log (1 / δ)) ≤ δ := by
  refine ix_concentration lastArm ℓ0 hγ hδ 0 (Zx γ) ?_ ?_
  · intro s _; simp [Zx]
  · intro t ht s _ a s' _ hn
    have ht0 : t = 0 := by omega
    subst ht0
    have := next_eq 0 s s' a _ hn
    have h1 : Zx γ (0 + 1) s' = ixIncr lastArm ℓ0 γ 0 0 (toArm s') (toArm s') := by simp [Zx]
    have h2 : Zx γ 0 s = 0 := by simp [Zx]
    rw [h1, h2, zero_add, this]
    rfl

end Pool.P0047
