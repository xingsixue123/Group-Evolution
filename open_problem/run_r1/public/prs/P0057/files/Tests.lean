import Pool.P0057.Walk

/-!
# Tests for the inheritance walk

* `hyp_example`: an instance of `Hyp` with two levels (`B 0 = 4`, `B 1 = 2`, `T = 8`) in which the copy
  entering level 1 at time 2 is covered at time 8. Its interval `[2, 8)` crosses the level-0 boundary 4
  (allowed by `align` because `4 ∣ 8`).
* `example_bound`: the conclusions of `theWalk_spec` hold for it, so they are not vacuous on crossing
  instances.
* `not_hyp_bad_align` (negative control): if instead the cover time is 6 (not a multiple of 4), `align`
  fails, so `Hyp` does not hold.
-/

namespace Pool.P0057.Tests

open Pool.P0057

def Bex : ℕ → ℕ := fun r => if r = 0 then 4 else 2

def tex : ℕ → ℕ → Option ℕ := fun τ r =>
  if τ = 0 ∧ r = 1 then some 2 else if τ = 2 ∧ r = 1 then some 8 else none

def tbad : ℕ → ℕ → Option ℕ := fun τ r =>
  if τ = 0 ∧ r = 1 then some 2 else if τ = 2 ∧ r = 1 then some 6 else none

lemma hyp_example : Hyp 2 8 Bex tex where
  pos r := by unfold Bex; split_ifs <;> norm_num
  dvd r hr := by
    have : r = 0 := by omega
    subst this; decide
  hR := by norm_num
  hT := by decide
  lb τ r e _ _ hr he := by
    unfold tex at he; unfold Bex
    split_ifs at he with h1 h2 <;> simp_all <;> omega
  ub τ r e _ _ hr he := by
    unfold tex at he
    split_ifs at he with h1 h2 <;> simp_all <;> omega
  edvd τ r e _ _ hr he := by
    unfold tex at he; unfold Bex
    split_ifs at he with h1 h2 <;> simp_all <;> subst_vars <;> decide
  align τ r e _ _ hr he j m hj hm h1 h2 := by
    unfold tex at he; unfold Bex at hm ⊢
    split_ifs at he with g1 g2
    · obtain ⟨rfl, rfl⟩ := g1
      simp only [Option.some.injEq] at he
      subst he
      have : j = 0 := by omega
      subst this
      simp only [if_true] at hm ⊢
      omega
    · obtain ⟨rfl, rfl⟩ := g2
      simp only [Option.some.injEq] at he
      subst he
      have : j = 0 := by omega
      subst this
      decide

/-- The crossing record: level-1 copy at time 2 covered at time 8, across the level-0 boundary 4. -/
example : tex 2 1 = some 8 ∧ Bex 1 ∣ 2 ∧ ¬ Bex 0 ∣ 2 ∧ 2 < 4 ∧ 4 < 8 := by decide

lemma example_bound :
    ((theWalk 2 8 Bex tex).map len).sum = 8 ∧
      ∀ j < 2, (((theWalk 2 8 Bex tex).filter fun x => decide (len x < Bex j)).map len).sum ≤
        Bex j * nBad 8 Bex tex j :=
  ⟨(theWalk_spec hyp_example).2.2.1, (theWalk_spec hyp_example).2.2.2⟩

lemma not_hyp_bad_align : ¬ Hyp 2 8 Bex tbad := by
  intro h
  have := h.align 2 1 6 (by decide) (by norm_num) (by norm_num) (by decide) 0 4 (by norm_num)
    (by decide) (by norm_num) (by norm_num)
  revert this; decide

end Pool.P0057.Tests
