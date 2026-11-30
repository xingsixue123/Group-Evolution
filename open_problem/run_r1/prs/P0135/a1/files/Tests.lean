import Pool.P0135.WalkB

/-!
# Tests for P0135

Two levels, `B 0 = 4`, `B 1 = 2`, `T = 8`.
* `tI`: the copy entering level 0 at 0 is (b′)-ended at round 3 (thread 0); the copy entering level 0 at 4 is
  covered at 8; everything else is bad. `gI`: the finest continuous copy entering at round 3 is covered at 4.
  `hyp_I`: `HypB` holds, so `theWalkB_spec` applies (`spec_I`, `count_I`).
* Negative control `not_hyp_thread`: a (b′)-end claiming thread `1` for a level-0 copy violates `HypB` (the thread
  of a copy can only become coarser, `j ≤ r`).
* Negative control `not_hyp_cross`: a free covered copy at round 1 ending at 6 crosses the level-0 boundary 4
  without ending at a multiple of 4, which `HypB`'s `falign` forbids.
-/

namespace Pool.P0135.Tests

open Pool.P0135

def BI : ℕ → ℕ := fun r => if r = 0 then 4 else 2

def tI : ℕ → ℕ → Out := fun τ r =>
  if τ = 0 ∧ r = 0 then .bev 3 0 else if τ = 4 ∧ r = 0 then .cov 8 else .bad

def gI : ℕ → Out := fun u => if u = 3 then .cov 4 else .bad

theorem hyp_I : HypB 2 8 BI tI gI where
  pos := by intro r; unfold BI; split_ifs <;> norm_num
  dvd := by intro r hr; have : r = 0 := by omega
            subst this; decide
  hR := by norm_num
  hT := by decide
  lb := by
    intro τ r e _ _ _ he
    unfold tI at he; split_ifs at he with h1 h2
    all_goals first | (simp at he; done) | (simp only [Out.cov.injEq] at he; obtain ⟨rfl, rfl⟩ := h2; subst he; decide)
  ub := by
    intro τ r e _ _ _ he
    unfold tI at he; split_ifs at he with h1 h2
    all_goals first | (simp at he; done) | (simp only [Out.cov.injEq] at he; omega)
  edvd := by
    intro τ r e _ _ _ he
    unfold tI at he; split_ifs at he with h1 h2
    all_goals first | (simp at he; done) | (simp only [Out.cov.injEq] at he; obtain ⟨rfl, rfl⟩ := h2; subst he; decide)
  align := by
    intro τ r e _ _ _ he j m hj
    unfold tI at he; split_ifs at he with h1 h2
    all_goals first | (simp at he; done) | (simp only [Out.cov.injEq] at he; omega)
  blt := by
    intro τ r e j _ _ _ he
    unfold tI at he; split_ifs at he with h1 h2
    all_goals first | (simp at he; done) | (simp only [Out.bev.injEq] at he; omega)
  bnc := by
    intro τ r e j _ _ _ he i m hi
    unfold tI at he; split_ifs at he with h1 h2
    all_goals first | (simp at he; done) | (simp only [Out.bev.injEq] at he; omega)
  flt := by
    intro u e _ he
    unfold gI at he; split_ifs at he with h1
    all_goals first | (simp at he; done) | (simp only [Out.cov.injEq] at he; subst h1; subst he; decide)
  falign := by
    intro u e _ he j m hm h1 h2
    unfold gI at he; split_ifs at he with h0
    all_goals first | (simp at he; done) | (simp only [Out.cov.injEq] at he; omega)
  fblt := by
    intro u e j _ he
    unfold gI at he; split_ifs at he
    all_goals first | (simp at he; done) | (simp at he)
  fbnc := by
    intro u e j _ he
    unfold gI at he; split_ifs at he
    all_goals first | (simp at he; done) | (simp at he)

/-- The count at level 1 for this instance. -/
theorem count_I :
    (((theWalkB 2 8 BI tI gI).filter fun x => counted x && decide (len x < BI 1)).map len).sum ≤
      BI 1 * (nBadB 8 BI tI 1 + (theWalkB 2 8 BI tI gI).countP (bevLe 1)) :=
  (theWalkB_spec hyp_I).2.2.2 1 (by norm_num)

/-- Negative control: a level-0 copy cannot be (b′)-ended in the finer thread 1. -/
theorem not_hyp_thread :
    ¬ HypB 2 8 BI (fun τ r => if τ = 0 ∧ r = 0 then Out.bev 3 1 else .bad) (fun _ => .bad) := by
  intro h
  have := (h.blt 0 0 3 1 (dvd_zero _) (by norm_num) (by norm_num) (by simp)).2.2
  omega

/-- Negative control: a free covered copy crossing a level-0 boundary must end on the level-0 grid. -/
theorem not_hyp_cross :
    ¬ HypB 2 8 BI (fun _ _ => .bad) (fun u => if u = 1 then Out.cov 6 else .bad) := by
  intro h
  have := h.falign 1 6 (by norm_num) (by simp) 0 4 (by decide) (by norm_num) (by norm_num)
  revert this; decide

end Pool.P0135.Tests
