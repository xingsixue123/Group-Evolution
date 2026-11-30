import Pool.P0135.WalkB

/-!
# Tests for P0135

Two levels, `B 0 = 4`, `B 1 = 2`, `T = 8`.
* `tJ`: the copy entering level 0 at 0 is (b′)-ended at round 3 (thread 0); the copy entering level 1 at 2 is
  covered at 4 (so the level-1 epoch `[2, 4)` does NOT start bad); everything else is bad. `gI`: the finest
  continuous copy entering at round 3 is covered at 4. `hyp_J`: `HypB` holds, so `theWalkB_spec` applies (`count_J`).
* Negative control `not_hyp_thread`: a (b′)-end claiming thread `1` for a level-0 copy violates `HypB` (the thread
  of a copy can only become coarser, `j ≤ r`).
* Negative control `not_hyp_cross`: a free covered copy at round 1 ending at 6 crosses the level-0 boundary 4
  without ending at a multiple of 4, which `HypB`'s `falign` forbids.
* `wit_needed`: a short counted record whose level-1 epoch does not start bad, witnessed only by a (b′)-end.
-/

namespace Pool.P0135.Tests

open Pool.P0135

def BI : ℕ → ℕ := fun r => if r = 0 then 4 else 2

def gI : ℕ → Out := fun u => if u = 3 then .cov 4 else .bad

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
  have := h.falign 1 6 (by norm_num) (by simp) 0 4 (by norm_num) (by decide) (by norm_num) (by norm_num)
  revert this; decide

/-! ### The (b′)-witness is needed

`tJ`: the level-0 copy at 0 is (b′)-ended at round 3 (thread 0); the level-1 copy at 2 is **covered** at 4, so the
level-1 epoch `[2, 4)` does not start bad; the finest continuous copy at 3 is covered at 4. The walk reaches the
free point 3 (after the (b′)-end) and its record `[3, 4)` is shorter than `B 1 = 2`. `wit_needed` shows, with the
PR's own lemmas `inv_gbev` and `short_fcov`, that this short record has a witness at level 1 although its level-1
epoch does not start bad: the witness is the (b′)-end at 3. -/

def tJ : ℕ → ℕ → Out := fun τ r =>
  if τ = 0 ∧ r = 0 then .bev 3 0 else if τ = 2 ∧ r = 1 then .cov 4 else .bad

theorem hyp_J : HypB 2 8 BI tJ gI where
  pos := by intro r; unfold BI; split_ifs <;> norm_num
  dvd := by intro r hr; have : r = 0 := by omega
            subst this; decide
  hR := by norm_num
  hT := by decide
  lb := by
    intro τ r e _ _ _ he
    unfold tJ at he; split_ifs at he with h1 h2
    all_goals first | (simp at he; done) | (simp only [Out.cov.injEq] at he; obtain ⟨rfl, rfl⟩ := h2; subst he; decide)
  ub := by
    intro τ r e _ _ _ he
    unfold tJ at he; split_ifs at he with h1 h2
    all_goals first | (simp at he; done) | (simp only [Out.cov.injEq] at he; omega)
  edvd := by
    intro τ r e _ _ _ he
    unfold tJ at he; split_ifs at he with h1 h2
    all_goals first | (simp at he; done) | (simp only [Out.cov.injEq] at he; obtain ⟨rfl, rfl⟩ := h2; subst he; decide)
  align := by
    intro τ r e _ _ _ he j m hj
    unfold tJ at he; split_ifs at he with h1 h2
    all_goals first | (simp at he; done) | (simp only [Out.cov.injEq] at he; obtain ⟨rfl, rfl⟩ := h2; subst he
                                            intro hm h3 h4
                                            have : j = 0 := by omega
                                            subst this
                                            simp only [BI, if_true] at hm
                                            omega)
  blt := by
    intro τ r e j _ _ _ he
    unfold tJ at he; split_ifs at he with h1 h2
    all_goals first | (simp at he; done) | (simp only [Out.bev.injEq] at he; omega)
  bnc := by
    intro τ r e j _ _ _ he i m hi
    unfold tJ at he; split_ifs at he with h1 h2
    all_goals first | (simp at he; done) | (simp only [Out.bev.injEq] at he; omega)
  flt := by
    intro u e _ he
    unfold gI at he; split_ifs at he with h1
    all_goals first | (simp at he; done) | (simp only [Out.cov.injEq] at he; subst h1; subst he; decide)
  falign := by
    intro u e _ he j m _ hm h1 h2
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
theorem count_J :
    (((theWalkB 2 8 BI tJ gI).filter fun x => counted x && decide (len x < BI 1)).map len).sum ≤
      BI 1 * (nBadB 8 BI tJ 1 + (theWalkB 2 8 BI tJ gI).countP (bevLe 1)) :=
  (theWalkB_spec hyp_J).2.2.2 1 (by norm_num)

theorem est_one_three : Pool.P0057.est BI 1 3 = 2 := by decide

/-- The short free record `[3, 4)` gets a level-1 witness, and its level-1 epoch `[2, 4)` does NOT start bad:
only the (b′)-end at 3 can witness it. -/
theorem wit_needed :
    Wit tJ BI (fun p j => (fun _ _ => False) p j ∨ (p = 3 ∧ j = 0)) 1 3 ∧
      tJ (Pool.P0057.est BI 1 3) 1 ≠ .bad := by
  have h0 : InvB 2 8 BI tJ (fun _ _ => False) (.grid 0 0) :=
    ⟨by norm_num, dvd_zero _, by norm_num, fun j hj => absurd hj (by omega)⟩
  have h1 := inv_gbev hyp_J h0 (by norm_num) (show tJ 0 0 = .bev 3 0 by simp [tJ])
  have hn : next 2 BI 3 = .free 3 := by simp [next, BI]
  rw [hn] at h1
  refine ⟨(short_fcov hyp_J h1 (by norm_num) (show gI 3 = .cov 4 by simp [gI]) (j := 1) (by norm_num)
    (by simp [BI])).1, ?_⟩
  rw [est_one_three]; simp [tJ]

end Pool.P0135.Tests
