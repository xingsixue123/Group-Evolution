import Pool.P0114.Basic

/-!
# Tests for P0114

* `constArm n a`: the one-state machine that always pulls arm `a` (homogeneous).
* Positive control `whp_constArm`: `constArm n a` satisfies `WhpRegret … a (1/2) 0` (its realized loss is exactly
  the loss of arm `a`, so realized − `L_a ≤ 0`), for every horizon bound `H ≤ R`.
* `not_whp_capacity_lt`: the regime `R < H` (where a saturating counter undercounts) is excluded by the definition.
* Mixture identity, positive control `SubC_coin_ghost`: with the ghost recording the last coin, the identity gives
  `P(ghost = true at round 1) = γ`, the coin's bias.
* Negative control `not_whp_constArm`: the predicate is not trivially true. On two arms, the machine that always
  pulls arm `1` has realized loss `1` and `L_0 = 0` after one round of the sequence where only arm `1` loses, so
  `WhpRegret (constArm 2 1) 1 1 0 (1/2) (1/2)` fails (the event has probability `1`).
* `withLoss_counts`: on that sequence the counter of `withLoss` is exactly `1` after one round (the counter counts).
-/

open Pool.P0001 Pool.P0012 Pool.P0023 Pool.P0055 Finset Real
open scoped ENNReal

namespace Pool.P0114

/-- The one-state machine that always pulls arm `a`. -/
@[reducible] noncomputable def constArm (n : ℕ) (a : Fin n) : Machine n where
  State := Unit
  init := PMF.pure ()
  act _ _ := PMF.pure a
  next _ _ _ _ := PMF.pure ()

lemma constArm_isHomogeneous (n : ℕ) (a : Fin n) : (constArm n a).IsHomogeneous :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- On reachable states of `withLoss (constArm n a) R`, the counter is at most the loss of arm `a`. -/
lemma constArm_counter_le {n : ℕ} (a : Fin n) (R : ℕ) (ℓ : LossSeq n) :
    ∀ t (p : (withLoss (constArm n a) R).State), (withLoss (constArm n a) R).stateDist ℓ t p ≠ 0 →
      ((p.2.val : ℕ) : ℝ) ≤ cumLoss ℓ t a := by
  refine Pool.P0018.stateDist_support_of_invariant _ ℓ
    (fun t (p : (withLoss (constArm n a) R).State) => ((p.2.val : ℕ) : ℝ) ≤ cumLoss ℓ t a) ?_ ?_
  · intro p hp
    change ((PMF.pure ()).map fun s => (s, (0 : Fin (R + 1)))) p ≠ 0 at hp
    rw [PMF.pure_map, ← PMF.mem_support_iff, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    simp [cumLoss]
  · intro t p hp a' ha' p' hp'
    change PMF.pure a a' ≠ 0 at ha'
    rw [← PMF.mem_support_iff, PMF.support_pure, Set.mem_singleton_iff] at ha'
    subst ha'
    change ((PMF.pure ()).map fun s' => (s', bump R p.2 (ℓ t a'))) p' ≠ 0 at hp'
    rw [PMF.pure_map, ← PMF.mem_support_iff, PMF.support_pure, Set.mem_singleton_iff] at hp'
    subst hp'
    simp only [cumLoss_succ']
    unfold bump
    cases h : ℓ t a'
    · simpa using hp
    · simp only [ite_true, Bool.toNat_true, Nat.cast_one]
      have : ((min (p.2.val + 1) R : ℕ) : ℝ) ≤ p.2.val + 1 := by exact_mod_cast min_le_left _ _
      linarith

/-- **Positive control.** The constant machine satisfies the hypothesis for its own arm. -/
theorem whp_constArm (n : ℕ) (a : Fin n) (R H : ℕ) (hHR : H ≤ R) :
    WhpRegret (constArm n a) R H a (1 / 2) 0 := by
  refine ⟨hHR, fun ℓ m _ => ?_⟩
  unfold probGe
  refine le_of_eq (Finset.sum_eq_zero fun p _ => ?_)
  by_cases hp : (withLoss (constArm n a) R).stateDist ℓ m p = 0
  · simp [hp]
  · have := constArm_counter_le a R ℓ m p hp
    have hn : ¬ (1 / 2 : ℝ) ≤ ((p.2.val : ℕ) : ℝ) - cumLoss ℓ m a := by linarith
    simp only [hn, ite_false, mul_zero]

/-- The loss sequence on two arms in which only arm `1` loses. -/
def ell1 : LossSeq 2 := fun _ j => decide (j = 1)

lemma withLoss_stateDist_one :
    (withLoss (constArm 2 1) 1).stateDist ell1 1 = PMF.pure ((), (1 : Fin 2)) := by
  simp only [Machine.stateDist, withLoss, constArm, PMF.pure_map, PMF.pure_bind]
  rfl

/-- The counter counts: after one round on `ell1`, it is `1`. -/
lemma withLoss_counts :
    (withLoss (constArm 2 1) 1).stateDist ell1 1 ((), (1 : Fin 2)) = 1 := by
  rw [withLoss_stateDist_one]; simp

/-- **Negative control.** The machine that always pulls the losing arm violates the hypothesis. -/
theorem not_whp_constArm : ¬ WhpRegret (constArm 2 1) 1 1 0 (1 / 2) (1 / 2) := by
  intro h
  have h1 := h.2 ell1 1 le_rfl
  unfold probGe at h1
  rw [withLoss_stateDist_one] at h1
  rw [Finset.sum_eq_single ((), (1 : Fin 2)) (fun b _ hb => by simp [PMF.pure_apply, hb]) (by simp)] at h1
  have hc : cumLoss ell1 1 (0 : Fin 2) = 0 := by simp [cumLoss, ell1]
  simp only [PMF.pure_apply, ite_true, ENNReal.toReal_one, one_mul, hc] at h1
  norm_num at h1

/-- **Degenerate regime excluded.** With capacity below the horizon the predicate is false by definition (so the
saturated-counter vacuity of revision 1 cannot occur): `WhpRegret M 0 1 i B δ` never holds. -/
theorem not_whp_capacity_lt {n : ℕ} (M : Machine n) (i : Fin n) (B δ : ℝ) : ¬ WhpRegret M 0 1 i B δ :=
  fun h => absurd h.1 (by norm_num)

/-- **The counter is the realized loss**: on `ell1`, `constArm 2 1` has expected counter `1` after one round, equal to
its expected loss (`expect_withLoss_counter` with `m = 1 ≤ R = 1`). -/
example : Pool.P0012.expect (withLoss (constArm 2 1) 1) ell1 1 (fun p => ((p.2 : ℕ) : ℝ)) =
    ∑ t ∈ Finset.range 1, (constArm 2 1).expLoss ell1 t :=
  expect_withLoss_counter _ 1 ell1 1 le_rfl

/-- **Mixture identity, positive control.** The ghost records the last coin, so at round `1` it is `true` with
probability `γ`. -/
theorem SubC_coin_ghost {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ℓ : LossSeq 1) :
    (((SubC (constArm 1 0) γ h0 h1 Bool false (fun _ _ c => c)).stateDist ℓ 1 : PMF (Unit × Bool))
      ((), true)).toReal = γ := by
  rw [stateDist_SubC_toReal, sum_fin_succ_bool, Fintype.sum_unique]
  simp [wt, gpath, runF, step0, Fin.snoc, P0055.ext]

end Pool.P0114
