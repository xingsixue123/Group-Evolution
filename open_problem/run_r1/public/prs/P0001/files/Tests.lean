import Pool.P0001.Targets

/-!
# Tests for the model of `Pool.P0001.Model` and the targets of `Pool.P0001.Targets`

Positive and negative controls: a machine ignoring feedback (regret `T`), a machine using the
feedback (regret `1`), a randomized arm choice (regret `T / 2`), randomized transitions, the clock
embedding, and families that do / do not satisfy the target predicates.
-/

open scoped ENNReal

namespace Pool.P0001

/-! ### A one-state machine that always pulls arm `a` (ignores feedback) -/

noncomputable def constMachine {n : ℕ} (a : Fin n) : Machine n where
  State := Unit
  init := PMF.pure ()
  act _ _ := PMF.pure a
  next _ _ _ _ := PMF.pure ()

lemma constMachine_armDist {n : ℕ} (a : Fin n) (ℓ : LossSeq n) (t : ℕ) :
    (constMachine a).armDist ℓ t = PMF.pure a := by
  simp [Machine.armDist, constMachine]

lemma expLoss_pure {n : ℕ} (M : Machine n) (ℓ : LossSeq n) (t : ℕ) (a : Fin n)
    (h : M.armDist ℓ t = PMF.pure a) : M.expLoss ℓ t = ((ℓ t a).toNat : ℝ) := by
  rw [Machine.expLoss, h, Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · simp

lemma constMachine_expLoss {n : ℕ} (a : Fin n) (ℓ : LossSeq n) (t : ℕ) :
    (constMachine a).expLoss ℓ t = ((ℓ t a).toNat : ℝ) :=
  expLoss_pure _ _ _ _ (constMachine_armDist a ℓ t)

lemma constMachine_regret {n : ℕ} (a : Fin n) (ℓ : LossSeq n) (T : ℕ) :
    regret (constMachine a) ℓ T = cumLoss ℓ T a - bestLoss ℓ T := by
  simp [regret, cumLoss, constMachine_expLoss]

lemma constMachine_memBits {n : ℕ} (a : Fin n) : (constMachine a).memBits = 0 := by
  have : Fintype.card (constMachine a).State = 1 := Fintype.card_eq_one_iff.2 ⟨(), fun _ => rfl⟩
  rw [Machine.memBits, this]
  simp

example {n : ℕ} (a : Fin n) : (constMachine a).IsHomogeneous := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-! ### Two arms, arm `0` always has loss `1`, arm `1` never -/

def ℓbad0 : LossSeq 2 := fun _ i => decide (i = 0)

lemma cumLoss_ℓbad0_one (T : ℕ) : cumLoss ℓbad0 T 1 = 0 := by simp [cumLoss, ℓbad0]
lemma cumLoss_ℓbad0_zero (T : ℕ) : cumLoss ℓbad0 T 0 = T := by simp [cumLoss, ℓbad0]

lemma bestLoss_ℓbad0 (T : ℕ) : bestLoss ℓbad0 T = 0 :=
  le_antisymm ((bestLoss_le_cumLoss ℓbad0 T 1).trans (cumLoss_ℓbad0_one T).le)
    (bestLoss_nonneg _ _)

/-- Negative control: the machine that ignores feedback and stays on arm `0` has regret `T`. -/
example (T : ℕ) : regret (constMachine 0) ℓbad0 T = T := by
  rw [constMachine_regret, cumLoss_ℓbad0_zero, bestLoss_ℓbad0, sub_zero]

/-- The best constant machine has regret `0`. -/
example (T : ℕ) : regret (constMachine 1) ℓbad0 T = 0 := by
  rw [constMachine_regret, cumLoss_ℓbad0_one, bestLoss_ℓbad0, sub_zero]

/-! ### A two-state machine that uses the feedback: switch arm after a loss -/

noncomputable def switchMachine : Machine 2 where
  State := Fin 2
  init := PMF.pure 0
  act _ s := PMF.pure s
  next _ _ a b := PMF.pure (if b then 1 - a else a)

lemma switchMachine_stateDist (t : ℕ) :
    switchMachine.stateDist ℓbad0 t = (PMF.pure (if t = 0 then 0 else 1) : PMF (Fin 2)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Machine.stateDist, ih]
    simp only [switchMachine, PMF.pure_bind]
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp [ℓbad0]
    · simp [ℓbad0, h.ne']

lemma switchMachine_expLoss (t : ℕ) :
    switchMachine.expLoss ℓbad0 t = if t = 0 then 1 else 0 := by
  rw [expLoss_pure switchMachine ℓbad0 t (if t = 0 then 0 else 1)]
  · split_ifs <;> simp [ℓbad0]
  · rw [Machine.armDist, switchMachine_stateDist]
    simp [switchMachine]

/-- Positive control: feedback is routed to the transition; the switching machine has regret `1`
(one loss at round `0`, then it stays on arm `1`). -/
example (T : ℕ) (hT : 1 ≤ T) : regret switchMachine ℓbad0 T = 1 := by
  rw [regret, bestLoss_ℓbad0, sub_zero]
  obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp [switchMachine_expLoss]

lemma switchMachine_memBits : switchMachine.memBits = 1 := by
  have : Fintype.card switchMachine.State = 2 := Fintype.card_fin 2
  rw [Machine.memBits, this]; simp

/-! ### A randomized machine: uniform arm every round -/

noncomputable def coin : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)

noncomputable def uniformMachine : Machine 2 where
  State := Unit
  init := PMF.pure ()
  act _ _ := coin
  next _ _ _ _ := PMF.pure ()

lemma uniformMachine_expLoss (t : ℕ) : uniformMachine.expLoss ℓbad0 t = 1 / 2 := by
  have : uniformMachine.armDist ℓbad0 t = coin := by
    simp [Machine.armDist, uniformMachine]
  rw [Machine.expLoss, this, Fin.sum_univ_two]
  simp [ℓbad0, coin]

example (T : ℕ) : regret uniformMachine ℓbad0 T = T / 2 := by
  simp [regret, bestLoss_ℓbad0, uniformMachine_expLoss]; ring

/-! ### Randomized transitions: after a loss, move to a uniformly random arm -/

noncomputable def lazySwitch : Machine 2 where
  State := Fin 2
  init := PMF.pure 0
  act _ s := PMF.pure s
  next _ _ a b := if b then coin else PMF.pure a

/-- After the loss at round `0` the state is uniform, so the expected loss at round `1` is `1/2`. -/
example : lazySwitch.expLoss ℓbad0 1 = 1 / 2 := by
  have h1 : lazySwitch.stateDist ℓbad0 1 = coin := by
    simp [Machine.stateDist, lazySwitch, ℓbad0]
  have h2 : lazySwitch.armDist ℓbad0 1 = coin := by
    rw [Machine.armDist, h1]
    exact PMF.bind_pure coin
  rw [Machine.expLoss, h2, Fin.sum_univ_two]
  simp [ℓbad0, coin]

/-! ### The clock embedding preserves regret and is homogeneous -/

example (T : ℕ) : regret (switchMachine.withClock T) ℓbad0 T = regret switchMachine ℓbad0 T :=
  regret_withClock _ _ _

example (T : ℕ) : (switchMachine.withClock T).memBits = 1 + Real.logb 2 (T + 1) := by
  rw [Machine.memBits_withClock, switchMachine_memBits]

/-! ### The target predicates are not vacuous -/

noncomputable def constFamily : Family := fun _ _ hn => constMachine ⟨0, hn⟩

/-- Positive control: a family exists with memory `0` bits and regret `≤ T`. -/
example : MemoryBound constFamily 0 0 := by
  intro n T hn _
  rw [constFamily, constMachine_memBits]; simp

example : RegretBound constFamily fun _ T => T := fun _ _ _ _ _ => regret_le _ _ _

/-- Negative control: the constant family does not have regret `≤ T / 2`. -/
example : ¬ RegretBound constFamily fun _ T => T / 2 := by
  intro h
  have h2 := h 2 2 (by norm_num) le_rfl ℓbad0
  have : regret (constFamily 2 2 (by norm_num)) ℓbad0 2 = 2 := by
    show regret (constMachine 0) ℓbad0 2 = 2
    rw [constMachine_regret, cumLoss_ℓbad0_zero, bestLoss_ℓbad0]; norm_num
  rw [this] at h2
  norm_num at h2

/-- Negative control for the range of `α`: the lower-bound target is not vacuously true for a
negative exponent (where `⌊T ^ α⌋ = 0` for `T ≥ 2` and there is no machine); it is false. -/
theorem not_polylogPenaltyAt_neg_one : ¬ PolylogPenaltyAt (-1) := fun h => by
  have := h.1
  norm_num at this

end Pool.P0001
