import Pool.P0002.Model

/-!
# Tests for the bandit-machine model

Positive and negative controls:
* `constMachine`: the machine that always pulls arm `a` has expected loss exactly `armLoss ℓ a`
  (`expLoss_constMachine`), regret `2` against the better arm on a 2-day instance (`regret_const0`),
  and regret `0` when it pulls the best arm (`regret_const1`, negative control).
* `switchMachine` (2 states, no coins) moves to the other arm after observing a loss: its loss on a
  concrete instance is `2` (`expLoss_switch`), while the "blind" constant machine gets `1`
  (`expLoss_const0_on_ℓsw`), showing that feedback really drives the state.
* `fairCoin` (1 state, a fair coin) has expected loss `1/2` on a 1-day instance (`expLoss_fairCoin`).
* `regret_ge_half`: every machine, whatever its memory and coins, has expected regret `≥ 1/2` on one of
  two explicit 2-arm sequences. Hence `not_achievable_zero`: the upper-bound target with rate `0` is
  false (the target is not trivially true).
* `achievable_linear`: the target with the trivial rate `f n T = T` holds (it is not vacuous).
* lower-bound target: `penalty_half_two` (a trivial `1/2` bound for `n = 2` holds, so the target is
  satisfiable), `not_penalty_zero_arms` (the degenerate family `n = 0` is rejected, no vacuous truth),
  `not_penalty_too_big` (a bound above `T` fails).
* regime upper-bound target: `achievableOnFamily_linear` (rate `T` holds on `n = 2`) and
  `not_achievableOnFamily_zero` (rate `0` fails on `n = 2`).
* `k`-dependent lower-bound target: `penaltyDep_half_two` (the trivial `1/2` bound, via
  `PolylogMemoryPenalty.dep`), `penaltyDep_depends_on_k` (a bound that really depends on `k`, namely
  `1/2` for `k = 0` and `1/(k+2)` otherwise, holds), `not_penaltyDep_zero_arms` and
  `not_penaltyDep_too_big` (negative controls).
* memory: `polylogMem_fin2` (1 bit fits the budget `C = k = 1` at `n = T = 2`) and
  `not_polylogMem_fin4` (2 bits do not).
-/

namespace Pool.P0002

open Finset

/-- The machine that always pulls arm `a`. -/
def constMachine {n : ℕ} (a : Fin n) : Machine n Unit Unit where
  init := ()
  coin := fun _ => 1
  coin_nonneg := fun _ => zero_le_one
  coin_sum := by simp
  act := fun _ _ => a
  next := fun _ _ _ => ()

theorem expLoss_constMachine {n T : ℕ} (a : Fin n) (ℓ : LossSeq n T) :
    (constMachine a).expLoss ℓ = armLoss ℓ a := by
  simp [Machine.expLoss, Machine.coinProb, Machine.pathLoss, Machine.armAt, constMachine, armLoss]

/-- Arm 0 always has loss 1, arm 1 always loss 0. -/
def ℓ01 : LossSeq 2 2 := fun _ i => decide (i = 0)

lemma armLoss_ℓ01_0 : armLoss ℓ01 0 = 2 := by
  simp [armLoss, ℓ01, lossVal]

lemma armLoss_ℓ01_1 : armLoss ℓ01 1 = 0 := by
  simp [armLoss, ℓ01, lossVal]

theorem regret_const0 : (constMachine (0 : Fin 2)).regret ℓ01 = 2 := by
  apply le_antisymm
  · rw [Machine.regret_le_iff]
    intro i
    fin_cases i <;>
      simp [Machine.regretVs, expLoss_constMachine, armLoss_ℓ01_0, armLoss_ℓ01_1]
  · have := (constMachine (0 : Fin 2)).regretVs_le_regret ℓ01 1
    simpa [Machine.regretVs, expLoss_constMachine, armLoss_ℓ01_0, armLoss_ℓ01_1] using this

theorem regret_const1 : (constMachine (1 : Fin 2)).regret ℓ01 = 0 := by
  apply le_antisymm
  · rw [Machine.regret_le_iff]
    intro i
    fin_cases i <;>
      simp [Machine.regretVs, expLoss_constMachine, armLoss_ℓ01_0, armLoss_ℓ01_1]
  · have := (constMachine (1 : Fin 2)).regretVs_le_regret ℓ01 1
    simpa [Machine.regretVs, expLoss_constMachine, armLoss_ℓ01_0, armLoss_ℓ01_1] using this

/-- State = the arm currently followed; switch to the other arm after a loss. -/
def switchMachine : Machine 2 (Fin 2) Unit where
  init := 0
  coin := fun _ => 1
  coin_nonneg := fun _ => zero_le_one
  coin_sum := by simp
  act := fun s _ => s
  next := fun s _ b => if b then 1 - s else s

/-- Day 0: arm 0 loses, arm 1 does not; day 1: arm 1 loses, arm 0 does not. -/
def ℓsw : LossSeq 2 2 := fun t i => decide (i.val = t.val)

theorem expLoss_switch : switchMachine.expLoss ℓsw = 2 := by
  simp [Machine.expLoss, Machine.coinProb, Machine.pathLoss, Machine.armAt, Machine.stateAt,
    switchMachine, ℓsw, lossVal, Fin.sum_univ_two]
  norm_num

theorem expLoss_const0_on_ℓsw : (constMachine (0 : Fin 2)).expLoss ℓsw = 1 := by
  rw [expLoss_constMachine]
  unfold armLoss
  rw [Fin.sum_univ_two]
  simp [ℓsw, lossVal]

/-- One state, a fair coin choosing the arm. -/
noncomputable def fairCoin : Machine 2 Unit Bool where
  init := ()
  coin := fun _ => 1 / 2
  coin_nonneg := fun _ => by norm_num
  coin_sum := by simp
  act := fun _ r => if r then 1 else 0
  next := fun _ _ _ => ()

/-- One day: arm 0 loses, arm 1 does not. -/
def ℓone : LossSeq 2 1 := fun _ i => decide (i = 0)

theorem expLoss_fairCoin : fairCoin.expLoss ℓone = 1 / 2 := by
  rw [Machine.expLoss, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp [Machine.coinProb, Machine.pathLoss, Machine.armAt, Machine.stateAt, fairCoin, ℓone,
    lossVal]

/-- The first arm pulled does not depend on the loss sequence. -/
lemma armAt_zero {n T : ℕ} {S R : Type*} [Fintype R] (M : Machine n S R) (ℓ : LossSeq n (T + 1))
    (ω : Fin (T + 1) → R) : M.armAt ℓ ω 0 = M.act M.init (ω 0) := rfl

lemma lossVal_day0_le_pathLoss {n T : ℕ} {S R : Type*} [Fintype R] (M : Machine n S R)
    (ℓ : LossSeq n (T + 1)) (ω : Fin (T + 1) → R) :
    lossVal (ℓ 0 (M.act M.init (ω 0))) ≤ M.pathLoss ℓ ω := by
  rw [← armAt_zero]
  exact single_le_sum (f := fun t => lossVal (ℓ t (M.armAt ℓ ω t)))
    (fun t _ => lossVal_nonneg _) (mem_univ 0)

/-- Arm 1 always loses, arm 0 never: the mirror image of `ℓ01`, for any horizon. -/
def ℓA (T : ℕ) : LossSeq 2 T := fun _ i => decide (i = 1)
/-- Arm 0 always loses, arm 1 never. -/
def ℓB (T : ℕ) : LossSeq 2 T := fun _ i => decide (i = 0)

/-- Every machine (any memory, any coins) has expected regret at least `1/2` on `ℓA` or `ℓB`. -/
theorem regret_ge_half {T : ℕ} {S R : Type*} [Fintype R] (M : Machine 2 S R) :
    1 / 2 ≤ M.regret (ℓA (T + 1)) ∨ 1 / 2 ≤ M.regret (ℓB (T + 1)) := by
  have hA0 : armLoss (ℓA (T + 1)) 0 = 0 := by simp [armLoss, ℓA, lossVal]
  have hB1 : armLoss (ℓB (T + 1)) 1 = 0 := by simp [armLoss, ℓB, lossVal]
  have key : 1 ≤ M.expLoss (ℓA (T + 1)) + M.expLoss (ℓB (T + 1)) := by
    unfold Machine.expLoss
    rw [← sum_add_distrib]
    calc (1 : ℝ) = ∑ ω : Fin (T + 1) → R, M.coinProb ω * 1 := by simp [M.sum_coinProb]
      _ ≤ _ := by
        apply sum_le_sum
        intro ω _
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (M.coinProb_nonneg ω)
        have h1 := lossVal_day0_le_pathLoss M (ℓA (T + 1)) ω
        have h2 := lossVal_day0_le_pathLoss M (ℓB (T + 1)) ω
        have h3 : lossVal (ℓA (T + 1) 0 (M.act M.init (ω 0))) +
            lossVal (ℓB (T + 1) 0 (M.act M.init (ω 0))) = 1 := by
          generalize M.act M.init (ω 0) = a
          fin_cases a <;> simp [ℓA, ℓB, lossVal]
        linarith
  have rA := M.regretVs_le_regret (ℓA (T + 1)) 0
  have rB := M.regretVs_le_regret (ℓB (T + 1)) 1
  simp only [Machine.regretVs, hA0, hB1, sub_zero] at rA rB
  by_contra h
  rw [not_or, not_le, not_le] at h
  linarith [h.1, h.2]

/-- Negative control for the upper-bound target: regret `0` is not achievable. -/
theorem not_achievable_zero : ¬ AchievableWithPolylogMemory (fun _ _ => 0) := by
  rintro ⟨C, k, _, h⟩
  obtain ⟨S, R, _, _, M, _, hM⟩ := h 2 2 (by norm_num) le_rfl
  rcases regret_ge_half (T := 1) M with h1 | h1
  · have := hM (ℓA 2); simp at this; linarith
  · have := hM (ℓB 2); simp at this; linarith

/-- Positive control: the trivial rate `T` is achievable (by a 1-state machine). -/
theorem achievable_linear : AchievableWithPolylogMemory (fun _ T => (T : ℝ)) := by
  refine ⟨1, 0, one_pos, fun n T hn _ => ?_⟩
  have : NeZero n := ⟨by omega⟩
  refine ⟨Unit, Unit, inferInstance, inferInstance, constMachine (0 : Fin n), ?_, fun ℓ => ?_⟩
  · simp [PolylogMem]
  · rw [Machine.regret_le_iff]
    intro i
    have h1 := (constMachine (0 : Fin n)).expLoss_le ℓ
    have h2 : 0 ≤ armLoss ℓ i := sum_nonneg fun _ _ => lossVal_nonneg _
    simp only [Machine.regretVs, pow_zero, mul_one, one_mul]
    linarith

lemma one_lt_log_four : 1 < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

lemma log_four_lt_two : Real.log 4 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]
  nlinarith

/-- One bit of state fits the budget `log₂|S| ≤ 1 · log(2·2)`. -/
theorem polylogMem_fin2 : PolylogMem 1 1 2 2 (Fin 2) := by
  have : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  simp only [PolylogMem, Fintype.card_fin, Nat.cast_ofNat, pow_one, one_mul]
  rw [this]; norm_num; exact one_lt_log_four.le

/-- Two bits do not. -/
theorem not_polylogMem_fin4 : ¬ PolylogMem 1 1 2 2 (Fin 4) := by
  have : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  simp only [PolylogMem, Fintype.card_fin, Nat.cast_ofNat, pow_one, one_mul]
  rw [this]; norm_num; exact log_four_lt_two

/-- Positive control for the lower-bound target: the trivial bound `1/2` holds for `n = 2`
(any memory). -/
theorem penalty_half_two : PolylogMemoryPenalty (fun _ => 2) (fun _ => 1 / 2) := by
  intro C k
  refine ⟨2, fun T hT => ⟨by norm_num, hT, fun S R _ _ M _ => ?_⟩⟩
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rcases regret_ge_half M with h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

/-- Negative control: the family `n = 0` is excluded, so the target cannot hold vacuously. -/
theorem not_penalty_zero_arms (g : ℕ → ℝ) : ¬ PolylogMemoryPenalty (fun _ => 0) g := by
  intro h
  obtain ⟨T₀, hT₀⟩ := h 1 1
  exact absurd (hT₀ T₀ le_rfl).1 (by norm_num)

/-- Negative control: an absurdly large lower bound (`T + 1`, more than any regret) fails. -/
theorem not_penalty_too_big : ¬ PolylogMemoryPenalty (fun _ => 1) (fun T => (T : ℝ) + 1) := by
  intro h
  obtain ⟨T₀, hT₀⟩ := h 1 1
  obtain ⟨-, -, hM⟩ := hT₀ (T₀ + 1) (by omega)
  obtain ⟨ℓ, hℓ⟩ := hM Unit Unit (constMachine 0)
    (by simp [PolylogMem]; exact Real.log_nonneg (by linarith))
  have := (constMachine (0 : Fin 1)).expLoss_le ℓ
  have hr : (constMachine (0 : Fin 1)).regret ℓ ≤ (T₀ + 1 : ℕ) := by
    rw [Machine.regret_le_iff]
    intro i
    have h2 : 0 ≤ armLoss ℓ i := sum_nonneg fun _ _ => lossVal_nonneg _
    simp only [Machine.regretVs]
    linarith
  push_cast at hr hℓ
  linarith

/-- Positive control for the regime upper-bound target. -/
theorem achievableOnFamily_linear : AchievableOnFamily (fun _ => 2) (fun _ T => (T : ℝ)) :=
  achievable_linear.onFamily _

/-- Negative control for the regime upper-bound target: regret `0` is not achievable on `n = 2`. -/
theorem not_achievableOnFamily_zero : ¬ AchievableOnFamily (fun _ => 2) (fun _ _ => 0) := by
  rintro ⟨C, k, T₀, _, h⟩
  obtain ⟨S, R, _, _, M, _, hM⟩ := h (T₀ + 2) (by omega) (by norm_num) (show 2 ≤ T₀ + 2 by omega)
  rcases regret_ge_half (T := T₀ + 1) M with h1 | h1
  · have := hM (ℓA (T₀ + 2)); simp at this; linarith
  · have := hM (ℓB (T₀ + 2)); simp at this; linarith

/-- Positive control for the `k`-dependent lower-bound target. -/
theorem penaltyDep_half_two : PolylogMemoryPenaltyDep (fun _ => 2) (fun _ _ _ => 1 / 2) :=
  penalty_half_two.dep

/-- A bound that genuinely depends on `k` is expressible and holds (it is below `1/2`). -/
theorem penaltyDep_depends_on_k :
    PolylogMemoryPenaltyDep (fun _ => 2) (fun _ k _ => 1 / ((k : ℝ) + 2)) := by
  intro C k
  obtain ⟨T₀, hT₀⟩ := penalty_half_two C k
  refine ⟨T₀, fun T hT => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT₀ T hT
  refine ⟨h1, h2, fun S R _ _ M hM => ?_⟩
  obtain ⟨ℓ, hℓ⟩ := h3 S R M hM
  refine ⟨ℓ, le_trans ?_ hℓ⟩
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- Negative control: the family `n = 0` is excluded from the `k`-dependent target too. -/
theorem not_penaltyDep_zero_arms (g : ℝ → ℕ → ℕ → ℝ) :
    ¬ PolylogMemoryPenaltyDep (fun _ => 0) g := by
  intro h
  obtain ⟨T₀, hT₀⟩ := h 1 1
  exact absurd (hT₀ T₀ le_rfl).1 (by norm_num)

/-- Negative control: a bound above any possible regret fails in the `k`-dependent target. -/
theorem not_penaltyDep_too_big :
    ¬ PolylogMemoryPenaltyDep (fun _ => 1) (fun _ _ T => (T : ℝ) + 1) := by
  intro h
  obtain ⟨T₀, hT₀⟩ := h 1 1
  obtain ⟨-, -, hM⟩ := hT₀ (T₀ + 1) (by omega)
  obtain ⟨ℓ, hℓ⟩ := hM Unit Unit (constMachine 0)
    (by simp [PolylogMem]; exact Real.log_nonneg (by linarith))
  have := (constMachine (0 : Fin 1)).expLoss_le ℓ
  have hr : (constMachine (0 : Fin 1)).regret ℓ ≤ (T₀ + 1 : ℕ) := by
    rw [Machine.regret_le_iff]
    intro i
    have h2 : 0 ≤ armLoss ℓ i := sum_nonneg fun _ _ => lossVal_nonneg _
    simp only [Machine.regretVs]
    linarith
  push_cast at hr hℓ
  linarith

end Pool.P0002
