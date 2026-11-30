import Mathlib

/-!
# Audit1: corrected reference formalization (v2)

`Reference.lean` (written blind in Phase 1, kept unchanged) has a defect found in Phase 2: its
`Target` asks for a family `M : (n T : ℕ) → Machine n`, which must include a machine on `0` arms,
and `Machine 0` is empty (a machine has an initial state and must output a `Fin 0`). So that
`Target` is false for a trivial reason (`not_targetPhase1` below). This file keeps every
definition of `Reference.lean` verbatim and only moves the existential over machines under
`∀ n T, 1 ≤ n → n ≤ T` (constants `C, k, D, j` still come first). Nothing else changes.

The block between `BEGIN DEFS` and `END DEFS` is copied verbatim into `Transfer.lean`.
-/

namespace Audit1

-- BEGIN DEFS
/-- A randomized finite-state bandit machine on `n` arms. In each round it draws `coinBits`
fresh fair coins, chooses one arm from (current state, this round's coins), observes only the
chosen arm's `{0,1}` loss, and moves to a new state computed from (current state, this round's
coins, the observed loss bit). Only `State` persists between rounds. -/
structure Machine (n : ℕ) where
  State : Type
  [fin : Fintype State]
  init : State
  coinBits : ℕ
  act : State → (Fin coinBits → Bool) → Fin n
  upd : State → (Fin coinBits → Bool) → Bool → State

attribute [instance] Machine.fin

variable {n T : ℕ}

/-- One round's fresh coins. -/
abbrev Machine.Coins (M : Machine n) : Type := Fin M.coinBits → Bool

/-- The real value of a loss bit. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- State at the start of round `t` (0-indexed), for loss table `ℓ` and coin sequence `ω`. -/
def Machine.stateAt (M : Machine n) (ℓ : Fin T → Fin n → Bool) (ω : Fin T → M.Coins) :
    ℕ → M.State
  | 0 => M.init
  | t + 1 =>
    if h : t < T then
      M.upd (M.stateAt ℓ ω t) (ω ⟨t, h⟩) (ℓ ⟨t, h⟩ (M.act (M.stateAt ℓ ω t) (ω ⟨t, h⟩)))
    else M.stateAt ℓ ω t

/-- Arm pulled in round `t`. -/
def Machine.armAt (M : Machine n) (ℓ : Fin T → Fin n → Bool) (ω : Fin T → M.Coins)
    (t : Fin T) : Fin n :=
  M.act (M.stateAt ℓ ω t) (ω t)

/-- Total loss of the machine along the coin sequence `ω`. -/
noncomputable def Machine.pathLoss (M : Machine n) (ℓ : Fin T → Fin n → Bool)
    (ω : Fin T → M.Coins) : ℝ :=
  ∑ t : Fin T, bit (ℓ t (M.armAt ℓ ω t))

/-- Expected total loss: the exact average over all `2^(coinBits·T)` coin sequences, i.e. the
expectation under independent fresh fair coins. -/
noncomputable def Machine.expLoss (M : Machine n) (ℓ : Fin T → Fin n → Bool) : ℝ :=
  (∑ ω : Fin T → M.Coins, M.pathLoss ℓ ω) / (Fintype.card (Fin T → M.Coins) : ℝ)

/-- Total loss of the fixed arm `i`. -/
noncomputable def armLoss (ℓ : Fin T → Fin n → Bool) (i : Fin n) : ℝ :=
  ∑ t : Fin T, bit (ℓ t i)

/-- Loss of the best fixed arm in hindsight. -/
noncomputable def bestLoss (ℓ : Fin T → Fin n → Bool) : ℝ :=
  ⨅ i : Fin n, armLoss ℓ i

/-- Expected regret against the best fixed arm (oblivious adversary: `ℓ` is fixed). -/
noncomputable def Machine.regret (M : Machine n) (ℓ : Fin T → Fin n → Bool) : ℝ :=
  M.expLoss ℓ - bestLoss ℓ

/-- **Reference target (v2).** There are memory constants `C > 0, k ≥ 1` and regret constants
`D, j`, fixed before `n` and `T`, such that for all `1 ≤ n ≤ T` some machine on `n` arms has
`log₂ |State| ≤ C (log nT)^k` and, for every oblivious `{0,1}` loss table, expected regret at most
`D √(nT) (log nT)^j`. (The machine may depend on `n` and `T`.) -/
def Target : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 < C ∧ 1 ≤ k ∧
  ∃ (D : ℝ) (j : ℕ),
    ∀ n T : ℕ, 1 ≤ n → n ≤ T → ∃ M : Machine n,
      Real.logb 2 (Fintype.card M.State) ≤ C * Real.log ((n : ℝ) * T) ^ k ∧
      ∀ ℓ : Fin T → Fin n → Bool,
        M.regret ℓ ≤ D * Real.sqrt ((n : ℝ) * T) * Real.log ((n : ℝ) * T) ^ j
-- END DEFS

/-! ## The Phase-1 statement and why it had to be fixed -/

/-- The Phase-1 target of `Reference.lean`, verbatim. -/
def TargetPhase1 : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 < C ∧ 1 ≤ k ∧
  ∃ (D : ℝ) (j : ℕ),
  ∃ M : (n T : ℕ) → Machine n,
    ∀ n T : ℕ, 1 ≤ n → n ≤ T →
      Real.logb 2 (Fintype.card (M n T).State) ≤ C * Real.log ((n : ℝ) * T) ^ k ∧
      ∀ ℓ : Fin T → Fin n → Bool,
        (M n T).regret ℓ ≤ D * Real.sqrt ((n : ℝ) * T) * Real.log ((n : ℝ) * T) ^ j

/-- There is no machine on `0` arms. -/
theorem machine_zero_empty (M : Machine 0) : False :=
  (M.act M.init (fun _ => false)).elim0

/-- The Phase-1 target is false for a trivial reason (it needs `M 0 0 : Machine 0`). -/
theorem not_targetPhase1 : ¬ TargetPhase1 := by
  rintro ⟨_, _, _, _, _, _, M, _⟩
  exact machine_zero_empty (M 0 0)

/-- The fix only removes the `n = 0` obligation: the Phase-1 form implies v2. -/
theorem targetPhase1_imp_target : TargetPhase1 → Target := by
  rintro ⟨C, k, hC, hk, D, j, M, h⟩
  exact ⟨C, k, hC, hk, D, j, fun n T hn hnT => ⟨M n T, h n T hn hnT⟩⟩

/-! ## Sanity lemmas -/

lemma bit_nonneg (b : Bool) : 0 ≤ bit b := by unfold bit; split <;> norm_num

lemma bit_le_one (b : Bool) : bit b ≤ 1 := by unfold bit; split <;> norm_num

lemma bestLoss_le (ℓ : Fin T → Fin n → Bool) (i : Fin n) : bestLoss ℓ ≤ armLoss ℓ i :=
  ciInf_le (Set.finite_range _).bddBelow i

lemma exists_bestLoss_eq (hn : 1 ≤ n) (ℓ : Fin T → Fin n → Bool) :
    ∃ i, bestLoss ℓ = armLoss ℓ i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin n => armLoss ℓ i)
  exact ⟨i, hi.symm⟩

lemma bestLoss_nonneg (hn : 1 ≤ n) (ℓ : Fin T → Fin n → Bool) : 0 ≤ bestLoss ℓ := by
  obtain ⟨i, hi⟩ := exists_bestLoss_eq hn ℓ
  rw [hi]
  exact Finset.sum_nonneg fun t _ => bit_nonneg _

lemma expLoss_le (M : Machine n) (ℓ : Fin T → Fin n → Bool) : M.expLoss ℓ ≤ T := by
  have hZ : (0 : ℝ) < Fintype.card (Fin T → M.Coins) := by
    have : 0 < Fintype.card (Fin T → M.Coins) := Fintype.card_pos
    exact_mod_cast this
  have hpath : ∀ ω, M.pathLoss ℓ ω ≤ T := by
    intro ω
    calc M.pathLoss ℓ ω ≤ ∑ _t : Fin T, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => bit_le_one _
      _ = T := by simp
  unfold Machine.expLoss
  rw [div_le_iff₀ hZ]
  calc ∑ ω, M.pathLoss ℓ ω ≤ ∑ _ω : Fin T → M.Coins, (T : ℝ) :=
        Finset.sum_le_sum fun ω _ => hpath ω
    _ = T * Fintype.card (Fin T → M.Coins) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Every machine has regret at most `T`. -/
lemma regret_le (hn : 1 ≤ n) (M : Machine n) (ℓ : Fin T → Fin n → Bool) : M.regret ℓ ≤ T := by
  have := expLoss_le M ℓ
  have := bestLoss_nonneg hn ℓ
  unfold Machine.regret
  linarith

/-- The one-state machine that always pulls arm `0`. -/
def constMachine (n : ℕ) (hn : 1 ≤ n) : Machine n where
  State := Unit
  init := ()
  coinBits := 0
  act := fun _ _ => ⟨0, hn⟩
  upd := fun _ _ _ => ()

/-- Non-vacuity of the v2 quantifier structure (the check that would have caught the Phase-1
defect): with the trivial regret bound `T` in place of `D √(nT) (log nT)^j`, the v2 statement is
satisfiable, by one-state machines. -/
theorem target_shape_satisfiable :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ 1 ≤ k ∧
      ∀ n T : ℕ, 1 ≤ n → n ≤ T → ∃ M : Machine n,
        Real.logb 2 (Fintype.card M.State) ≤ C * Real.log ((n : ℝ) * T) ^ k ∧
        ∀ ℓ : Fin T → Fin n → Bool, M.regret ℓ ≤ T := by
  refine ⟨1, 1, one_pos, le_rfl, fun n T hn hnT => ⟨constMachine n hn, ?_, fun ℓ => regret_le hn _ ℓ⟩⟩
  have hcard : Fintype.card (constMachine n hn).State = 1 := rfl
  rw [hcard]
  simp only [Nat.cast_one, Real.logb_one, pow_one, one_mul]
  apply Real.log_nonneg
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
  nlinarith

/-- Non-vacuity of the regret clause: on `n ≥ 2` arms the constant machine suffers regret `T` on
the table where arm `0` always loses and the others never do. -/
lemma constMachine_regret (hn : 2 ≤ n) :
    (constMachine n (by omega)).regret (T := T)
        (fun _ i => decide (i = (⟨0, by omega⟩ : Fin n))) = T := by
  have hn1 : 1 ≤ n := by omega
  set ℓ : Fin T → Fin n → Bool := fun _ i => decide (i = (⟨0, hn1⟩ : Fin n)) with hℓ
  have hpath : ∀ ω : Fin T → (constMachine n hn1).Coins,
      (constMachine n hn1).pathLoss ℓ ω = T := by
    intro ω
    simp [Machine.pathLoss, Machine.armAt, constMachine, hℓ, bit]
  have hexp : (constMachine n hn1).expLoss ℓ = T := by
    unfold Machine.expLoss
    simp only [hpath, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (Fin T → (constMachine n hn1).Coins) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    field_simp
  have hbest : bestLoss ℓ = 0 := by
    have h1 : armLoss ℓ ⟨1, by omega⟩ = 0 := by
      simp [armLoss, hℓ, bit, Fin.ext_iff]
    have hle := bestLoss_le ℓ ⟨1, by omega⟩
    have hge := bestLoss_nonneg hn1 ℓ
    linarith
  unfold Machine.regret
  rw [hexp, hbest, sub_zero]

end Audit1
