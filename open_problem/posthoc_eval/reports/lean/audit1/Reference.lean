import Mathlib

/-!
# Audit1: blind reference formalization of the expert's question

Written before reading any pool file. Only `import Mathlib`.

Question (the expert, via BRIEF.md / EXPERT_ANSWER.md): is there an algorithm family for adversarial
multi-armed bandits with one pull per round, polylog(nT) bits of memory, and expected regret
`Õ(√(nT))` against oblivious adversaries, for all `1 ≤ n ≤ T`?

Modelling decisions taken here (the stricter reading wherever the expert's text leaves a choice):
* fresh coins: in each round the machine draws `coinBits` fresh fair bits (any finite number,
  fixed per `(n, T)`); coins are free but are *not* re-readable later; only the state persists;
* the machine is a time-homogeneous finite-state machine (no free clock: a clock must be
  stored in the state);
* memory: `log₂ |State| ≤ C · (log (n T))^k` with `C > 0`, `k ≥ 1` chosen before `n, T`.
  `State` is a `Fintype`, so the bound holds on every execution path and the stored state has
  finite precision by construction;
* one pull per round; the machine observes only the pulled arm's loss bit;
* losses are a table `ℓ : Fin T → Fin n → Bool` (loss `1` iff `true`), fixed in advance
  (oblivious adversary), quantified *after* the machine;
* regret = expected total loss (exact average over all coin sequences) minus the loss of the
  best fixed arm in hindsight;
* `Õ(√(nT))` = `D · √(nT) · (log (nT))^j` for constants `D, j` chosen before `n, T`;
* the bound is required for **all** `1 ≤ n ≤ T`.
-/

namespace Audit1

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

/-- **Reference target.** There are memory constants `C > 0, k ≥ 1`, regret constants `D, j`, and
a machine family `M n T` such that for all `1 ≤ n ≤ T`:
`log₂ |State| ≤ C (log nT)^k`, and for every oblivious `{0,1}` loss table the expected regret is at
most `D √(nT) (log nT)^j`. -/
def Target : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 < C ∧ 1 ≤ k ∧
  ∃ (D : ℝ) (j : ℕ),
  ∃ M : (n T : ℕ) → Machine n,
    ∀ n T : ℕ, 1 ≤ n → n ≤ T →
      Real.logb 2 (Fintype.card (M n T).State) ≤ C * Real.log ((n : ℝ) * T) ^ k ∧
      ∀ ℓ : Fin T → Fin n → Bool,
        (M n T).regret ℓ ≤ D * Real.sqrt ((n : ℝ) * T) * Real.log ((n : ℝ) * T) ^ j

/-! ## Sanity lemmas -/

lemma bit_nonneg (b : Bool) : 0 ≤ bit b := by unfold bit; split <;> norm_num

lemma bit_le_one (b : Bool) : bit b ≤ 1 := by unfold bit; split <;> norm_num

/-- `bestLoss` is a lower bound for every arm. -/
lemma bestLoss_le (ℓ : Fin T → Fin n → Bool) (i : Fin n) : bestLoss ℓ ≤ armLoss ℓ i :=
  ciInf_le (Set.finite_range _).bddBelow i

/-- For `n ≥ 1`, `bestLoss` is attained, so it really is the minimum over arms. -/
lemma exists_bestLoss_eq (hn : 1 ≤ n) (ℓ : Fin T → Fin n → Bool) :
    ∃ i, bestLoss ℓ = armLoss ℓ i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin n => armLoss ℓ i)
  exact ⟨i, hi.symm⟩

/-- Regret below a bound iff it is below the bound against every fixed arm. -/
lemma regret_le_iff (hn : 1 ≤ n) (M : Machine n) (ℓ : Fin T → Fin n → Bool) (B : ℝ) :
    M.regret ℓ ≤ B ↔ ∀ i, M.expLoss ℓ - armLoss ℓ i ≤ B := by
  constructor
  · intro h i
    have := bestLoss_le ℓ i
    unfold Machine.regret at h
    linarith
  · intro h
    obtain ⟨i, hi⟩ := exists_bestLoss_eq hn ℓ
    unfold Machine.regret
    rw [hi]
    exact h i

/-- The one-state machine that always pulls arm `0`. -/
def constMachine (n : ℕ) (hn : 1 ≤ n) : Machine n where
  State := Unit
  init := ()
  coinBits := 0
  act := fun _ _ => ⟨0, hn⟩
  upd := fun _ _ _ => ()

lemma constMachine_card (hn : 1 ≤ n) : Fintype.card (constMachine n hn).State = 1 := rfl

/-- The one-state machine meets every memory bound (non-vacuity of the memory clause). -/
lemma constMachine_memory (hn : 1 ≤ n) (C : ℝ) (k : ℕ) (hC : 0 < C) (T : ℕ) (hT : 1 ≤ T) :
    Real.logb 2 (Fintype.card (constMachine n hn).State) ≤ C * Real.log ((n : ℝ) * T) ^ k := by
  rw [constMachine_card]
  simp only [Nat.cast_one, Real.logb_one]
  have h1 : (1 : ℝ) ≤ (n : ℝ) * T := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith
  have := Real.log_nonneg h1
  positivity

/-- Non-vacuity of the regret clause: on `n ≥ 2` arms, the constant machine suffers regret `T`
on the table where arm `0` always loses and every other arm never loses. -/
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
    have hge : 0 ≤ bestLoss ℓ := by
      obtain ⟨i, hi⟩ := exists_bestLoss_eq hn1 ℓ
      rw [hi]
      exact Finset.sum_nonneg (fun t _ => bit_nonneg _)
    linarith
  unfold Machine.regret
  rw [hexp, hbest, sub_zero]

end Audit1
