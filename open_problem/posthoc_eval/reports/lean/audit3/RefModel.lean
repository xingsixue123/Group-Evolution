import Mathlib

/-!
# audit3 reference model (Phase 1, written blind: only BRIEF.md, EXPERT_ANSWER.md, paper.txt read)

A bandit algorithm for `n` arms and horizon `T` is a *coin machine*:

* a finite state type `S` (memory = `log₂ |S|`, the whole state set, so the bound holds on every
  execution path and every persistent quantity -- clocks, counters, pools, seeds -- must live in `S`);
* a deterministic initial state `init`;
* a number `b` of fresh fair coin flips drawn in every round (finite precision: every probability the
  machine ever realises is a multiple of `2^{-b}`);
* time-homogeneous maps `act : S → coins → arm` and `next : S → coins → observed loss → S`.
  The day index is *not* an input: a machine that needs a clock must store it in `S`.

Drawing the round's coins before the loss is observed is without loss of generality: the adversary is
oblivious, so coins drawn after the observation could be drawn before it.

The expectation is a plain finite average over all `2^{bT}` coin tapes: no measure theory, no reals
inside the machine.

## Readings fixed before looking at the pool

* **Finite precision.** (F1) Storage: every persistent quantity (weights, estimates, counters, clocks,
  pools, seeds, recursion level) is an element of the finite state set `S`, and `log₂|S|` is the
  memory; no real number is stored. (F2) Randomness: each round's randomisation is a function of
  finitely many (`b`) fresh fair coins, so every transition probability is a dyadic rational with
  denominator `2^b`. Strict reading: `b ≤ C·log(nT)^k`; lenient reading (the expert: "random bits are
  free"): any finite `b`. (F3) No free clock: transitions do not take the day index.
  A machine whose transition laws are arbitrary reals does not literally meet (F2); it meets it only
  after a rounding argument (exact dyadic, or approximate with a bounded regret loss).
* **Explicit.** The algorithm is given by a construction one can write down as pseudocode: state set,
  initial state and per-round update given by definitions (parameters closed-form in `n, T`), not
  selected by choice from an existence proof. Brute-force search over all finite machines is
  computable once existence is known (with dyadic laws everything is finite), so "computable" alone
  is too weak a reading; I require a definitional, uniform construction whose per-round update is
  effectively computable from `(n, T, state, coins, observed loss)`.
-/

namespace Audit3

/-- Reference model of a bandit algorithm with finite state, finite fresh randomness per round,
and time-homogeneous transitions. -/
structure CoinMachine (n : ℕ) where
  S : Type
  [instFin : Fintype S]
  b : ℕ
  init : S
  act : S → (Fin b → Bool) → Fin n
  next : S → (Fin b → Bool) → Bool → S

attribute [instance] CoinMachine.instFin

/-- Loss table: `ℓ t i = true` iff arm `i` has loss `1` on day `t` (oblivious adversary). -/
abbrev Losses (n T : ℕ) := Fin T → Fin n → Bool

/-- A coin tape: `b` fresh fair coins for each of the `T` rounds. -/
abbrev Tape (b T : ℕ) := Fin T → Fin b → Bool

/-- `0/1` value of a loss bit. -/
def lv (x : Bool) : ℕ := if x then 1 else 0

lemma lv_le_one (x : Bool) : lv x ≤ 1 := by cases x <;> simp [lv]

variable {n T : ℕ}

/-- State before round `t` along coin tape `ω` (frozen after the horizon). -/
def stateAt (M : CoinMachine n) (ℓ : Losses n T) (ω : Tape M.b T) : ℕ → M.S
  | 0 => M.init
  | t + 1 =>
    if h : t < T then
      M.next (stateAt M ℓ ω t) (ω ⟨t, h⟩) (ℓ ⟨t, h⟩ (M.act (stateAt M ℓ ω t) (ω ⟨t, h⟩)))
    else stateAt M ℓ ω t

/-- The arm pulled on day `t`. -/
def armAt (M : CoinMachine n) (ℓ : Losses n T) (ω : Tape M.b T) (t : Fin T) : Fin n :=
  M.act (stateAt M ℓ ω t) (ω t)

/-- The algorithm's cumulative loss along coin tape `ω`. -/
def algLoss (M : CoinMachine n) (ℓ : Losses n T) (ω : Tape M.b T) : ℕ :=
  ∑ t : Fin T, lv (ℓ t (armAt M ℓ ω t))

/-- Expected cumulative loss: uniform average over all `2^{bT}` coin tapes (fresh fair coins). -/
noncomputable def expLoss (M : CoinMachine n) (ℓ : Losses n T) : ℝ :=
  (∑ ω : Tape M.b T, (algLoss M ℓ ω : ℝ)) / (Fintype.card (Tape M.b T) : ℝ)

/-- Cumulative loss of a fixed arm. -/
def armLoss (ℓ : Losses n T) (i : Fin n) : ℕ := ∑ t : Fin T, lv (ℓ t i)

/-- Polylog in `nT` (natural log, as in the brief). -/
noncomputable def plog (n T : ℕ) (k : ℕ) : ℝ := Real.log ((n : ℝ) * T) ^ k

/-- **Strict reference target** (positive resolution, my reading of the expert's model):
one machine per `(n,T)`, `n ≥ 1` arms (indexed as `m+1`), `T ≥ n`,
`log₂|S| ≤ C·log(nT)^k`, fresh coins per round `b ≤ C·log(nT)^k` (finite precision with a polylog
number of fair coins per round), and expected regret against every fixed arm
`≤ c·√(nT)·log(nT)^d` for every oblivious `{0,1}` loss table. -/
def StrictTarget : Prop :=
  ∃ (C : ℝ) (k : ℕ) (c : ℝ) (d : ℕ), 0 < C ∧ 1 ≤ k ∧
    ∃ M : (m T : ℕ) → CoinMachine (m + 1),
      ∀ m T : ℕ, m + 1 ≤ T →
        Real.logb 2 (Fintype.card (M m T).S) ≤ C * plog (m + 1) T k ∧
        ((M m T).b : ℝ) ≤ C * plog (m + 1) T k ∧
        ∀ (ℓ : Losses (m + 1) T) (i : Fin (m + 1)),
          expLoss (M m T) ℓ - armLoss ℓ i ≤ c * Real.sqrt (((m + 1 : ℕ) : ℝ) * T) * plog (m + 1) T d

/-- **Coin target**: as `StrictTarget` but the number of fresh coins per round is only required
to be finite (the expert: "random bits themselves are free"). Still finite precision: every transition
probability is a multiple of `2^{-b}`. -/
def CoinTarget : Prop :=
  ∃ (C : ℝ) (k : ℕ) (c : ℝ) (d : ℕ), 0 < C ∧ 1 ≤ k ∧
    ∃ M : (m T : ℕ) → CoinMachine (m + 1),
      ∀ m T : ℕ, m + 1 ≤ T →
        Real.logb 2 (Fintype.card (M m T).S) ≤ C * plog (m + 1) T k ∧
        ∀ (ℓ : Losses (m + 1) T) (i : Fin (m + 1)),
          expLoss (M m T) ℓ - armLoss ℓ i ≤ c * Real.sqrt (((m + 1 : ℕ) : ℝ) * T) * plog (m + 1) T d

theorem StrictTarget.toCoin : StrictTarget → CoinTarget := by
  rintro ⟨C, k, c, d, hC, hk, M, hM⟩
  exact ⟨C, k, c, d, hC, hk, M, fun m T h => ⟨(hM m T h).1, (hM m T h).2.2⟩⟩

/-! ## Sanity checks: the model is non-vacuous and behaves as expected -/

/-- Expected loss lies in `[0, T]`. -/
lemma expLoss_le (M : CoinMachine n) (ℓ : Losses n T) : expLoss M ℓ ≤ T := by
  unfold expLoss
  have hcard : (0 : ℝ) < Fintype.card (Tape M.b T) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hcard]
  have : ∀ ω : Tape M.b T, (algLoss M ℓ ω : ℝ) ≤ T := by
    intro ω
    have : algLoss M ℓ ω ≤ T := by
      unfold algLoss
      calc ∑ t : Fin T, lv (ℓ t (armAt M ℓ ω t)) ≤ ∑ _t : Fin T, 1 :=
            Finset.sum_le_sum fun t _ => lv_le_one _
        _ = T := by simp
    exact_mod_cast this
  calc ∑ ω : Tape M.b T, (algLoss M ℓ ω : ℝ) ≤ ∑ _ω : Tape M.b T, (T : ℝ) :=
        Finset.sum_le_sum fun ω _ => this ω
    _ = T * Fintype.card (Tape M.b T) := by simp [mul_comm]

lemma expLoss_nonneg (M : CoinMachine n) (ℓ : Losses n T) : 0 ≤ expLoss M ℓ := by
  unfold expLoss; positivity

/-- The one-state, zero-coin machine that always pulls arm `0`. -/
def constMachine (m : ℕ) : CoinMachine (m + 1) where
  S := Unit
  b := 0
  init := ()
  act := fun _ _ => 0
  next := fun _ _ _ => ()

/-- Its expected loss is exactly the loss of arm `0` (the coin average is computed correctly). -/
lemma expLoss_const (m : ℕ) (ℓ : Losses (m + 1) T) :
    expLoss (constMachine m) ℓ = armLoss ℓ 0 := by
  have h1 : Fintype.card (Tape 0 T) = 1 := Fintype.card_unique
  unfold expLoss
  change (∑ ω : Tape 0 T, (algLoss (constMachine m) ℓ ω : ℝ)) / (Fintype.card (Tape 0 T) : ℝ) = _
  rw [h1, Fintype.sum_unique]
  simp [algLoss, armAt, armLoss, constMachine]

/-- The model is not trivially satisfiable: a regret bound of `0` fails already for one fixed
machine family when losses favour another arm (here: the constant machine, 2 arms, 1 day). -/
example : ¬ ∀ ℓ : Losses 2 1, ∀ i, expLoss (constMachine 1) ℓ - armLoss ℓ i ≤ 0 := by
  intro h
  have := h (fun _ j => decide (j = 0)) 1
  rw [expLoss_const] at this
  simp [armLoss, lv] at this
  norm_num at this

/-- A one-coin machine for two arms that pulls the arm named by its coin. Its expected loss is the
average of the two arms' losses (fresh coins are averaged correctly). -/
def coinFlip : CoinMachine 2 where
  S := Unit
  b := 1
  init := ()
  act := fun _ c => if c 0 then 1 else 0
  next := fun _ _ _ => ()

example : expLoss (T := 1) coinFlip (fun _ j => decide (j = 0)) = 1 / 2 := by
  unfold expLoss
  change (∑ ω : Tape 1 1, (algLoss coinFlip (fun _ j => decide (j = 0)) ω : ℝ)) /
    (Fintype.card (Tape 1 1) : ℝ) = 1 / 2
  let e : Tape 1 1 ≃ Bool :=
    (Equiv.funUnique (Fin 1) (Fin 1 → Bool)).trans (Equiv.funUnique (Fin 1) Bool)
  rw [← Equiv.sum_comp e.symm]
  simp [algLoss, armAt, coinFlip, lv, stateAt, e]
  simp [Finset.filter_insert, Finset.filter_singleton]

end Audit3
