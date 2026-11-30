import Pool.Prelude

/-!
# Memory-bounded adversarial bandits: the model

* `LossSeq n T`: an oblivious loss sequence, `ℓ t i ∈ {0,1}` (as `Bool`) for day `t : Fin T`, arm `i : Fin n`.
  It is fixed in advance: nothing in the model lets it depend on the machine's coins.
* `Machine n S R`: a randomized state machine with state set `S` and *fresh coins* in `R`.
  On every day it draws a new coin `r : R` with law `coin` (independently of all other days),
  pulls the arm `act s r`, observes only the loss `b` of that arm, and moves to the state `next s r b`.
  The coin of a day is available only during that day; everything that persists is the state.
  So the memory is `log₂ |S|` bits, on every execution path (it bounds the state *type*).
  Coin probabilities are arbitrary reals (`coin_nonneg`, `coin_sum`), so every Markov kernel
  `S → Distribution (arm × (loss → S))` with finite support is of this form (take `R` large).
  The clock is not free: a machine that needs the day index must keep it in `S` (`log₂ T` bits).
* `expLoss`: the expected total loss, an explicit finite average over all coin sequences `ω : Fin T → R`,
  weighted by `coinProb ω = ∏ t, coin (ω t)`.
* `regretVs M ℓ i = expLoss M ℓ - armLoss ℓ i`, and `regret M ℓ = ⨆ i, regretVs M ℓ i`
  (expected regret against the best single arm in hindsight; `regret_le_iff`, `regretVs_le_regret`).
* `PolylogMem C k n T S`: `log₂ |S| ≤ C · (log (n T))^k` (natural log in the bound; constants absorb the base).
* Target statements: `AchievableWithPolylogMemory f` (one algorithm family with polylog memory and regret
  `≤ polylog · f n T` for all `1 ≤ n ≤ T`) and `PolylogMemoryPenalty nOf g` (for EVERY fixed `C, k`, eventually
  every machine with that memory has a loss sequence with regret `≥ g T` on the family `n = nOf T`).
-/

namespace Pool.P0002

open Finset

/-- An oblivious loss sequence with `n` arms and `T` days; `ℓ t i = true` means loss 1. -/
abbrev LossSeq (n T : ℕ) := Fin T → Fin n → Bool

/-- The loss `0` or `1` as a real number. -/
def lossVal (b : Bool) : ℝ := if b then 1 else 0

lemma lossVal_nonneg (b : Bool) : 0 ≤ lossVal b := by
  cases b <;> simp [lossVal]

lemma lossVal_le_one (b : Bool) : lossVal b ≤ 1 := by
  cases b <;> simp [lossVal]

/-- A randomized bandit algorithm with state set `S` and fresh coins in `R` (drawn anew each day
with law `coin`). -/
structure Machine (n : ℕ) (S R : Type*) [Fintype R] where
  /-- The initial state. -/
  init : S
  /-- The law of the coin drawn each day. -/
  coin : R → ℝ
  coin_nonneg : ∀ r, 0 ≤ coin r
  coin_sum : ∑ r, coin r = 1
  /-- The arm pulled in state `s` with the day's coin `r`. -/
  act : S → R → Fin n
  /-- The next state, from the current state, the day's coin and the observed loss of the pulled arm. -/
  next : S → R → Bool → S

namespace Machine

variable {n T : ℕ} {S R : Type*} [Fintype R] (M : Machine n S R)

/-- The state at the start of day `t` (for `t ≤ T`; it stays constant after day `T`), given the loss
sequence `ℓ` and the coin sequence `ω`. -/
def stateAt (ℓ : LossSeq n T) (ω : Fin T → R) : ℕ → S
  | 0 => M.init
  | t + 1 =>
    if h : t < T then
      M.next (stateAt ℓ ω t) (ω ⟨t, h⟩) (ℓ ⟨t, h⟩ (M.act (stateAt ℓ ω t) (ω ⟨t, h⟩)))
    else stateAt ℓ ω t

/-- The arm pulled on day `t`. -/
def armAt (ℓ : LossSeq n T) (ω : Fin T → R) (t : Fin T) : Fin n :=
  M.act (M.stateAt ℓ ω t) (ω t)

/-- The total loss of the machine along the coin sequence `ω`. -/
def pathLoss (ℓ : LossSeq n T) (ω : Fin T → R) : ℝ :=
  ∑ t, lossVal (ℓ t (M.armAt ℓ ω t))

/-- The probability of the coin sequence `ω` (the coins of different days are independent). -/
def coinProb (ω : Fin T → R) : ℝ :=
  ∏ t, M.coin (ω t)

/-- The expected total loss of the machine on the loss sequence `ℓ`. -/
def expLoss (ℓ : LossSeq n T) : ℝ :=
  ∑ ω : Fin T → R, M.coinProb ω * M.pathLoss ℓ ω

end Machine

/-- The total loss of the fixed arm `i`. -/
def armLoss {n T : ℕ} (ℓ : LossSeq n T) (i : Fin n) : ℝ :=
  ∑ t, lossVal (ℓ t i)

namespace Machine

variable {n T : ℕ} {S R : Type*} [Fintype R] (M : Machine n S R)

/-- Expected regret against the fixed arm `i`. -/
def regretVs (ℓ : LossSeq n T) (i : Fin n) : ℝ :=
  M.expLoss ℓ - armLoss ℓ i

/-- Expected regret against the best single arm in hindsight. -/
noncomputable def regret (ℓ : LossSeq n T) : ℝ :=
  ⨆ i, M.regretVs ℓ i

lemma regretVs_le_regret (ℓ : LossSeq n T) (i : Fin n) : M.regretVs ℓ i ≤ M.regret ℓ :=
  le_ciSup (Set.finite_range _).bddAbove i

lemma regret_le_iff [NeZero n] (ℓ : LossSeq n T) (B : ℝ) :
    M.regret ℓ ≤ B ↔ ∀ i, M.regretVs ℓ i ≤ B :=
  ⟨fun h i => (M.regretVs_le_regret ℓ i).trans h, fun h => ciSup_le h⟩

lemma coinProb_nonneg (ω : Fin T → R) : 0 ≤ M.coinProb ω :=
  prod_nonneg fun t _ => M.coin_nonneg (ω t)

lemma sum_coinProb : ∑ ω : Fin T → R, M.coinProb ω = 1 := by
  unfold coinProb
  rw [← Fintype.prod_sum (fun (_ : Fin T) (r : R) => M.coin r)]
  simp [M.coin_sum]

lemma pathLoss_nonneg (ℓ : LossSeq n T) (ω : Fin T → R) : 0 ≤ M.pathLoss ℓ ω :=
  sum_nonneg fun _ _ => lossVal_nonneg _

lemma pathLoss_le (ℓ : LossSeq n T) (ω : Fin T → R) : M.pathLoss ℓ ω ≤ T := by
  unfold pathLoss
  calc ∑ t, lossVal (ℓ t (M.armAt ℓ ω t)) ≤ ∑ _t : Fin T, (1 : ℝ) :=
        sum_le_sum fun _ _ => lossVal_le_one _
    _ = T := by simp

lemma expLoss_nonneg (ℓ : LossSeq n T) : 0 ≤ M.expLoss ℓ :=
  sum_nonneg fun ω _ => mul_nonneg (M.coinProb_nonneg ω) (M.pathLoss_nonneg ℓ ω)

lemma expLoss_le (ℓ : LossSeq n T) : M.expLoss ℓ ≤ T := by
  unfold expLoss
  calc ∑ ω, M.coinProb ω * M.pathLoss ℓ ω ≤ ∑ ω : Fin T → R, M.coinProb ω * T :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (M.pathLoss_le ℓ ω) (M.coinProb_nonneg ω)
    _ = T := by rw [← sum_mul, M.sum_coinProb, one_mul]

end Machine

/-- The memory budget `log₂ |S| ≤ C · (log (n T))^k`. -/
def PolylogMem (C : ℝ) (k n T : ℕ) (S : Type*) [Fintype S] : Prop :=
  Real.logb 2 (Fintype.card S) ≤ C * Real.log ((n : ℝ) * T) ^ k

/-- Upper-bound target: there are constants `C > 0, k` and, for all `1 ≤ n ≤ T`, a machine with
`log₂ |S| ≤ C (log nT)^k` whose expected regret is at most `C (log nT)^k · f n T` on every loss sequence. -/
def AchievableWithPolylogMemory (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ k : ℕ, 0 < C ∧ ∀ n T : ℕ, 1 ≤ n → n ≤ T →
    ∃ (S R : Type) (_ : Fintype S) (_ : Fintype R) (M : Machine n S R),
      PolylogMem C k n T S ∧ ∀ ℓ : LossSeq n T, M.regret ℓ ≤ C * Real.log ((n : ℝ) * T) ^ k * f n T

/-- Lower-bound target for the whole polylog-memory class, on the family `n = nOf T`: for every fixed
`C` and `k`, for all large `T` (with `1 ≤ nOf T ≤ T`, required so that the statement cannot hold
vacuously because no machine with `0` arms exists), every machine with `log₂ |S| ≤ C (log (n T))^k` has
a loss sequence on which its expected regret is at least `g T`. -/
def PolylogMemoryPenalty (nOf : ℕ → ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ C : ℝ, ∀ k : ℕ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 1 ≤ nOf T ∧ nOf T ≤ T ∧
    ∀ (S R : Type) [Fintype S] [Fintype R] (M : Machine (nOf T) S R),
      PolylogMem C k (nOf T) T S → ∃ ℓ : LossSeq (nOf T) T, g T ≤ M.regret ℓ

end Pool.P0002
