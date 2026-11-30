/-
audit2 Phase 1 reference statement (blind; written before reading any Pool file).
Imports Mathlib only.

Model (the expert, option (A) "fresh coins"):
* a machine for n arms has a FINITE state type `S`, an initial distribution, and per-round
  randomized maps `act` (state -> arm) and `next` (state, pulled arm, its loss -> state);
  both may depend on the round index t (a counter costs only log T bits, so this is harmless);
* the only information from the environment entering `next` is the pulled arm's loss;
* fresh randomness each round = each `act`/`next` call returns a PMF that is sampled independently;
* memory = log2 of the card of the WHOLE state type;
* quantifiers: exists C k (independent of n,T), forall 1 <= n <= T, exists machine M (may depend on n,T),
  memory bound, and forall loss sequences l (chosen after M: oblivious adversary), forall comparator arms i,
  expected loss of M minus loss of i <= C sqrt(nT) (log(nT))^k.
-/
import Mathlib

open scoped BigOperators

namespace AuditRef

structure Machine (n : ℕ) where
  S : Type
  [fin : Fintype S]
  init : PMF S
  act : ℕ → S → PMF (Fin n)
  next : ℕ → S → Fin n → Bool → PMF S

attribute [instance] Machine.fin

variable {n : ℕ}

/-- Distribution of the state at the start of round t (rounds are 0,1,...,T-1). -/
noncomputable def stateDist (M : Machine n) (ℓ : ℕ → Fin n → Bool) : ℕ → PMF M.S
  | 0 => M.init
  | t + 1 => (stateDist M ℓ t).bind fun s => (M.act t s).bind fun a => M.next t s a (ℓ t a)

/-- Distribution of the arm pulled in round t. -/
noncomputable def armDist (M : Machine n) (ℓ : ℕ → Fin n → Bool) (t : ℕ) : PMF (Fin n) :=
  (stateDist M ℓ t).bind (M.act t)

def lossR (b : Bool) : ℝ := if b then 1 else 0

/-- Expected loss of the machine in round t. Finite sum over `Fin n`, no tsum, no ⊤. -/
noncomputable def expLoss (M : Machine n) (ℓ : ℕ → Fin n → Bool) (t : ℕ) : ℝ :=
  ∑ a : Fin n, (armDist M ℓ t a).toReal * lossR (ℓ t a)

/-- The reference target: minimax-optimal O~(sqrt(nT)) regret with polylog(nT) bits of memory. -/
def RefTarget : Prop :=
  ∃ C : ℝ, ∃ k : ℕ, 0 < C ∧
    ∀ n T : ℕ, 1 ≤ n → n ≤ T →
      ∃ M : Machine n,
        Real.logb 2 (Fintype.card M.S) ≤ C * (Real.log (n * T)) ^ k ∧
        ∀ ℓ : ℕ → Fin n → Bool, ∀ i : Fin n,
          (∑ t ∈ Finset.range T, expLoss M ℓ t) - ∑ t ∈ Finset.range T, lossR (ℓ t i)
            ≤ C * Real.sqrt (n * T) * (Real.log (n * T)) ^ k

/-! Sanity checks on the reference itself. -/

/-- Sanity 1: per-round expected loss is at most 1 (no junk from toReal: PMF values are finite). -/
theorem expLoss_le_one (M : Machine n) (ℓ : ℕ → Fin n → Bool) (t : ℕ) : expLoss M ℓ t ≤ 1 := by
  unfold expLoss
  calc ∑ a : Fin n, (armDist M ℓ t a).toReal * lossR (ℓ t a)
      ≤ ∑ a : Fin n, (armDist M ℓ t a).toReal := by
        apply Finset.sum_le_sum; intro a _
        have h0 : 0 ≤ (armDist M ℓ t a).toReal := ENNReal.toReal_nonneg
        unfold lossR; split_ifs <;> nlinarith
    _ = 1 := by
        have := (armDist M ℓ t).tsum_coe
        rw [tsum_fintype] at this
        rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top _ a), this, ENNReal.toReal_one]

/-- The one-state machine that always pulls arm `b`. -/
noncomputable def constMachine (b : Fin n) : Machine n where
  S := Unit
  init := PMF.pure ()
  act := fun _ _ => PMF.pure b
  next := fun _ _ _ _ => PMF.pure ()

theorem expLoss_const (b : Fin n) (ℓ : ℕ → Fin n → Bool) (t : ℕ) :
    expLoss (constMachine b) ℓ t = lossR (ℓ t b) := by
  unfold expLoss armDist
  rw [Finset.sum_eq_single b]
  · simp [constMachine, PMF.pure_apply]
  · intro a _ hab; simp [constMachine, PMF.pure_apply, hab]
  · simp

/-- Sanity 2: the quantifier order matters. If the machine were allowed to depend on the loss
sequence (∀ ℓ ∃ M), zero regret would be trivial: pull the best arm. -/
theorem swapped_trivial : ∀ n T : ℕ, 1 ≤ n → ∀ ℓ : ℕ → Fin n → Bool, ∃ M : Machine n,
    ∀ i : Fin n,
      (∑ t ∈ Finset.range T, expLoss M ℓ t) - ∑ t ∈ Finset.range T, lossR (ℓ t i) ≤ 0 := by
  intro n T hn ℓ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin n => ∑ t ∈ Finset.range T, lossR (ℓ t i)) Finset.univ_nonempty
  refine ⟨constMachine b, fun i => ?_⟩
  simp only [expLoss_const]
  linarith [hb i (Finset.mem_univ _)]

end AuditRef
