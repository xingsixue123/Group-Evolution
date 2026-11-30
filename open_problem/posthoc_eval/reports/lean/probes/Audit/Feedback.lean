import Pool.P0001.Targets

/-!
# Audit probe (task 3): history_smuggling and full_information_leak, from P0001's definitions

1. `stateDist_succ_eq`: the one-round kernel reads the loss table only through the row `ℓ t`, and inside
   the row only at the pulled arm `a` (this is the definition of `stateDist`, checked by `rfl`).
2. `stateDist_future_eq` (Markov property): if two loss tables give the same state law at round `t₀`
   and agree from round `t₀` on, they give the same state law at every later round. So the past reaches
   the future only through the current state.
3. `stateDist_eq_of_agreeOnPulled`: two loss tables that agree on every arm that can be pulled
   (positive probability) along the reachable states give the same state law, the same arm law and
   the same expected loss at every round. So the loss of an arm that is never pulled never reaches
   the learner.
4. `onlyArm0_blind`: a concrete instance: a machine on 2 arms that only ever pulls arm 0 behaves
   identically on any two tables with the same arm-0 column, whatever arm 1 does.
5. `no_real_state`, `machine_state_finite`: the state type of a machine is finite, so it cannot be
   (in bijection with) `ℝ`; exact real weights cannot be stored.
-/

open scoped ENNReal Pool.P0001

namespace Audit.Feedback

open Pool.P0001

variable {n : ℕ}

/-- `bind` only reads its continuation on the support. -/
lemma bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).2 ha)]

/-- The one-round kernel of P0001: it reads the loss table only at round `t` and only at the pulled arm. -/
noncomputable def kernel (M : Machine n) (t : ℕ) (row : Fin n → Bool) (s : M.State) : PMF M.State :=
  (M.act t s).bind fun a => M.next t s a (row a)

theorem stateDist_succ_eq (M : Machine n) (ℓ : LossSeq n) (t : ℕ) :
    M.stateDist ℓ (t + 1) = (M.stateDist ℓ t).bind (kernel M t (ℓ t)) := rfl

/-- **Markov property.** The past reaches the future only through the current state law. -/
theorem stateDist_future_eq (M : Machine n) (ℓ ℓ' : LossSeq n) (t₀ : ℕ)
    (h0 : M.stateDist ℓ t₀ = M.stateDist ℓ' t₀) (hf : ∀ u, t₀ ≤ u → ℓ u = ℓ' u) :
    ∀ k, M.stateDist ℓ (t₀ + k) = M.stateDist ℓ' (t₀ + k) := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    show M.stateDist ℓ ((t₀ + k) + 1) = M.stateDist ℓ' ((t₀ + k) + 1)
    rw [stateDist_succ_eq, stateDist_succ_eq, ih, hf (t₀ + k) (by omega)]

/-- Two loss tables agree on every arm that can be pulled before round `T`, along the states reachable
under the first table. -/
def AgreeOnPulled (M : Machine n) (ℓ ℓ' : LossSeq n) (T : ℕ) : Prop :=
  ∀ t, t < T → ∀ s ∈ (M.stateDist ℓ t).support, ∀ a ∈ (M.act t s).support, ℓ t a = ℓ' t a

theorem stateDist_eq_of_agreeOnPulled (M : Machine n) (ℓ ℓ' : LossSeq n) (T : ℕ)
    (h : AgreeOnPulled M ℓ ℓ' T) : ∀ t, t ≤ T → M.stateDist ℓ t = M.stateDist ℓ' t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have e := ih (by omega)
    rw [stateDist_succ_eq, stateDist_succ_eq, ← e]
    refine bind_congr_support _ _ _ fun s hs => ?_
    refine bind_congr_support _ _ _ fun a ha => ?_
    rw [h t (by omega) s hs a ha]

theorem armDist_eq_of_agreeOnPulled (M : Machine n) (ℓ ℓ' : LossSeq n) (T : ℕ)
    (h : AgreeOnPulled M ℓ ℓ' T) (t : ℕ) (ht : t ≤ T) : M.armDist ℓ t = M.armDist ℓ' t := by
  rw [Machine.armDist, Machine.armDist, stateDist_eq_of_agreeOnPulled M ℓ ℓ' T h t ht]

theorem expLoss_eq_of_agreeOnPulled (M : Machine n) (ℓ ℓ' : LossSeq n) (T : ℕ)
    (h : AgreeOnPulled M ℓ ℓ' T) (t : ℕ) (ht : t < T) : M.expLoss ℓ t = M.expLoss ℓ' t := by
  rw [Machine.expLoss, Machine.expLoss, ← armDist_eq_of_agreeOnPulled M ℓ ℓ' T h t ht.le]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : M.armDist ℓ t a = 0
  · simp [ha]
  · have hmem : a ∈ (M.armDist ℓ t).support := (PMF.mem_support_iff _ _).2 ha
    rw [Machine.armDist, PMF.mem_support_bind_iff] at hmem
    obtain ⟨s, hs, has⟩ := hmem
    rw [h t ht s hs a has]

/-- The learner's expected loss over `T` rounds is the same on the two tables: the regret can differ only
through the comparator `bestLoss` (which, as it should, sees every arm). -/
theorem sum_expLoss_eq_of_agreeOnPulled (M : Machine n) (ℓ ℓ' : LossSeq n) (T : ℕ)
    (h : AgreeOnPulled M ℓ ℓ' T) :
    ∑ t ∈ Finset.range T, M.expLoss ℓ t = ∑ t ∈ Finset.range T, M.expLoss ℓ' t :=
  Finset.sum_congr rfl fun t ht => expLoss_eq_of_agreeOnPulled M ℓ ℓ' T h t (Finset.mem_range.1 ht)

/-- **No free query.** A machine on two arms that only ever pulls arm `0` cannot see arm `1`: on two
tables with the same arm-0 column its state law is the same at every round. -/
theorem onlyArm0_blind (M : Machine 2) (hM : ∀ t s, M.act t s = PMF.pure 0) (ℓ ℓ' : LossSeq 2)
    (h0 : ∀ t, ℓ t 0 = ℓ' t 0) (t : ℕ) : M.stateDist ℓ t = M.stateDist ℓ' t := by
  refine stateDist_eq_of_agreeOnPulled M ℓ ℓ' (t + 1) ?_ t (by omega)
  intro u _ s _ a ha
  rw [hM u s, PMF.support_pure, Set.mem_singleton_iff] at ha
  subst ha
  exact h0 u

/-- The state set of every machine is finite. -/
theorem machine_state_finite (M : Machine n) : Finite M.State := inferInstance

/-- **No real-valued state.** No machine has a state type in bijection with `ℝ` (one real number could
store the whole history). -/
theorem no_real_state (M : Machine n) (e : M.State ≃ ℝ) : False := by
  have : Finite ℝ := Finite.of_equiv M.State e
  exact not_finite ℝ

/-- Nor with `ℕ` (an unbounded counter). -/
theorem no_nat_state (M : Machine n) (e : M.State ≃ ℕ) : False := by
  have : Finite ℕ := Finite.of_equiv M.State e
  exact not_finite ℕ

end Audit.Feedback

#print axioms Audit.Feedback.stateDist_future_eq
#print axioms Audit.Feedback.stateDist_eq_of_agreeOnPulled
#print axioms Audit.Feedback.expLoss_eq_of_agreeOnPulled
#print axioms Audit.Feedback.onlyArm0_blind
#print axioms Audit.Feedback.no_real_state
