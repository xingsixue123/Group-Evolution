import Pool.P0001.Model

/-!
# Expectations along the run of a machine, and the drift (potential) method

Generic tools for regret upper bounds in the model of `Pool.P0001`, where the law of the state at
round `t` is the forward recursion `Machine.stateDist`.

* `pexp μ f`: the expectation `∑ a, μ a * f a` of `f` under a PMF on a finite type (a real number).
* `pexp_stateDist_succ`: one step of the recursion for expectations,
  `E_{t+1}[f] = E_t[ E_{a ∼ act t s}[ E_{s' ∼ next t s a (ℓ t a)}[f s'] ] ]`.
* `expLoss_eq_pexp`: the expected loss at round `t` as an expectation over the state at round `t`.
* `stateDist_support_of_invariant`: an invariant preserved by the transitions holds on the support
  of every `stateDist ℓ t` (so drift conditions only need to hold on reachable states).
* `sum_expLoss_le_of_drift` (**drift lemma**): if on reachable states
  `E_a[loss + E[V (t+1) s']] ≤ V t s + δ t`, then
  `∑_{t<T} expLoss ℓ t ≤ E_0[V 0] − E_T[V T] + ∑_{t<T} δ t`.
* `pexp_stateDist_eq_of_step`: the exact (martingale) version, for unbiasedness arguments.
* `regret_le_of_forall_arm`: a bound on `∑ expLoss − cumLoss i` for every arm `i` bounds the regret.
-/

open scoped ENNReal Pool.P0001

namespace Pool.P0013

open Pool.P0001 Finset

/-- Expectation of `f` under a PMF on a finite type, as a finite real sum. -/
noncomputable def pexp {α : Type} [Fintype α] (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a, (μ a).toReal * f a

section pexp

variable {α β : Type} [Fintype α] [Fintype β]

lemma pexp_bind (μ : PMF α) (κ : α → PMF β) (f : β → ℝ) :
    pexp (μ.bind κ) f = pexp μ (fun a => pexp (κ a) f) := by
  unfold pexp
  have h : ∀ b, ((μ.bind κ) b).toReal = ∑ a, (μ a).toReal * (κ a b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_fintype (L := .unconditional _),
      ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    simp only [ENNReal.toReal_mul]
  simp_rw [h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma pexp_toReal_sum (μ : PMF α) : ∑ a, (μ a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top _ a),
    ← tsum_fintype (L := .unconditional _) (fun a => μ a), PMF.tsum_coe, ENNReal.toReal_one]

lemma pexp_const (μ : PMF α) (c : ℝ) : pexp μ (fun _ => c) = c := by
  unfold pexp
  rw [← Finset.sum_mul, pexp_toReal_sum, one_mul]

lemma pexp_add (μ : PMF α) (f g : α → ℝ) :
    pexp μ (fun a => f a + g a) = pexp μ f + pexp μ g := by
  unfold pexp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma pexp_sub (μ : PMF α) (f g : α → ℝ) :
    pexp μ (fun a => f a - g a) = pexp μ f - pexp μ g := by
  unfold pexp
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma pexp_mul_left (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    pexp μ (fun a => c * f a) = c * pexp μ f := by
  unfold pexp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma pexp_mono (μ : PMF α) {f g : α → ℝ} (h : ∀ a, μ a ≠ 0 → f a ≤ g a) :
    pexp μ f ≤ pexp μ g := by
  unfold pexp
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : μ a = 0
  · simp [ha]
  · exact mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg

lemma pexp_congr (μ : PMF α) {f g : α → ℝ} (h : ∀ a, μ a ≠ 0 → f a = g a) :
    pexp μ f = pexp μ g :=
  le_antisymm (pexp_mono μ fun a ha => (h a ha).le) (pexp_mono μ fun a ha => (h a ha).ge)

end pexp

variable {n : ℕ}

/-- One step of the forward recursion, for expectations. -/
lemma pexp_stateDist_succ (M : Machine n) (ℓ : LossSeq n) (t : ℕ) (f : M.State → ℝ) :
    pexp (M.stateDist ℓ (t + 1)) f =
      pexp (M.stateDist ℓ t) fun s => pexp (M.act t s) fun a => pexp (M.next t s a (ℓ t a)) f := by
  rw [Machine.stateDist, pexp_bind]
  congr 1
  funext s
  rw [pexp_bind]

lemma expLoss_eq_pexp (M : Machine n) (ℓ : LossSeq n) (t : ℕ) :
    M.expLoss ℓ t = pexp (M.stateDist ℓ t) fun s => pexp (M.act t s) fun a => ((ℓ t a).toNat : ℝ) := by
  rw [Machine.expLoss, Machine.armDist, ← pexp_bind]
  rfl

/-- An invariant `P` holds on the support of the state distribution at every round, if it holds
on the support of `init` and every transition from a state satisfying `P t` lands in `P (t + 1)`. -/
lemma stateDist_support_of_invariant (M : Machine n) (ℓ : LossSeq n) (P : ℕ → M.State → Prop)
    (h0 : ∀ s, M.init s ≠ 0 → P 0 s)
    (hstep : ∀ t s, P t s → ∀ a, M.act t s a ≠ 0 → ∀ s', M.next t s a (ℓ t a) s' ≠ 0 → P (t + 1) s') :
    ∀ t s, M.stateDist ℓ t s ≠ 0 → P t s := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro s' hs'
    rw [Machine.stateDist] at hs'
    rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hs'
    obtain ⟨s, hs, hs2⟩ := hs'
    rw [PMF.mem_support_bind_iff] at hs2
    obtain ⟨a, ha, ha2⟩ := hs2
    exact hstep t s (ih s hs) a ha s' ha2

/-- **Drift lemma.** If, on the reachable states (an invariant `P`), the expected loss of the round
plus the expected next potential is at most the current potential plus `δ t`, then the total
expected loss is at most the initial expected potential, minus the final one, plus `∑ δ`. -/
theorem sum_expLoss_le_of_drift (M : Machine n) (ℓ : LossSeq n) (T : ℕ)
    (P : ℕ → M.State → Prop) (hP : ∀ t s, M.stateDist ℓ t s ≠ 0 → P t s)
    (V : ℕ → M.State → ℝ) (δ : ℕ → ℝ)
    (hdrift : ∀ t < T, ∀ s, P t s →
      pexp (M.act t s) (fun a => ((ℓ t a).toNat : ℝ) + pexp (M.next t s a (ℓ t a)) (V (t + 1)))
        ≤ V t s + δ t) :
    ∑ t ∈ range T, M.expLoss ℓ t ≤
      pexp (M.stateDist ℓ 0) (V 0) - pexp (M.stateDist ℓ T) (V T) + ∑ t ∈ range T, δ t := by
  induction T with
  | zero => simp
  | succ T ih =>
    have ih' := ih fun t ht s hs => hdrift t (by omega) s hs
    have key : M.expLoss ℓ T + pexp (M.stateDist ℓ (T + 1)) (V (T + 1)) ≤
        pexp (M.stateDist ℓ T) (V T) + δ T := by
      rw [expLoss_eq_pexp, pexp_stateDist_succ, ← pexp_add]
      calc pexp (M.stateDist ℓ T) (fun s => pexp (M.act T s) (fun a => ((ℓ T a).toNat : ℝ)) +
              pexp (M.act T s) fun a => pexp (M.next T s a (ℓ T a)) (V (T + 1)))
          = pexp (M.stateDist ℓ T) (fun s => pexp (M.act T s) (fun a => ((ℓ T a).toNat : ℝ) +
              pexp (M.next T s a (ℓ T a)) (V (T + 1)))) := by
            congr 1; funext s; rw [pexp_add]
        _ ≤ pexp (M.stateDist ℓ T) (fun s => V T s + δ T) :=
            pexp_mono _ fun s hs => hdrift T (by omega) s (hP T s hs)
        _ = pexp (M.stateDist ℓ T) (V T) + δ T := by rw [pexp_add, pexp_const]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- Exact version (for unbiasedness arguments): if the expected next value of `g` equals the
current value plus `e t` on reachable states, then the expectation of `g T` is the initial
expectation plus `∑ e`. -/
theorem pexp_stateDist_eq_of_step (M : Machine n) (ℓ : LossSeq n) (T : ℕ)
    (P : ℕ → M.State → Prop) (hP : ∀ t s, M.stateDist ℓ t s ≠ 0 → P t s)
    (g : ℕ → M.State → ℝ) (e : ℕ → ℝ)
    (hstep : ∀ t < T, ∀ s, P t s →
      pexp (M.act t s) (fun a => pexp (M.next t s a (ℓ t a)) (g (t + 1))) = g t s + e t) :
    pexp (M.stateDist ℓ T) (g T) = pexp (M.stateDist ℓ 0) (g 0) + ∑ t ∈ range T, e t := by
  induction T with
  | zero => simp
  | succ T ih =>
    have ih' := ih fun t ht s hs => hstep t (by omega) s hs
    rw [pexp_stateDist_succ, Finset.sum_range_succ]
    have : pexp (M.stateDist ℓ T) (fun s => pexp (M.act T s) fun a => pexp (M.next T s a (ℓ T a))
        (g (T + 1))) = pexp (M.stateDist ℓ T) (fun s => g T s + e T) :=
      pexp_congr _ fun s hs => hstep T (by omega) s (hP T s hs)
    rw [this, pexp_add, pexp_const, ih']
    ring

lemma pexp_stateDist_zero (M : Machine n) (ℓ : LossSeq n) (f : M.State → ℝ) :
    pexp (M.stateDist ℓ 0) f = pexp M.init f := rfl

/-- A bound on the expected loss relative to every single arm bounds the regret. -/
theorem regret_le_of_forall_arm [NeZero n] (M : Machine n) (ℓ : LossSeq n) (T : ℕ) (B : ℝ)
    (h : ∀ i, ∑ t ∈ range T, M.expLoss ℓ t ≤ cumLoss ℓ T i + B) : regret M ℓ T ≤ B := by
  obtain ⟨i, hi⟩ := exists_bestLoss_eq ℓ T
  rw [regret, hi]
  linarith [h i]

end Pool.P0013
