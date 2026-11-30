import Pool.P0129.ProbeCost

/-!
# Tests for P0129

* `P0`: a probe alive in every round, gap `1`, played on the `true` coin of a fair coin. Its rate is `1/2`
  (`rate_P0`, `HasRate`), its alive gap after `t` rounds is `t` (`runSum_ag_P0`), and the identity gives an expected probing
  cost of exactly `T/2` (`cost_P0`).
* Negative control (`cost_P0_ne_alive_rounds`): the probing cost is NOT the number of alive rounds (`1` after one
  round): the factor `x` is really there.
* `bound_P0`: a degenerate satisfiability check of `probe_cost_le` (good event `True`, `Ψ = t`; it gives `x·(T+1)`,
  weaker than the trivial `x·T`).
* `P1`: a probe alive in rounds `0` and `1` that rule (b′) (threshold `2`, exact estimate) kills after round `1`;
  `halive_P1` instantiates `halive_of_rule`. **`cost_P1_le`** (informative): `probe_cost_le` with the bounded
  `Ψ = 2` gives expected probing cost `≤ 3/2` for EVERY horizon `T`.
* `P2`, `rate_P2` (moving slot): a probe whose slot event alternates with the round (`true` coin in even rounds,
  `false` coin in odd rounds) still has rate `1/2` after every past, so the identity applies (`cost_P2`).
-/

namespace Pool.P0129.Tests

open Pool.P0092 Pool.P0129 Pool.P0092.Tests

/-- Always alive, gap `1`, played on `true`. -/
def P0 : Probe Bool where
  alive := fun _ _ => true
  g := fun _ _ => 1
  hit := fun _ _ z => z

theorem half_nn : (1 : NNReal) - 1 / 2 = 1 / 2 := by
  rw [show (1 : NNReal) = 1 / 2 + 1 / 2 by rw [add_halves]]
  simp

theorem fair_true : (fair true).toReal = 1 / 2 := by
  simp only [fair, PMF.bernoulli_apply, cond_true]; norm_num

theorem fair_false : (fair false).toReal = 1 / 2 := by
  simp only [fair, PMF.bernoulli_apply, cond_false, half_nn]; norm_num

theorem rate_P0 : HasRate fair P0 (1 / 2) := by
  intro s ω'
  simp only [P0, Fintype.sum_bool, fair_true, fair_false, if_true, Bool.false_eq_true, if_false]
  norm_num

theorem runSum_ag_P0 : ∀ t (ω : Fin t → Bool), runSum (ag P0) t ω = t := by
  intro t
  induction t with
  | zero => intro ω; simp [runSum]
  | succ t ih =>
    intro ω
    have h := ih (Fin.init ω)
    simp only [runSum, ag, P0, if_true] at h ⊢
    rw [h]; push_cast; ring

theorem expect_const (t : ℕ) (c : ℝ) : expect fair t (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, sum_wgt, one_mul]

theorem cost_P0 (T : ℕ) : expect fair T (runSum (pc P0) T) = T / 2 := by
  rw [probe_cost_identity fair P0 rate_P0]
  rw [show (runSum (ag P0) T) = fun _ => (T : ℝ) from funext (runSum_ag_P0 T), expect_const]
  ring

/-- Negative control: after one round the expected probing cost is `1/2`, not the `1` alive round. -/
theorem cost_P0_ne_alive_rounds : expect fair 1 (runSum (pc P0) 1) ≠ 1 := by
  rw [cost_P0]; norm_num

/-- `probe_cost_le` with the always-true good event and `Ψ t = t`: a degenerate satisfiability check only
(it gives `x·(T+1)`, weaker than the trivial `x·T`). -/
theorem bound_P0 (T : ℕ) :
    expect fair T (runSum (pc P0) T) ≤
      1 / 2 * expect fair T (fun ω => if (fun (_ : ℕ) (_ : Fin _ → Bool) => True) T ω then
        (fun (t : ℕ) (_ : Fin t → Bool) => (t : ℝ)) T ω + 1 else (T : ℝ)) :=
  probe_cost_le fair P0 rate_P0 T (fun _ _ => True) (fun t _ => (t : ℝ))
    (fun _ _ _ _ => trivial) (fun t _ _ => by push_cast; linarith) (fun _ => by norm_num)
    (fun t ω _ _ => by rw [runSum_ag_P0]) (fun _ _ => by simp [P0])

/-- A probe alive in rounds `0` and `1`, killed by rule (b′) after round `1` (threshold `Λ = 2`, exact estimate:
the estimate after round `0` is `1 < 2`, after round `1` it is `2`, not `< 2`). -/
def P1 : Probe Bool where
  alive := fun s _ => decide (s < 2)
  g := fun _ _ => 1
  hit := fun _ _ z => z

theorem halive_P1 :
    ∀ t (ω : Fin t → Bool), True → P1.alive t ω → runSum (ag P1) t ω ≤ (fun _ _ => (2 : ℝ)) t ω :=
  halive_of_rule P1 (fun _ _ => True) (fun _ _ => 2)
    (fun t ω => runSum (ag P1) (t + 1) ω) (fun _ _ => 2) (fun _ _ => 0)
    (fun t ω z ha hp => by
      simp only [P1, decide_eq_true_eq] at ha hp
      have : t = 0 := by omega
      subst this
      simp [runSum, ag, P1])
    (fun t ω z ha hp => by simp only [P1, decide_eq_true_eq] at ha hp; omega)
    (fun _ _ _ _ => by simp)
    (fun _ _ _ => by norm_num)
    (fun _ _ => by norm_num)

theorem rate_P1 : HasRate fair P1 (1 / 2) := by
  intro s ω'
  simp only [P1, Fintype.sum_bool, fair_true, fair_false, if_true, Bool.false_eq_true, if_false]
  norm_num

/-- **Informative instance**: with the bounded `Ψ = 2` given by the rule, the expected probing cost of `P1` is at
most `x·3 = 3/2` at every horizon `T` (the trivial bound is `x·T`). -/
theorem cost_P1_le (T : ℕ) : expect fair T (runSum (pc P1) T) ≤ 3 / 2 := by
  have h := probe_cost_le fair P1 rate_P1 T (fun _ _ => True) (fun _ _ => (2 : ℝ))
    (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (fun _ => by norm_num) halive_P1
    (fun _ _ => by simp [P1])
  simp only [if_true] at h
  rw [expect_const] at h
  linarith

/-- A probe whose slot event moves with the round: the `true` coin in even rounds, the `false` coin in odd rounds. -/
def P2 : Probe Bool where
  alive := fun _ _ => true
  g := fun _ _ => 1
  hit := fun s _ z => if s % 2 = 0 then z else !z

theorem rate_P2 : HasRate fair P2 (1 / 2) := by
  intro s ω'
  simp only [P2, Fintype.sum_bool, fair_true, fair_false]
  split_ifs <;> simp_all <;> norm_num

theorem runSum_ag_P2 : ∀ t (ω : Fin t → Bool), runSum (ag P2) t ω = t := by
  intro t
  induction t with
  | zero => intro ω; simp [runSum]
  | succ t ih =>
    intro ω
    have h := ih (Fin.init ω)
    simp only [runSum, ag, P2, if_true] at h ⊢
    rw [h]; push_cast; ring

theorem cost_P2 (T : ℕ) : expect fair T (runSum (pc P2) T) = T / 2 := by
  rw [probe_cost_identity fair P2 rate_P2]
  rw [show (runSum (ag P2) T) = fun _ => (T : ℝ) from funext (runSum_ag_P2 T), expect_const]
  ring

end Pool.P0129.Tests
