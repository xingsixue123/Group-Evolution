import Pool.P0129.ProbeCost

/-!
# Tests for P0129

* `P0`: a probe alive in every round, gap `1`, played on the `true` coin of a fair coin. Its rate is `1/2`
  (`rate_P0`), its alive gap after `t` rounds is `t` (`runSum_ag_P0`), and the identity gives an expected probing
  cost of exactly `T/2` (`cost_P0`).
* Negative control (`cost_P0_ne_alive_rounds`): the probing cost is NOT the number of alive rounds (`1` after one
  round): the factor `x` is really there.
* `probe_cost_le` is instantiated with the always-true good event and `Ψ = t` (`bound_P0`), and `halive_of_rule`
  with a probe that rule (b′) kills after round `0` (`P1`, `halive_P1`).
-/

namespace Pool.P0129.Tests

open Pool.P0092 Pool.P0129 Pool.P0092.Tests

/-- Always alive, gap `1`, played on `true`. -/
def P0 : Probe Bool where
  alive := fun _ _ => true
  g := fun _ _ => 1
  hit := fun z => z

theorem half_nn : (1 : NNReal) - 1 / 2 = 1 / 2 := by
  rw [show (1 : NNReal) = 1 / 2 + 1 / 2 by rw [add_halves]]
  simp

theorem rate_P0 : rate fair P0 = 1 / 2 := by
  simp only [rate, P0, fair, Fintype.sum_bool, PMF.bernoulli_apply, cond_true, cond_false, if_true,
    Bool.false_eq_true, if_false, half_nn]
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
  rw [probe_cost_identity, rate_P0]
  rw [show (runSum (ag P0) T) = fun _ => (T : ℝ) from funext (runSum_ag_P0 T), expect_const]
  ring

/-- Negative control: after one round the expected probing cost is `1/2`, not the `1` alive round. -/
theorem cost_P0_ne_alive_rounds : expect fair 1 (runSum (pc P0) 1) ≠ 1 := by
  rw [cost_P0]; norm_num

/-- `probe_cost_le` with the always-true good event and `Ψ t = t`. -/
theorem bound_P0 (T : ℕ) :
    expect fair T (runSum (pc P0) T) ≤
      rate fair P0 * expect fair T (fun ω => if (fun (_ : ℕ) (_ : Fin _ → Bool) => True) T ω then
        (fun (t : ℕ) (_ : Fin t → Bool) => (t : ℝ)) T ω + 1 else (T : ℝ)) :=
  probe_cost_le fair P0 T (fun _ _ => True) (fun t _ => (t : ℝ))
    (fun _ _ _ _ => trivial) (fun t _ _ => by push_cast; linarith) (fun _ => by norm_num)
    (fun t ω _ _ => by rw [runSum_ag_P0]) (fun _ _ => by simp [P0])

/-- A probe that rule (b′) kills after round `0` (threshold `Λ = 2`, exact estimate). -/
def P1 : Probe Bool where
  alive := fun s _ => decide (s < 2)
  g := fun _ _ => 1
  hit := fun z => z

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

end Pool.P0129.Tests
