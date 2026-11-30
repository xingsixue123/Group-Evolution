import Pool.P0147.Proof

/-!
# Tests for P0147
-/

open Pool.P0001 Pool.P0015

namespace Pool.P0147.Tests

/-- Positive control: the explicit learners at `n = T = 2` (the `n ≥ 2` branch, P0128's machine). -/
example : ∃ A : QMachine 2 1, Pool.P0027.PlayBlind A ∧
    A.memBits ≤ 10 ^ 27 * Real.log ((2 : ℕ) * (2 : ℕ)) ^ 26 ∧
    ∀ ℓ : LossSeq 2, A.regret ℓ 2 ≤ 10 ^ 30 * Real.sqrt ((2 : ℕ) * (2 : ℕ)) * Real.log ((2 : ℕ) * (2 : ℕ)) ^ 27 :=
  foLearners 2 2 (by norm_num) le_rfl

/-- Positive control: the `n = 1` branch (one-state machine, regret `0`, memory `0`). -/
example : (triv1 1).memBits = 0 := triv1_memBits 1

/-- P0027's hypothesis and conclusion. -/
example : Pool.P0027.PlayBlindLearners := playBlindLearners
example : Pool.P0027.ProbeRate := probeRate

/-- A machine whose update stores the played arm's bit. -/
noncomputable def peek : QMachine 2 1 where
  State := Bool
  init := PMF.pure false
  act _ _ := PMF.pure (0, fun _ => 0)
  next _ _ _ o := PMF.pure o.1

/-- Negative control: `PlayBlind` rules out reading the played arm's bit. -/
example : ¬ Pool.P0027.PlayBlind peek := by
  intro h
  have := h 0 false (0, fun _ => 0) true false (fun _ => false)
  have h2 : (PMF.pure true : PMF Bool) true = (PMF.pure false : PMF Bool) true := by
    simpa [peek] using congrArg (fun μ : PMF Bool => μ true) this
  simp at h2

open Pool.P0147.Par in
/-- The P0128 machine at the concrete parameters is play-blind. -/
example : Pool.P0027.PlayBlind
    (Pool.P0128.fom (pF 2 2 (ηF 2 2)) (Pool.P0121.TPar.ps_mem 2) (Pool.P0121.TPar.qp_mem 2 2)).toQ :=
  Pool.P0128.playBlind_fom _ _ _

open Classical Pool.P0147.Par in
/-- The concrete machine's regret bound at `n = 2`, `T = 4`. -/
example (ℓ : LossSeq 2) :
    (Pool.P0128.fom (pF 2 4 (ηF 2 4)) (Pool.P0121.TPar.ps_mem 2) (Pool.P0121.TPar.qp_mem 2 4)).toQ.regret ℓ 4 ≤
      10 ^ 30 * Real.sqrt ((2 : ℕ) * (4 : ℕ)) * Real.log ((2 : ℕ) * (4 : ℕ)) ^ 27 :=
  Final.regret_final (by norm_num) (by norm_num) ℓ

end Pool.P0147.Tests
