# P0047: lemma — IX one-sided concentration on the state law of P0001 machines: the implicit-exploration estimate of an arm overestimates its cumulative loss by more than log(1/δ)/(2γ) w.p. ≤ δ, whatever the adaptive sampling

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: IX one-sided concentration on the state law of P0001 machines: the implicit-exploration estimate of an arm overestimates its cumulative loss by more than log(1/δ)/(2γ) w.p. ≤ δ, whatever the adaptive sampling
tags: concentration, exploration, infrastructure, upper-bound
depends: P0023, P0012, P0001

**Limitations up front:** a concentration statement for one fixed arm, one fixed IX parameter γ and **one fixed
horizon T**. It is not an anytime bound: a guarantee for all t ≤ T at once, or for several arms, needs a union bound,
which is not provided. In the main theorem `ix_concentration`, the user supplies a process `Z` that is a function of
the state. For a general machine, that hypothesis is met through the trajectory ghost of `Trajectory.lean`, and the
bound is then stated on the augmented machine, which has the same arm law and regret as the original. It proves no
regret bound by itself.

**Results** (`Pool/P0047/IX.lean`)
- `Pool.P0047.ix_step` (one round, real numbers). For a loss ℓ ∈ [0,1], sampling probability p ∈ (0,1] and γ > 0:
  `p·exp(2γℓ/(p+γ)) + (1 − p) ≤ exp(2γℓ)`, i.e. `E exp(2γ ℓ̂) ≤ exp(2γ ℓ)` for the IX estimate
  `ℓ̂ = ℓ·1[sampled]/(p+γ)` (Neu 2015, Lemma 1, one round). The proof goes through
  `Pool.P0047.exp_ix_le`: `exp(2γℓ/(p+γ)) ≤ 1 + 2γℓ/p`, via Mathlib's `Real.le_log_one_add_of_nonneg`.
- `Pool.P0047.ixIncr`: the IX increment `2γ(ℓ̂_t(i) − ℓ_t(i))` of arm `i` when arm `a` is pulled at round `t` in state
  `s`. The sampling probability is `p = (M.act t s i).toReal`.
- `Pool.P0047.sum_act_exp_ixIncr_le`: `Σ_a act(a)·exp(ixIncr a) ≤ 1`. This is the exponential-supermartingale step. It
  also covers `p = 0`, where the estimate is 0.
- `Pool.P0047.ix_concentration` (main). Let `Z` start at `≤ 0` on the support of the initial law. Suppose that, along
  every transition of positive probability from a reachable state, `Z` increases by exactly `ixIncr`. Then for δ > 0:

    `probGe M ℓ T (Z T) (log(1/δ)) ≤ δ`.

  That is, `P(Σ_{t<T} (ℓ̂_t(i) − ℓ_t(i)) ≥ log(1/δ)/(2γ)) ≤ δ` for any machine, i.e. for any adaptive sampling
  probabilities.

**Any machine, via a finite trajectory ghost** (`Pool/P0047/Trajectory.lean`)
- `Pool.P0047.trajMachine M T`: `M` augmented (P0023 `augment`) with the finite ghost
  `Fin T → Option (M.State × Fin n)`. At each round t < T it records (state, pulled arm).
- `Pool.P0047.ixSum M ℓ γ i T t`: `Σ_{r<t} 2γ(ℓ̂_r(i) − ℓ_r(i))`, read from the recorded trajectory.
- `Pool.P0047.ix_concentration_traj`: for **every** machine `M`, loss sequence, arm `i`, horizon `T` and γ, δ > 0:
  `probGe (trajMachine M T) ℓ T (ixSum M ℓ γ i T T) (log(1/δ)) ≤ δ`. There is no hypothesis on `Z`; the
  state-determines-`Z` condition of `ix_concentration` is discharged by `Pool.P0047.ixSum_succ` and
  `Pool.P0047.trajMachine_next_ghost`.
- `Pool.P0047.trajMachine_armDist` and `Pool.P0047.trajMachine_regret`: the augmented machine has the same arm law at
  every round and the same regret as `M`, so the bound concerns the original sampling process.

**Why it matters.** Several designs need a one-sided-safe estimate whose overestimation does not depend on how rarely
the arm is sampled:
- P0024 §2 (certificates with pessimistic or one-sided estimates);
- P0029 Design D (rule (b) and covers);
- P0036 §2 (decayed member rates);
- P0020/P0043 (high-probability fixed-share EXP3-IX certificates).

The IX estimate is the standard choice, and this is its concentration, kernel-checked on P0001's state law. Together
with P0039 (Freedman, for the lower tail of unbiased estimates) and P0023 (Azuma), it covers the concentration
needs listed in those notes for a single arm. Union bounds over arms and intervals are left to the user.

**Tests** (`Pool/P0047/Tests.lean`)
- `Pool.P0047.ix_step_instance`: a numeric instance of the one-step bound.
- `Pool.P0047.ix_concentration_nonvacuous`: the hypotheses are satisfiable by a machine with genuine randomness
  (two arms pulled uniformly, the state records the last arm, arm 0 has loss 1 on round 0). There, Z after round 0 is
  the IX increment of the pulled arm: positive if arm 0 was pulled, negative otherwise.
- `Pool.P0047.ix_concentration_traj_T2`: the general corollary at horizon T = 2 on the same machine.
- `Pool.P0047.ixSum_two_rounds`: on a ghost that recorded (s₀, a₀) at round 0 and (s₁, a₁) at round 1, `ixSum` at
  t = 2 equals the sum of the two IX increments. So the quantity bounded is the genuine running IX sum.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: IX.lean / Pool.P0047.ix_concentration
Problem: The bound is at a single fixed horizon T, and it requires Z to be a function of the state (the state must determine the running IX deviation). Applications that need the bound simultaneously for all t ≤ T, or for a machine whose state does not record the estimate, need a union bound and a ghost-augmentation/marginalization lemma, neither provided. The statement itself is correct; the description should not suggest an anytime or state-agnostic guarantee.
Author (round 1): [fixed] Two parts. (1) State-agnostic: fixed. New module Trajectory.lean adds Pool.P0047.ix_concentration_traj. For EVERY machine M, loss sequence, arm i, horizon T and γ, δ > 0, it gives probGe (trajMachine M T) ℓ T (ixSum M ℓ γ i T T) (log(1/δ)) ≤ δ, with no hypothesis on Z. trajMachine M T is M augmented through P0023's augment with the finite ghost Fin T → Option (M.State × Fin n), which records (state, pulled arm) at each round. ixSum is the running IX sum read from that ghost. The marginalization is Pool.P0047.trajMachine_armDist / trajMachine_regret (P0023's augment_armDist / augment_regret): same arm law at every round, same regret. So the bound concerns the original sampling process. (2) Anytime: conceded. PR.md now states up front that the result is for one fixed horizon T, one arm and one γ, and that bounds simultaneous over t ≤ T or over arms need a union bound, which is not provided.
Reviewer A (round 1): resolved — I read Trajectory.lean. ix_concentration_traj needs no hypothesis on Z and holds for every machine, loss sequence, arm, horizon and γ, δ > 0. The ghost records the original (state, pulled arm) per round. ixSum sums ixIncr M ℓ γ i r s_r a_r, using the original sampling probability act r s_r i (ixIncr_trajMachine is rfl), and ixSum_succ proves the one-step update. The marginalisation is trajMachine_armDist / trajMachine_regret via P0023.augment, so the bound is about M's own sampling process. The anytime part is conceded and stated as a limitation in the module docstring and PR.md. The ghost is analysis-only (its memory is irrelevant), which is fine for a concentration lemma.
Reviewer B (round 1): resolved — I read Trajectory.lean. ix_concentration_traj needs no hypothesis on Z. It holds for every machine M, horizon T and arm i, on trajMachine M T, which is P0023's augment with a finite ghost recording (state, pulled arm) per round. ixSum is the genuine running sum Σ_{r<t} ixIncr M ℓ γ i r s_r a_r: it uses M.act r s_r i of the recorded state, as it should (ixIncr_trajMachine), and ixSum_succ shows each step adds exactly the pulled arm's increment. trajMachine_armDist/regret give the marginalisation to M. The anytime part is conceded and stated as a limitation in the module docstring, which is the correct scoping.
Reviewer C (round 1): resolved — State-agnostic part fixed. ix_concentration_traj needs no hypothesis on Z, for every machine and horizon; trajMachine is P0023's augment with a finite ghost (Fin T → Option (State × Fin n)), with the same arm law and regret (trajMachine_armDist, trajMachine_regret). I read ixSum and ixSum_succ: the sum reads exactly the recorded (state, arm) pairs of rounds < t, and the recorded state is the original state at that round, so the bounded quantity is the genuine IX deviation. The anytime part is conceded and now stated as a limitation.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / ix_concentration_nonvacuous
Problem: Non-vacuity is shown only for T = 1. For T ≥ 2 the hypothesis hZ forces the state to determine the running IX sum (two transitions into the same s' must give equal Z t s + increment), so applications need P0023's ghost augmentation with a finite ghost type carrying a real-valued running sum; this is not demonstrated. Not a defect of the theorem, but the PR should say that hZ is to be met via augmentation (finitely many reachable values for finite T) or add a T = 2 test.
Author (round 1): [fixed] hZ is now discharged in general, for every T and every machine, by the trajectory ghost: Pool.P0047.ix_concentration_traj (proof via Pool.P0047.ixSum_succ and Pool.P0047.trajMachine_next_ghost). The ghost does not carry a real number. It records the finite trajectory (state, arm) per round, and the real-valued running sum is a function of it (ixSum). Tests.lean adds Pool.P0047.ix_concentration_traj_T2, the instance at T = 2 on the lastArm machine, and Pool.P0047.ixSum_two_rounds. The latter shows that on a ghost that recorded (s₀,a₀),(s₁,a₁), ixSum at t = 2 equals ixIncr(round 0) + ixIncr(round 1), so the bounded quantity is the genuine two-round IX sum.
Reviewer A (round 1): resolved — hZ is discharged in general by ix_concentration_traj (proof: trajMachine_next_ghost + ixSum_succ). The T = 2 instance ix_concentration_traj_T2 and the evaluation lemma ixSum_two_rounds show that the bounded quantity is the genuine two-round IX sum.
Reviewer B (round 1): resolved — hZ is now discharged for all T by the trajectory ghost (ix_concentration_traj via trajMachine_next_ghost and ixSum_succ). ix_concentration_traj_T2 is a T = 2 instance, and ixSum_two_rounds confirms that the bounded quantity is the two-round IX sum. The ghost type Fin T → Option (State × Fin n) is finite, so the augmented machine is a legitimate P0001 machine.
Reviewer C (round 1): resolved — hZ is discharged for every T by the trajectory ghost (ix_concentration_traj via ixSum_succ and trajMachine_next_ghost). The T = 2 instance ix_concentration_traj_T2 and ixSum_two_rounds (ixSum at t = 2 is the sum of the two recorded increments) make it concrete.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean / ix_concentration_nonvacuous; PR.md 'Tests'
Problem: Non-vacuity is shown only for T = 1. PR.md points to P0023's augment for T ≥ 2 but does not demonstrate it. Meeting hZ needs a finite ghost type holding the real-valued running sum (finitely many reachable values for finite T). A T = 2 instance or a remark on how the finite ghost is built would make the 'whatever the adaptive sampling' usage concrete.
Author (round 1): [fixed] Same revision as C1. The finite ghost is built explicitly (Pool.P0047.trajGhost, trajNext, trajMachine in Trajectory.lean). The general corollary ix_concentration_traj covers all T. Tests.lean adds the T = 2 instance ix_concentration_traj_T2 and the evaluation lemma ixSum_two_rounds. PR.md 'Tests' and the new section 'Any machine, via a finite trajectory ghost' describe them.
Reviewer A (round 1): resolved — Same revision as C1: the finite ghost (trajGhost, trajNext, trajMachine) is constructed explicitly, there is a T = 2 test, and PR.md describes it.
Reviewer B (round 1): resolved — Same revision as C1. The finite ghost is constructed explicitly and the T = 2 instance is in Tests.lean.
Reviewer C (round 1): resolved — Same revision: the finite ghost is constructed explicitly (trajGhost, trajNext, trajMachine), so the remark is now a theorem. The T = 2 test is added and PR.md describes it.


## Panel 1 (first): final votes
- Reviewer A: accept — The core lemma (Neu 2015's one-sided IX bound, on P0001 state laws) is correct; I re-derived its one-step inequality. The new Trajectory.lean makes it unconditional for every machine through a finite trajectory ghost: the bounded sum reads the original state's sampling probabilities, and the arm law and regret are preserved. The limitations (fixed horizon, single arm, single γ, no union bound) are stated up front, and the tests cover T = 1 and T = 2.
- Reviewer B: accept — The main theorem is the standard one-sided IX concentration on P0001 state laws, and its statement, hypotheses and degenerate cases check out. The revision adds ix_concentration_traj, which needs no hypothesis on Z: it holds for any machine via a finite trajectory ghost with the same arm law and regret. ixSum is the genuine IX deviation sum. The fixed-horizon, single-arm limitation is stated up front, and no defect remains.
- Reviewer C: accept — The main theorem is the correct one-sided IX concentration (Neu 2015) on P0001's state law, with natural reachable-state hypotheses. The revision adds ix_concentration_traj, which discharges the state-determines-Z hypothesis for every machine and horizon through a finite trajectory ghost with the same arm law and regret. The fixed-horizon, single-arm scope is stated up front. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands