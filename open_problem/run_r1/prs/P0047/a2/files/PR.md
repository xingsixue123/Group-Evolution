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
