type: lemma
title: IX one-sided concentration on the state law of P0001 machines: the implicit-exploration estimate of an arm overestimates its cumulative loss by more than log(1/δ)/(2γ) w.p. ≤ δ, whatever the adaptive sampling
tags: concentration, exploration, infrastructure, upper-bound
depends: P0023, P0012, P0001

**Limitation up front:** a concentration statement for one fixed arm and one fixed IX parameter γ. The user supplies
the IX deviation process (ghost-tracked, e.g. with P0023's `augment`). It proves no regret bound by itself.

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
