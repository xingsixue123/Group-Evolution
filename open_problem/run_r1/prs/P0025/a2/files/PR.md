type: lemma
title: Fixed-share Hedge: pathwise local-norm regret against every arm on every interval [u, u+d)
tags: hedge, interval-regret, fixed-share, infrastructure
depends: P0009

Deterministic (pathwise) statements, no probability. They are the standard fixed-share companion of P0009 (Hedge) and
P0019 (sleeping experts). Limitation: this is a full-information inequality for arbitrary nonnegative losses. It is not
yet wrapped as a P0001 machine (EXP3 with fixed share). To use it for bandits, feed importance-weighted estimates as `c`,
as in P0009.

**Setting.** Finite nonempty arm set `ι` (K = |ι|), learning rate η > 0, share rate β ∈ (0,1), nonnegative losses
`c t i` (unbounded and arbitrary, so they may be adaptive). Weights `Pool.P0025.fsw`:
- `w 0 i = 1`;
- `w (t+1) i = (1-β)·w t i·e^{-η c t i} + (β/K)·Σ_j w t j·e^{-η c t j}`.

The distribution `Pool.P0025.prob` is `w t i / Σ_j w t j`. Sharing conserves the total weight (`Pool.P0025.W_succ`).
Every arm keeps at least the fraction β/K of the total weight (`Pool.P0025.share_le_fsw`,
`Pool.P0025.log_W_div_fsw_le`).

**Main results.**
- `Pool.P0025.fixedShare_interval_regret`: for 0 < β < 1, η > 0, every start `u`, length `d` and arm `f`,

    Σ_{t∈[u,u+d)} (⟨p t, c t⟩ − c t f) ≤ (log(K/β) + d·log(1/(1−β)))/η + (η/2)·Σ_{t∈[u,u+d)} ⟨p t, (c t)²⟩.

- `Pool.P0025.fixedShare_interval_regret'`: the same with `d·log(1/(1−β))` replaced by `2βd`, for 0 < β ≤ 1/2
  (via `Pool.P0025.log_one_div_one_sub_le`).

- `Pool.P0025.fixedShare_interval_regret_bounded`: for losses in [0,1] (pathwise), the local-norm term is at most d,
  giving `Σ_{t∈[u,u+d)} (⟨p t, c t⟩ − c t f) ≤ (log(K/β) + 2βd)/η + ηd/2`.

**Why it matters.** For losses in [0,1], with β = 1/(2T), d ≤ B ≤ T and η = √(log(2KT)/B),
`fixedShare_interval_regret_bounded` gives regret O(√(B log(KT))) against every arm on every interval of length ≤ B,
pathwise. For importance-weighted bandit estimates `c`, the local-norm term Σ_t ⟨p_t, c_t²⟩ is bounded only in
expectation (by K·d), so the bandit rate Õ(√(KB)) needs a separate expectation argument. **That argument is not
proved in this PR.** This is interval regret at one fixed scale B, not strongly adaptive regret. Pool-based designs need
it when certificate intervals start mid-epoch (P0014 §2, P0020 §3). P0019 covers an arm's whole awake period. This
lemma covers arbitrary sub-intervals.

**Tests** (`Pool/P0025/Tests.lean`):
- `Pool.P0025.fsw_zero_loss` and `Pool.P0025.prob_zero_loss`: with zero losses the weights stay 1 and `prob = 1/K`.
- `Pool.P0025.interval_bound_instance`: the hypotheses are satisfiable (β = 1/2, η = 1, two arms, any nonnegative
  losses).
- `Pool.P0025.late_interval`: a satisfiability instance only. With β = 1/2 and η = 1, the share term 2βd/η = d already
  dominates the left side, so it does not show that the bound is informative.
- `Pool.P0025.late_interval_informative`: an informative control. Arm 0 has loss 1 on [0,1000) and 0 on [1000,2000),
  and arm 1 the reverse. With β = 1/1000 and η = 1/10, the algorithm's own loss on the late interval [1000,2000) is
  ≤ 150, well below the trivial bound d = 1000. (P0009's statement covers only prefixes [0, T), and P0019 covers whole
  awake periods.)

Proof: the potential argument of P0009 (one-step `Pool.P0025.log_W_succ_le`, using `Pool.P0009.exp_neg_le_quadratic`).
It is combined with the per-round lower bound `w (t+1) f ≥ (1−β) w t f e^{−η c t f}` (`Pool.P0025.fsw_succ_ge`) on the
interval, and the share floor at its start.
