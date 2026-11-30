type: lemma
title: Exponential weights (Hedge): second-order regret bound and "never beats the best expert", deterministic
tags: hedge, upper, infrastructure

Deterministic (no probability) inequalities for exponential weights over a finite expert set `ι`, with an arbitrary
prior `ρ`, learning rate `η > 0` and arbitrary real losses `ℓ : ℕ → ι → ℝ`. They are the core step of any EXP3-type
analysis (EXP3 = Hedge on importance-weighted losses, which are nonnegative but unbounded, hence the second-order form)
and of comparisons between a pool learner and its experts. Nothing here is about memory; this is infrastructure.

Definitions (`Pool/P0011/Hedge.lean`): `cumL ℓ t i = ∑_{s<t} ℓ s i`; `weight ρ η ℓ t i = ρ i * exp (-η * cumL ℓ t i)`;
`potential` (sum of weights); `prob ρ η ℓ t i = weight / potential` (the Hedge distribution at round `t`, using
losses of rounds `< t` only); `hedgeLoss ρ η ℓ t = ∑ i, prob ρ η ℓ t i * ℓ t i`; `unif ι` (uniform prior).

Results:
- `Pool.P0011.hedge_regret_le`: if `ρ ≥ 0`, `∑ ρ = 1`, `η > 0`, `ℓ ≥ 0`, then for every `i` with `ρ i > 0`,
  `∑_{t<T} hedgeLoss ≤ cumL ℓ T i + log (1/ρ i)/η + (η/2) ∑_{t<T} ∑_j prob t j * ℓ t j ^ 2`.
- `Pool.P0011.hedge_unif_regret_le`: uniform prior, losses in `[0,1]`: regret against every expert is at most
  `log |ι| / η + η T / 2`.
- `Pool.P0011.neg_log_potential_le_hedge` and `Pool.P0011.exists_cumL_le_hedge`: for any real losses and any
  probability prior, `∑_{t<T} hedgeLoss ≥ -(1/η) log potential T`, hence some expert `i` has
  `cumL ℓ T i ≤ ∑_{t<T} hedgeLoss` (Hedge never beats the best expert in hindsight). This lower bound is what lets
  one charge the cost of pulling an expert `j` against the learner itself:
  `L(j) - L(Hedge) ≤ L(j) - min_i L(i)`.
- Auxiliary: `potential_succ` (one-step identity), `log_potential_succ_ge` (Jensen), `log_potential_succ_le`,
  `exp_neg_le_quadratic` (`exp (-x) ≤ 1 - x + x²/2` for `x ≥ 0`), `sum_prob`, `prob_nonneg`, `potential_pos`.

Sanity checks (`Pool/P0011/Tests.lean`): `prob_zeroLoss` (zero losses: Hedge plays the prior);
`hedgeLoss_twoExperts_zero` (two experts with losses 1 and 0: round-0 loss is exactly 1/2) and
`twoExperts_regret_pos` (so regret is positive there; the slack terms cannot be dropped), plus an instance of
`hedge_unif_regret_le` on that example.

Limitations: losses are real numbers and weights are exact reals. A memory-bounded machine must store
finite-precision approximations; the rounding analysis is not part of this PR.
