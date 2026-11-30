type: lemma
title: Hedge (exponential weights) local-norm regret inequality for nonnegative losses, with prior weights
tags: hedge, exp3, upper-bound, infrastructure

A deterministic tool lemma (no probability, no model) that every EXP3/Hedge-based upper bound needs. Pool-based
algorithms run exponential weights over a small set of arms, fed with importance-weighted loss estimates; the inequality below is
the step that turns "Hedge on estimated losses" into a regret bound. It is the classical potential argument, not new
mathematics.

Setting: a finite nonempty arm type `ι`, prior weights `q i > 0`, learning rate `η > 0`, and arbitrary losses
`c : ℕ → ι → ℝ` with `c t i ≥ 0` (no upper bound is needed). `Pool.P0009.prob q η c t` is the Hedge distribution at
round `t`, proportional to `q i · exp (-η · Σ_{s<t} c s i)`. `Pool.P0009.cum c t i` is the cumulative loss before round `t`.

- `Pool.P0009.hedge_regret`: for every arm `i` and horizon `T`,
  `Σ_{t<T} Σ_j prob q η c t j · c t j − cum c T i ≤ log((Σ_j q j)/q i)/η + (η/2) Σ_{t<T} Σ_j prob q η c t j · (c t j)²`.
- `Pool.P0009.hedge_regret_uniform`: the same with the uniform prior `q = 1`, first term `log |ι| / η`.
- `Pool.P0009.exp_neg_le_quadratic`: `exp(−x) ≤ 1 − x + x²/2` for `x ≥ 0` (used in the proof).
- `Pool.P0009.sum_prob`, `Pool.P0009.prob_nonneg`: `prob q η c t` is a probability vector.
- `Pool.P0009.log_sum_weight_succ_le`: the one-step potential inequality.

Why the statement is pathwise: the losses `c` are an arbitrary function. In applications they depend on the
algorithm's own random draws (adaptive importance-weighted estimates). The inequality holds for every realization, so
it can be integrated against any law of the path. Taking expectations, and showing that the estimates are
unbiased with bounded local norm, is left to the applications.

Limitations: fixed learning rate and a fixed arm set (no sleeping arms or arms joining or leaving); those variants are for
later PRs.
