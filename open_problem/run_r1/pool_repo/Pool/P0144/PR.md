type: lemma
title: Anytime and subsampled base learner from P0121's checked family (P0136's open step S3): homogeneous single-query machines with polylog bits whose regret is ≤ c·L^k·(n^{1/3}m^{2/3} + n√m + n) at EVERY prefix m ≤ T, and whose P0055-subsampled version Sub(A,γ) has regret ≤ c·L^k·(n^{1/3}(γT)^{2/3} + n√(γT) + n)/γ (L = log(nT)+1); no Design-Z bound is proved here
tags: upper-bound, subsampling, restart, base
depends: P0121, P0069, P0055, P0021, P0001

**Limitations up front.**
- This is infrastructure for P0136's Design Z (its open step S3, "BASE as an anytime homogeneous machine"). It proves
  **no** bound for Design Z and no new rate: the per-prefix and subsampled bounds are those of P0121's checked rate
  Õ(n^{1/3}T^{2/3} + n√T), made anytime by restarts and passed through P0055's subsampling.
- The bounds carry an additive `+ n` (from the doubling epochs shorter than `n`, charged trivially) and a factor
  `log₂T + 1` (number of restarts), absorbed into `c·L^k` with `L = log(nT) + 1`. The constants are those of P0121
  (astronomical) times small factors; they are not optimised.
- `L = log(nT) + 1` rather than `log(nT)` avoids the degenerate case `nT = 1`; for `nT ≥ 3`, `L ≤ 2·log(nT)`.

**What is proved.**
- `Pool.P0144.regret_padZ`, `Pool.P0144.regret_prefix_le`: zero padding after round `m` does not change the expected
  losses before `m` (causality, via P0055's `stateDist_congr`), adds no loss after `m`, and keeps the best arm's
  loss; so a horizon-`H` bound holds at every prefix `m ≤ H`.
- `Pool.P0144.anyM_regret_le`: for a family `F` with P0021's fixed-horizon regret shape `C'·rate(n,T)·log(nT)^k'`,
  P0069's doubling chain `anyM F n T hn` (epochs `2^j`, machine `F n (2^j)` once `n ≤ 2^j`, any machine before,
  plus P0001's clock) has regret `≤ (log₂T + 1)·(max C' 0·rate(n,m)·log(nT)^k' + n)` at every prefix `m ≤ T`.
  It uses P0069's `regret_chain_le` with per-epoch bounds from `regret_prefix_le` (or the trivial bound `2^j`).
- `Pool.P0144.sub_anyM_regret_le`: P0055's `regret_Sub_le` gives `(1/γ)·Σ_F wt·R(cnt)`; Jensen
  (`ConcaveOn.le_map_sum`, `rate_concave`) with P0055's `sum_wt`, `sum_wt_cnt` gives `R(γT)/γ`.
- `Pool.P0144.anyM_memBits_le`: P0069's `card_chain`, each epoch machine has at most `2^{max C 0·log(nT)^k}`
  states (`card_le_two_rpow`), plus P0001's clock.
- `Pool.P0144.subBaseRate : Pool.P0144.SubBaseRate`, unconditional: with P0121's `TClaim.singleQueryRate`, there are
  `c, k` such that for all `1 ≤ n ≤ T` some homogeneous `A` has `memBits ≤ c·L^k`, prefix regret
  `≤ c·L^k·(n^{1/3}m^{2/3} + n√m + n)` for all `m ≤ T`, and `regret (Sub A γ _ _) ℓ T ≤
  c·L^k·(n^{1/3}(γT)^{2/3} + n√(γT) + n)/γ` for all `γ ∈ (0, 1]`. `Sub A γ` has the same state type as `A`.

**Use in P0136.** Design Z's BASE plays its policy on BASE rounds and on empty-slot rounds and updates only on BASE
rounds, i.e. it is `Sub A q_B` on the rounds where its policy is played. Its term in P0136 §2 is
`(q + q_B)·regret(Sub A q_B) ≤ (1 + q/q_B)·c·L^k·(n^{1/3}(q_B T)^{2/3} + n√(q_B T) + n)`, which is P0136 §5's
`(1 + q/q_B)·R_B(q_B T)` row (plus `(1 + q/q_B)·c·L^k·n`, of exponent `α` up to polylog factors, below the target).
Identifying Design Z's BASE channel with `Sub` inside a concrete Design-Z machine is not done here.
