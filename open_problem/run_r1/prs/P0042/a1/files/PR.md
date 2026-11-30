type: lemma
title: Peng–Rubinstein Merge lemma (Lemma 4.4) for arbitrary loss data and margin θ: Bernoulli filters are good w.h.p., Chernoff for |F|, K fresh-coin iterations shrink the pool geometrically
tags: pool, merge, probability, infrastructure, upper-bound
depends: P0030, P0034

This completes, in Lean, the pool-size lemma that every pool-based upper bound in the group needs (P0007, P0022
item 1, P0029 (L1), P0036). P0030 proved the deterministic core: under goodness properties G1/G2 of the filter, one
Filter round removes many experts. Here the filter is a Bernoulli(p) sample with fresh coins. We show it is good with
high probability by union bounds over explicit finite families plus a Chernoff bound on |F|. Then we iterate K rounds
with fresh coins. Everything holds for **arbitrary loss data** (true or estimated, cumulative losses with interval
losses in `[0, Tmax]`), an arbitrary cover margin `θ`, and **ties in entry epochs** (experts form a linear order).
These are exactly the extensions P0031/P0037 leave open for bandit pools.

Modules:
- `Pool/P0042/MergeProb.lean` (one round, `ι` finite):
  - `Pool.P0042.prob_not_G1`: `P(¬ G1) ≤ |{t} ∪ E(Q)| · rstar · |Q| · (1−p)^k`.
  - `Pool.P0042.prob_not_G2`: `P(¬ G2) ≤ (Σ_{m<rstar} |ι|^m) · (1−p)^k`. It uses `Pool.P0042.topK` and
    `Pool.P0042.le_card_topK` (the `k` latest elements of a set with `≥ k` elements number `≥ k`).
  - `Pool.P0042.prob_filterRound_bad`: under P0030's hypotheses (monotone `E`, entries `≤ t`, interval losses in
    `[0,Tmax]`, `Tmax ≤ 2^{rstar−1}θ`, the size condition), for any `c` and `κ ≥ 0`, with `F = Fof Q ω`,
    `P(|Q| + 2c < |filterRound F| + a) ≤ [the G1 bound] + [the G2 bound] + exp(p|Q|(e^κ−1) − κ(c+1))`.
- `Pool/P0042/MultiRound.lean` (K rounds of fresh coins on `Fin K → ι → Bool`):
  - `wtK`, `probK`, `sum_wtK`, `sum_split` (split off the last round), `probK_init` (an event on the first rounds keeps
    its probability), `probK_or_le`, `probK_mono`.
  - `iter step Q K ω` (pool after K coin-driven updates) and `anyBad` ("some round among the first K was bad").
  - `Pool.P0042.probK_anyBad_le`: if `prob p (bad Q') ≤ δ` for **every** pool `Q'`, then
    `probK p K (anyBad … K) ≤ K·δ` (sequential union bound).
- `Pool/P0042/MergeLemma.lean`:
  - `Pool.P0042.mstep`: one Merge iteration, P0030's `filterRound` with filter `Fof Q' y`.
  - `Pool.P0042.card_iter_le`: deterministic. If no round was bad, then `|iter K| ≤ max M0 ((1−ε)^K |Q|)`.
  - `Pool.P0042.delta N p L k M0 = ((N+1)·L·N)(1−p)^k + (Σ_{m<L} N^m)(1−p)^k + exp(−M0/(32L))`.
  - `Pool.P0042.prob_bad_le`: for pools of size `≥ M0`, one iteration fails to shrink by the factor `1 − 1/(4L)`
    with probability at most `delta`. Hypotheses: `16L ≤ M0`, `4Lk ≤ M0`, `p(e−1) ≤ 1/(32L)`. The parameters are
    `a = ⌊|Q'|/(2L)⌋` and `c = ⌊|Q'|/(16L)⌋`.
  - **`Pool.P0042.merge_lemma`**: after K iterations,
    `P(max M0 ((1 − 1/(4L))^K |Q|) < |iter (mstep …) Q K ω|) ≤ K · delta (card ι) p L k M0`.
    With `L ≈ log₂(Tmax/θ) + 1`, `p ≈ 1/(64L)`, `k ≈ 64L(L log|ι| + log(1/δ))` and `M0 ≈ max(16L, 4Lk)` (all polylog),
    `K ≈ 4L ln 4` iterations bring the pool down to `max(M0, |Q|/4)`, except with probability `K·δ`: PR23's
    Lemma 4.4.
- `Pool/P0042/CoinPMF.lean` (the bridge P0034's reviewers asked for): `coinPMF`, `coinPMFK` are the coin laws as
  PMFs (what a machine kernel draws). `sum_coinPMF_ind` / `sum_coinPMFK_ind` show that expectations of indicators are
  `prob` / `probK`. `map_coinPMFK_event`: pushing the K-round coin law through a deterministic procedure gives exactly
  `probK` of the pulled-back event.

Limitations: the losses are fixed data when the coins are drawn (as in a merge with fresh coins). Linking to a
specific algorithm (which losses, which pools, estimated-loss error budgets) is left to its analysis. The parameter
choice in `merge_lemma` is stated through hypotheses, not optimized.
