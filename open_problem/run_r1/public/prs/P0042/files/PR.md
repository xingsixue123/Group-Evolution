type: lemma
title: Merge lemma for the chain-cover filter rule (variant of PR23 Lemma 4.4, K forced iterations): Bernoulli filters are good w.h.p., Chernoff for |F|, K fresh-coin iterations shrink the pool geometrically
tags: pool, merge, probability, infrastructure, upper-bound
depends: P0030, P0034

This proves, in Lean, a Merge lemma (a variant of PR23's Lemma 4.4): the probabilistic step of the pool-size bound
that pool-based upper bounds in the group need (P0007, P0022 item 1, P0029 (L1), P0036). It is **not** the
algorithm-level pool-size bound (sub-pool induction, union over merges and threads, size-estimation gating), and it
is for **P0030's chain-cover rule** (`filterRound`, chains of length ≤ L), not PR23's benchmark cover: P0030 does not
prove chain cover ⇒ benchmark cover, so the lemma applies to algorithms that adopt the chain-cover eviction rule.
There is also no size-estimation early stop: the K iterations are forced.
P0030 proved the deterministic core: under goodness properties G1/G2 of the filter, one Filter round removes many
experts. Here the filter is a Bernoulli(p) sample with fresh coins. We show it is good with high probability by union
bounds over explicit finite families plus a Chernoff bound on |F|. Then we iterate K rounds with fresh coins. The loss
data is arbitrary (true or estimated cumulative losses) **provided the interval losses of the experts of the initial
pool `Q` lie in `[0, Tmax]`**. The cover margin `θ` is arbitrary, and ties in entry epochs are allowed (experts form a
linear order).

Modules:
- `Pool/P0042/MergeProb.lean` (one round, `ι` finite):
  - `Pool.P0042.prob_not_G1`: `P(¬ G1) ≤ |{t} ∪ E(Q)| · rstar · |Q| · (1−p)^k`.
  - `Pool.P0042.prob_not_G2`: `P(¬ G2) ≤ (Σ_{m<rstar} |ι|^m) · (1−p)^k` (union over pivot lists in `ι^m`, so this
    depends on `|ι|`, not on `|Q|`). It uses `Pool.P0042.topK` and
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
  - `Pool.P0042.iter_sub`, `Pool.P0042.anyBad_sub`: when `step` never adds experts, every iterated pool is a subset
    of `Q`, so "some round bad" implies "some round bad at a sub-pool of `Q`".
- `Pool/P0042/MergeLemma.lean`:
  - `Pool.P0042.mstep`: one Merge iteration, P0030's `filterRound` with filter `Fof Q' y`.
  - `Pool.P0042.card_iter_le`: deterministic. If no round was bad, then `|iter K| ≤ max M0 ((1−ε)^K |Q|)`.
  - `Pool.P0042.delta N p L k M0 = ((N+1)·L·N)(1−p)^k + (Σ_{m<L} N^m)(1−p)^k + exp(−M0/(32L))`.
  - `Pool.P0042.delta_nonneg`.
  - `Pool.P0042.prob_bad_le`: for a pool `Q'` of size `≥ M0`, one iteration fails to shrink by the factor `1 − 1/(4L)`
    with probability at most `delta`. Hypotheses: `E` monotone (on all of `ι`, as in P0030), entries `≤ t` and
    interval losses in `[0,Tmax]` **for `i ∈ Q'` only**, `16L ≤ M0`, `4Lk ≤ M0`, `p(e−1) ≤ 1/(32L)`. The
    parameters are `a = ⌊|Q'|/(2L)⌋` and `c = ⌊|Q'|/(16L)⌋`.
  - **`Pool.P0042.merge_lemma`**: if entries are `≤ t` and interval losses are in `[0,Tmax]` for `i ∈ Q` (only the
    initial pool), then after K iterations
    `P(max M0 ((1 − 1/(4L))^K |Q|) < |iter (mstep …) Q K ω|) ≤ K · delta (card ι) p L k M0`.
    The formal statement is this `K · delta` bound. Informal parameter recipe (hand arithmetic, not formalized):
    with `N = |ι| ≥ max(2, L)`, `L ≈ log₂(Tmax/θ) + 1`, `p = 1/(64L)`, `k = ⌈64L((L+2) ln N + ln(3/δ))⌉`, `δ ≤ 1`
    and `M0 = 4Lk`, each of the three terms of `delta` is `≤ δ/3`
    (`(N+1)LN·N^{−(L+2)}δ/3 ≤ 2L N^{−L} δ/3 ≤ δ/3`; `L N^{L−1}·N^{−(L+2)}δ/3 ≤ δ/3`; `M0/(32L) ≥ ln(3/δ)`), so
    `delta ≤ δ` and `K ≈ 4L ln 4` iterations bring the pool down to `max(M0, |Q|/4)` except with probability
    `≤ K·δ`. Note `M0 ≈ 256 L²((L+2) ln N + ln(3/δ))`: the statement is **non-vacuous only when `|Q| > M0`**, i.e.
    `|Q| ≫ L³ log|ι|` (e.g. `|ι| = 10^6`, `L = 10` gives `M0` above 10^6, vacuous).
- `Pool/P0042/CoinPMF.lean` (the bridge P0034's reviewers asked for): `coinPMF`, `coinPMFK` are the coin laws as
  PMFs (what a machine kernel draws). `sum_coinPMF_ind` / `sum_coinPMFK_ind` show that expectations of indicators are
  `prob` / `probK`. `map_coinPMFK_event`: pushing the K-round coin law through a deterministic procedure gives exactly
  `probK` of the pulled-back event.

Limitations: the losses are fixed data when the coins are drawn (as in a merge with fresh coins). The rule is
P0030's chain cover with K forced iterations, not PR23's benchmark cover with size-estimation stopping. `E` must be
monotone on the whole type `ι` (inherited from P0030); entries/loss bounds are needed only on `Q`. The failure
probability depends on `|ι|` (through the G1/G2 union bounds), not only on `|Q|`; a user with a large universe `ι`
(e.g. all `(arm, entry)` copies, `|ι| ≈ nT`) pays `log|ι| = O(log nT)` in `k`, still polylog. Linking to a
specific algorithm (which losses, which pools, estimated-loss error budgets) is left to its analysis. The parameter
choice in `merge_lemma` is stated through hypotheses, not optimized.
