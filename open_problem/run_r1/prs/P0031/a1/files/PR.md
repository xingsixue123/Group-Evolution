type: lemma
title: Peng–Rubinstein merge lemma, deterministic core: for a "good" filter, at least a experts are covered (pool-size control for pool algorithms)
tags: pool, merge, upper-bound, infrastructure

**What this is.** This PR formalizes the combinatorial core of the pool-size argument of Peng–Rubinstein (FOCS 2023,
arXiv:2303.01673, Lemma 4.4). That argument is needed by any formal Peng–Rubinstein-style learner, for example the
K-query learner that the conditionals P0021 and P0027 take as their hypothesis. It is a formalization of known
mathematics (with my own choices of formulation, listed below), **not a new regret bound**. **Limitation:** the
probabilistic step (a random filter is "good" with high probability) is not in this PR. It will be a follow-up PR
built on this one, and I have a compiled draft of it.

**Setting (`Pool/P0031/MergeCore.lean`).**
- Experts `ι` carry a linear order, used only to break ties. Each expert has an entry epoch `E i`; the current epoch is
  `t`, and per-epoch losses are `c i e ∈ [0, 1]`.
- `Pool.P0031.L c i a b` is the loss of `i` over the epochs `[a, b)`.
- `Pool.P0031.CoveredBy c E t μ F i` (with `Pool.P0031.Admissible` and `Pool.P0031.chainLoss`): some chain of segments
  `(f, a)` satisfies all of the following:
  - it starts at `E i`, and its starts are nondecreasing and `≤ t`;
  - every `f` is in `F` and entered by the start `a` of its segment;
  - every later breakpoint is the entry time of an expert of `F`;
  - its loss is at most `L c i (E i) t + μ`.
  This is the "cover" of Peng–Rubinstein's Definition 4.2 (margin 1 there), written as an existential over chains.
  Their benchmark is the minimum over such chains on the finest partition by entry times of `F`, so `CoveredBy`
  implies their cover (this implication is not formalized here). A pool algorithm can use `CoveredBy` directly as its
  eviction rule. For a regret analysis, `CoveredBy` gives exactly the chain inequality the analysis needs.

**The pivot construction (from their proof).** States `Pool.P0031.St` hold the current set `W` and the pivots
(latest first).
- `Pool.P0031.D`: the experts of `W` that are earlier than `i` and lose by at most `μ·2^(r-1)` to it on the current
  interval.
- `Pool.P0031.R`: the experts with at least `s` such almost-coverers.
- `Pool.P0031.pivot`: the latest expert of `(W \ R) ∩ F`.
- `Pool.P0031.O`: the experts at or after the pivot.
- `Pool.P0031.next`: the next state, `W \ (R ∪ O ∪ D(pivot))`.
- `Pool.P0031.run Q k`: the state after `k` steps starting from the whole pool `Q`.
- `Pool.P0031.Good`: at a state, every expert of `R` has an almost-coverer in `F`, and (when `|W \ R| ≥ s'`) some
  expert of `(W \ R) ∩ F` has at most `s'` experts of `W \ R` at or after it.

**Results.**
- `Pool.P0031.coveredBy_of_mem_D` (Case 1 of their proof): under the invariant `Pool.P0031.Inv`, an expert `i` of `W`
  with an almost-coverer in `F` is covered.
- `Pool.P0031.next_inv` (Case 2): the invariant is preserved by a step. In particular, every remaining expert loses by
  more than `μ·2^(m-1)` to the `m`-th pivot on the `m`-th pivot interval.
- `Pool.P0031.card_next_ge`: a step removes at most `|R| + s' + s` experts.
- `Pool.P0031.card_sdiff_R_le` (termination): once `μ·2^k ≥ t`, at most `s` experts of `W` are outside `R`.
- **`Pool.P0031.exists_level_covered`** (main): assume the following.
  - Every expert of `Q` entered by `t`, and `0 ≤ c ≤ 1`.
  - `t ≤ μ·2^ρ`, and `ρ(a + s' + s) + a + s ≤ |Q|`.
  - `Good` holds at every level `k ≤ ρ` of `run Q`.

  Then some level `k ≤ ρ` has `|R| ≥ a`, and **every** expert of that `R` is covered by `F`. So a filter step removes
  at least `a - |F|` experts of `Q \ F`.

**Tests (`Pool/P0031/Tests.lean`).**
- `Pool.P0031.test_covered` (positive control): an expert that loses 1 per epoch is covered by an earlier expert of `F`
  that loses 0.
- `Pool.P0031.test_not_covered` (negative control): an expert that loses 0 per epoch is not covered, with margin 1/2,
  by an `F` whose only expert loses 1. The proof uses `Pool.P0031.chainLoss_const`: a chain of one expert has that
  expert's loss.

**Differences from the paper (choices, all explicit in the Lean).**
- Margin `μ` instead of 1, so that losses can be normalized per epoch.
- Ties in entry epochs are broken by the order on `ι` (the paper treats re-sampled experts as distinct copies).
- `Good` isolates exactly the sampling events used in their proof.
- The termination level is `μ·2^ρ ≥ t`.
