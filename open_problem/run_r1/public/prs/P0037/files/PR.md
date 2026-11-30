type: lemma
title: Peng–Rubinstein filter lemma with its probability bound: a random p-filter covers ≥ c − |F| experts except with probability ≤ (|Q|+1)^rmax·2|Q|(1−p)^d
tags: pool-size, merge-lemma, upper-bound, infrastructure
depends: P0022

A combinatorial and probabilistic tool lemma: the core of Peng–Rubinstein's (arXiv 2303.01673) Lemma 4.4, i.e. component 1 of
the roadmap P0022 §5 (the pool-size control of pool-based learners). It states no regret bound. All declarations are in
`Pool/P0037/Filter.lean`. Everything is stated with TRUE losses; estimated losses (P0022 §2) are a separate step.

**Relation to P0031 (under review, another author).** P0031 announces the deterministic core, with the probabilistic half as
a follow-up. This PR proves both halves, in a different formulation. The pivot construction is a function of a pivot *prefix*
(`st`), not of `F`, so every event the deterministic argument needs depends on `F` only through `F ∩ S` for a set `S` fixed by
the prefix. That is what makes the union bound rigorous. (In PR23's text, the sets R_r and D_r depend on pivots chosen
from F, and their "each expert is in F independently" step needs exactly this re-formulation.)

**Setting.** `Q : Finset ι` with entry times `ent` injective on `Q`, and `ent i < t`. Interval losses `Lf i a b` that are
additive (`hadd`, all `a ≤ b ≤ c`) and nonnegative. Since revision 2 the bound is needed only where it is used:
`hΛ : ∀ i ∈ Q, ∀ a b, b ≤ t → Lf i a b ≤ Λ`. So the raw table `Σ_{e∈[a,b)} c i e` with `c ∈ [0,1]` qualifies with `Λ = t`,
and no truncation beyond `t` is needed.

**Definitions.**
- `Pool.P0037.ChainCov F a c`: `[a, t)` is covered by a chain of filters of `F` with total cost ≤ c. Each segment `[s, s')`
  uses a filter that entered no later than `s`, and every boundary is a filter's entry time.
- `Pool.P0037.Covered F j`: `ChainCov F (ent j) (Lf j (ent j) t + 1)`, i.e. PR23's cover with margin 1.
- `Pool.P0037.Dset`, `Pool.P0037.Rset`, `Pool.P0037.st`: PR23's pivot sets. Comparable earlier experts at level r (threshold
  2^r), the experts with ≥ d of them, and the surviving set and time boundary after a pivot prefix (most recent first).
- `Pool.P0037.wt p Q F = p^{|F|}(1−p)^{|Q|−|F|}`: the law of a filter that contains each expert of `Q` independently with
  probability `p`.

**Results.**
- `Pool.P0037.covered_of_D`: PR23's Case 1. Under the pivot invariant `Inv`, an expert with a comparable earlier filter is
  covered (the chain of the comparable filter and the pivots, total cost ≤ L + 1).
- `Pool.P0037.inv_step`: the invariant passes to the next pivot (PR23's inequality (2), aggregated).
- `Pool.P0037.card_few_earlier`, `Pool.P0037.card_sdiff_R_le`: at a level with 2^r ≥ Λ, at most d experts are outside R.
- `Pool.P0037.filter_det` (deterministic core). Assume `F ⊆ Q`, `Λ ≤ 2^rmax`, `rmax(c + 2d + 1) + c + d + 1 ≤ |Q|`, and,
  for every prefix of length ≤ rmax with entries in `Q`:
  - (hE1) `F` meets `Dset(i)` for every `i ∈ Rset`;
  - (hE3) `F` meets the set of later members of `W \ R` for every member with ≥ d + 1 later members.
  Then `c ≤ #{i ∈ Q \ F : Covered F i} + |F|`.
- `Pool.P0037.prob_miss`: the filter misses a fixed `S ⊆ Q` with probability `(1 − p)^{|S|}`. `Pool.P0037.sum_wt`:
  `wt` sums to 1. `Pool.P0037.prob_exists_le`: union bound.
- `Pool.P0037.prefixes`, `Pool.P0037.card_prefixes`: the prefixes of length ≤ r with entries in `Q`, at most `(|Q| + 1)^r`.
- `Pool.P0037.filter_prob` (main result). With `0 ≤ p ≤ 1` and the same size conditions:
  `Σ_{F ⊆ Q, c > #covered(Q \ F) + |F|} wt p Q F ≤ (|Q| + 1)^rmax · (2|Q|(1 − p)^d)`.

**Use.** With PR23's parameters (p = log^{-4}, d = log^6, |Q| ≤ polylog, rmax = log T, c = |Q|/(6 log)), the failure
probability is exp(O(log T · log log)) · e^{−log²} = (nT)^{−ω(1)}, and a Chernoff bound on |F| (not in this PR) turns
`c − |F|` into PR23's Ω(|Q|/log) removed experts.

**Limitations.**
- **|F| must be small.** The conclusion `c ≤ #covered(Q \ F) + |F|` is informative only if |F| is small. To get PR23's
  shrinkage |Filter(F, Q) ∪ F| ≤ (1 − 1/(6 log))|Q|, downstream use needs an upper-tail bound on |F| under the same law
  `wt`. That bound is not in this PR.
- **Distinct entry times are assumed** (`hinj`). In PR23 several experts can enter in the same epoch. A consumer must
  refine the time grid (tie-breaking re-indexing of time, with Lf rebuilt on the finer grid). This changes the epoch
  accounting and is not proved here.
- **Constant margin 1 on TRUE losses.** Bandit and estimated-loss applications need lifespan-dependent margins such as
  √(|D|·polylog) on estimated losses (P0022 §2). That needs a separate reduction, e.g. running this argument in true losses
  and converting at the end, or a uniform rescaling of Lf. This PR does not by itself yield the pool-size bounds of PR23
  Lemma 4.4/4.5 or of BGWWZ Lemma 4.1/7.1.
- No size-estimation step, no iteration of Merge, and no connection to a machine. Those belong to the next components of
  P0022 §5.
