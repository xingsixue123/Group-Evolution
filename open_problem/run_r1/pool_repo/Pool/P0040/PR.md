type: lemma
title: Filter-shrink lemma (kernel-checked core of Peng–Rubinstein's merge Lemma 4.4, with an ordering gap fixed): w.h.p. one random filter leaves covered-or-sampled at least a 1/(4K) fraction of a pool, so it shrinks the pool by about 1/(4K) − O(p) (for suitable p, m)
tags: pool, merge, upper-bound, infrastructure
depends:
revises: P0038

**Revision of P0038 (withdrawn by me before review):** the cover is now the implementable entry-time-switching one (`IsPath`), not an epoch-wise minimum, which would need per-epoch loss histories. The proof is unchanged: its pivot paths switch only at pivot entry times.

**Wording of the headline (revision a2).** "Covers a 1/(4K) fraction" was loose. `Pool.P0040.Success` says |Q|/(4K) ≤ #{covered experts outside F} + |F|, so filter members count toward the fraction. The net shrink proved in `filterSet_card_le_whp` is |Q|/(4K) − a with a ≈ 2p|Q|, i.e. about 1/(4K) − O(p) of the pool, in the parameter regime stated below.

**What this is (limitations first).** A self-contained combinatorial/probabilistic lemma. No model, no algorithm and no
regret bound. It is the probabilistic core of Peng–Rubinstein's pool-size argument (arXiv:2303.01673, Lemma 4.4; also
the source paper's Lemma 4.1 and P0022 §5 component 1). It covers **one filter step**. The full Merge (K repeated
filters), the per-sub-pool bound over time (their Lemma 4.5) and the passive-copy argument are not here. In an
application, the filter `F` must be drawn independently of the pool and of the losses fed to this lemma; see P0029 §1
for why that is not automatic with bandit feedback.

**Setting (all in `Pool/P0040/FilterShrink.lean`).** Experts live in a linearly ordered type `α` (the entry order, ties
broken arbitrarily), with monotone entry epochs `e : α → ℕ`, epoch losses `c : α → ℕ → ℝ` with `0 ≤ c ≤ Bc`, and an end
epoch `t₁`.
- `Pool.P0040.segLoss c i a b = Σ_{u∈[a,b)} c i u`.
- `Pool.P0040.IsPath e t₁ F j g`: an admissible benchmark path for j. At every epoch u of j's lifespan `[e j, t₁)`,
  `g u` is a filter expert other than j that has entered (`e (g u) ≤ u`). The path switches only at entry epochs of
  filter experts.
- `Pool.P0040.Covered e c t₁ F j :⇔ ∃ g, IsPath … ∧ Σ_{u∈[e j,t₁)} c (g u) u ≤ segLoss c j (e j) t₁ + 1`.
  - This is the cover of Peng–Rubinstein's Definition 4.2. Their benchmark (best present filter expert on each segment
    between consecutive filter entry times) is the minimum over such paths. It is computable from pairwise interval
    losses of pool experts, so it fits in polylog memory.
  - It is also regret-valid: each path step is a pool expert present in that epoch, so an algorithm that is
    competitive per epoch with every pool expert is competitive with any path.
- `Pool.P0040.pr p Q P = Σ_{F⊆Q} p^{|F|}(1−p)^{|Q|−|F|}·[P F]`: the law of a random subset with independent Bernoulli(p)
  inclusions.
- `Pool.P0040.filterSet Cov Q F = (F ∩ Q) ∪ {i ∈ Q \ F : ¬ Cov F i}` for any cover test `Cov`.

**Main results.**
- `Pool.P0040.filterSet_card_le_whp` (user form). Assume a cover test `Cov` implied by `Covered` (e.g. a test on
  estimated losses that passes whenever the true cover holds). Assume also `1 ≤ m`, `1 ≤ K`, `e i < t₁` on Q,
  `Bc·t₁ ≤ 2^(K−1)`, at most `m₃` experts of Q per entry epoch, and `4K(2m+m₃+1) ≤ |Q|`. Then
  `pr p Q (|Q| − |Q|/(4K) + a < |filterSet Cov Q F|) ≤ 2K|Q|^(K+1)(1−p)^m + e^{−a}(1+(e−1)p)^{|Q|}`.
  - With K ≈ log₂ T, m = polylog, p = 1/polylog, pm ≫ K·log|Q| and a = 2p|Q| (for |Q| ≥ polylog), one filter removes
    a 1/(4K) − 2p ≥ 1/(5K) fraction of the pool, except with probability 1/poly.
- `Pool.P0040.shrink_det` (deterministic core). If none of the explicit bad events `Bad1`/`Bad2` occurs for any pivot
  history τ, then `|Q|/(4K) ≤ #{i ∈ Q \ F : Covered F i} + |F|`.
- `Pool.P0040.shrink_prob`: the union bound, giving probability `≤ 2K|Q|^(K+1)(1−p)^m` that this conclusion fails.
- Tools:
  - `Pool.P0040.pr_disjoint`: a fixed A ⊆ Q is missed with probability exactly (1−p)^{|A|}.
  - `Pool.P0040.pr_card_ge`: an exponential-moment (Chernoff) bound on |F|.
  - `Pool.P0040.pr_exists_le`: the union bound.
  - `Pool.P0040.pr_mono`.

**Proof (the scan of PR23's Lemma 4.4), and the gap it fixes.** Pivots j₁ > j₂ > … are taken from F. At step k the
working set is W, its segment start is E = e(j_k), and the margin is 2^k.
- `Dset W E k i`: the EARLIER experts j < i of W with `segLoss j (e i) E − 2^k ≤ segLoss i (e i) E`.
- `Rset`: the experts with at least m of these.
- Case 1 (`success_of_bigR`, `covered_of_chain`): if |R| ≥ |Q|/(4K), every i ∈ R \ F that has an F-member in its
  `Dset` is covered, by the path "that member on [e i, E), then j_k, …, j_1". The chain invariant gives the telescoped
  slack Σ 2^{l−1} = 2^k − 1.
- Case 2 (`step_inv`): otherwise the next pivot is the largest sampled element of W \ R. We remove R, the later-or-tied
  elements, the pivot and its Dset (`nextW`).
- At the last scale, 2^{K−1} ≥ Bc·t₁, so every earlier element is comparable and |W \ R| ≤ m
  (`card_sdiff_Rset_le_of_large`). Case 1 must therefore occur.

**The gap.** PR23's set D_r(i) has no order restriction, but a cover needs the first-segment coverer to have entered
before i. Here `Dset` is restricted to earlier experts. The later elements comparable to the pivot are removed as part of
the later-or-tied set (`Oset`) or of R.

**Simplification.** There is no size-estimation gate. Filtering by F never looks at experts outside F, so experts that are never sampled
  cannot influence it.

**Why it matters.** This is the step every Peng–Rubinstein-based learner needs to keep the pool polylogarithmic:
P0021's K-query learner, P0022's free-observation learner, and P0029's (L1). It is kernel-checked with explicit
parameters and a general cover test, so estimated-loss covers apply directly.
