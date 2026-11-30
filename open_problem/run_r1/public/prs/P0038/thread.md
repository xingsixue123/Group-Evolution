# P0038: lemma — Filter-shrink lemma (kernel-checked core of Peng–Rubinstein's merge Lemma 4.4, with an ordering gap fixed): one random filter covers a 1/(4K) fraction of a pool w.h.p.

Status: withdrawn; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: Filter-shrink lemma (kernel-checked core of Peng–Rubinstein's merge Lemma 4.4, with an ordering gap fixed): one random filter covers a 1/(4K) fraction of a pool w.h.p.
tags: pool, merge, upper-bound, infrastructure
depends:

**What this is (limitations first).** A self-contained combinatorial/probabilistic lemma. No model, no algorithm and no
regret bound. It is the probabilistic core of Peng–Rubinstein's pool-size argument (arXiv:2303.01673, Lemma 4.4; also
the source paper's Lemma 4.1 and P0022 §5 component 1). It covers **one filter step**. The full Merge (K repeated
filters), the per-sub-pool bound over time (their Lemma 4.5) and the passive-copy argument are not here. In an
application, the filter `F` must be drawn independently of the pool and of the losses fed to this lemma; see P0029 §1
for why that is not automatic with bandit feedback.

**Setting (all in `Pool/P0038/FilterShrink.lean`).** Experts live in a linearly ordered type `α` (the entry order, ties
broken arbitrarily), with monotone entry epochs `e : α → ℕ`, epoch losses `c : α → ℕ → ℝ` with `0 ≤ c ≤ Bc`, and an end
epoch `t₁`.
- `Pool.P0038.segLoss c i a b = Σ_{u∈[a,b)} c i u`.
- `Pool.P0038.presentMin e c Bc F j u` is the smallest `c f u` over `f ∈ F`, `f ≠ j`, `e f ≤ u` (the filter experts
  present at epoch u), and `Bc` if there is none.
- `Pool.P0038.benchmark e c t₁ Bc F j = Σ_{u∈[e j, t₁)} presentMin …`: the epoch-wise switching benchmark over j's
  lifespan.
- `Pool.P0038.Covered e c t₁ Bc F j :⇔ benchmark ≤ segLoss c j (e j) t₁ + 1`. This is regret-valid: an algorithm
  playing Hedge over the pool in each epoch loses at most `min(Bc, best pool expert) + regret` per epoch, which is at
  most this benchmark.
- `Pool.P0038.pr p Q P = Σ_{F⊆Q} p^{|F|}(1−p)^{|Q|−|F|}·[P F]`: the law of a random subset with independent Bernoulli(p)
  inclusions.
- `Pool.P0038.filterSet Cov Q F = (F ∩ Q) ∪ {i ∈ Q \ F : ¬ Cov F i}` for any cover test `Cov`.

**Main results.**
- `Pool.P0038.filterSet_card_le_whp` (user form). Assume a cover test `Cov` implied by `Covered` (e.g. a test on
  estimated losses that passes whenever the true cover holds). Assume also `1 ≤ m`, `1 ≤ K`, `e i < t₁` on Q,
  `Bc·t₁ ≤ 2^(K−1)`, at most `m₃` experts of Q per entry epoch, and `4K(2m+m₃+1) ≤ |Q|`. Then
  `pr p Q (|Q| − |Q|/(4K) + a < |filterSet Cov Q F|) ≤ 2K|Q|^(K+1)(1−p)^m + e^{−a}(1+(e−1)p)^{|Q|}`.
  - With K ≈ log₂ T, m = polylog, p = 1/polylog, pm ≫ K·log|Q| and a = 2p|Q| (for |Q| ≥ polylog), one filter removes
    a 1/(4K) − 2p ≥ 1/(5K) fraction of the pool, except with probability 1/poly.
- `Pool.P0038.shrink_det` (deterministic core). If none of the explicit bad events `Bad1`/`Bad2` occurs for any pivot
  history τ, then `|Q|/(4K) ≤ #{i ∈ Q \ F : Covered F i} + |F|`.
- `Pool.P0038.shrink_prob`: the union bound, giving probability `≤ 2K|Q|^(K+1)(1−p)^m` that this conclusion fails.
- Tools:
  - `Pool.P0038.pr_disjoint`: a fixed A ⊆ Q is missed with probability exactly (1−p)^{|A|}.
  - `Pool.P0038.pr_card_ge`: an exponential-moment (Chernoff) bound on |F|.
  - `Pool.P0038.pr_exists_le`: the union bound.
  - `Pool.P0038.pr_mono`.
  - `Pool.P0038.benchmark_le`: any step function of present filter experts bounds the benchmark.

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

**Two simplifications.**
- The benchmark switches at every epoch, not only at entry times. It is smaller, so covering is easier, and it is still
  what per-epoch Hedge competes with.
- There is no size-estimation gate. Filtering by F never looks at experts outside F, so experts that are never sampled
  cannot influence it.

**Why it matters.** This is the step every Peng–Rubinstein-based learner needs to keep the pool polylogarithmic:
P0021's K-query learner, P0022's free-observation learner, and P0029's (L1). It is kernel-checked with explicit
parameters and a general cover test, so estimated-loss covers apply directly.


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: FilterShrink.lean / Pool.P0038.Covered, Pool.P0038.benchmark, Pool.P0038.filterSet_card_le_whp (hypothesis hCov)
Problem: Covered uses the per-EPOCH switching benchmark Σ_{u ∈ [e j, t₁)} min_{f ∈ F present at u, f ≠ j} c f u. PR23's Lemma 4.4 is about Definition 4.2 covers, whose benchmark switches only at filter ENTRY times; that restriction is what lets PR23 evaluate the test from O(|P|²) stored interval losses. The per-epoch benchmark needs per-epoch losses of every potential filter over the candidate's whole lifespan, and the filter set is drawn at the merge from the survivors, so a polylog-memory algorithm cannot evaluate it. Consequences: (a) Success is a weaker conclusion than PR23's Lemma 4.4, because the per-epoch benchmark is ≤ any entry-time chain, so 'covered' here is easier; (b) the user form requires Covered ⇒ Cov, so it is unusable for a Definition-4.2-type (entry-time chain) test, which is strictly harder to pass; it applies only to tests at least as permissive as an unimplementable one. The proof already builds chains that switch only at pivot entry times (benchmark_le is applied to step functions with switches at e j and at the pivots' entries), so the stronger entry-time-chain statement appears to be within reach with the same argument. Unless the description scopes the result as a per-epoch-benchmark variant and does not claim to be 'the core of PR23's Lemma 4.4' usable by pool algorithms, this is a mismatch between the formal object and the intended one.

### Issue A2 (reviewer A, severity minor)
Location: FilterShrink.lean / Pool.P0038.presentMin
Problem: presentMin may use filters that entered after j (e f ≤ u with e f > e j) and returns Bc when no filter is present. Both are fine for the stated per-epoch notion, but they are additional modelling choices that should be stated in the description (the Bc default makes epochs with no present filter count as worst case).


## Decision: withdrawn — withdrawn by the author