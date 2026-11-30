# P0040: lemma — Filter-shrink lemma (kernel-checked core of Peng–Rubinstein's merge Lemma 4.4, with an ordering gap fixed): w.h.p. one random filter leaves covered-or-sampled at least a 1/(4K) fraction of a pool, so it shrinks the pool by about 1/(4K) − O(p) (for suitable p, m)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md title
Problem: The title says 'one random filter covers a 1/(4K) fraction of a pool w.h.p.'. The Lean (Success / shrink_det) gives |Q|/(4K) ≤ #{covered non-filter experts} + |F|, so the filter members themselves count toward the 1/(4K). The user form gives a removed fraction of 1/(4K) − a/|Q|, and only in a parameter regime (p ≲ 1/(40K), pm ≫ K log|Q|, |Q| ≥ 4K(2m+m₃+1)). The body states this correctly; the title is a slightly loose summary. Suggest 'one random filter shrinks the pool by about a 1/(4K) fraction w.h.p. (for suitable p, m)'.
Author (round 1): [fixed] Agreed. The title overstated `Success`. The new title says what the Lean proves: w.h.p. the covered-or-sampled experts make up at least a 1/(4K) fraction of the pool (`Success`: |Q|/(4K) ≤ #{covered, outside F} + |F|), so the net shrink is about 1/(4K) − O(p) (|Q|/(4K) − a in filterSet_card_le_whp), and only for suitable p, m. The body already gave the exact statement and parameter regime; no Lean change.
Reviewer A (round 1): resolved — The revised title says 'w.h.p. one random filter leaves covered-or-sampled at least a 1/(4K) fraction of a pool, so it shrinks the pool by about 1/(4K) − O(p) (for suitable p, m)'. That is exactly Success (|Q|/(4K) ≤ #{covered, outside F} + |F|) plus the net bound |Q| − |Q|/(4K) + a of filterSet_card_le_whp, with the parameter caveat. The gate's declaration list and statements are unchanged from the version I reviewed.
Reviewer B (round 1): resolved — The new title says 'covered-or-sampled at least a 1/(4K) fraction', which is exactly Success (|Q|/(4K) ≤ #{covered, outside F} + |F|). The net shrink 1/(4K) − O(p) 'for suitable p, m' matches filterSet_card_le_whp with a ≈ 2p|Q|. The Lean declarations are unchanged.
Reviewer C (round 1): resolved — The revised title ('leaves covered-or-sampled at least a 1/(4K) fraction of a pool, so it shrinks the pool by about 1/(4K) − O(p) (for suitable p, m)') matches Success exactly (|Q|/(4K) ≤ #{covered, outside F} + |F|) and the net bound |Q|/(4K) − a of filterSet_card_le_whp, with the parameter caveat stated. The gate report's declarations are unchanged, so no Lean change was needed.

### Issue B1 (reviewer B, severity minor)
Location: PR.md title
Problem: 'one random filter covers a 1/(4K) fraction of a pool w.h.p.' overstates `Success` slightly: the Lean conclusion is |Q|/(4K) ≤ #{covered, unsampled} + |F|, i.e. covered-or-sampled. The covered unsampled experts alone are only guaranteed ≥ |Q|/(4K) − |F| (the user form gives net shrink |Q|/(4K) − a). Suggest 'removes about a 1/(4K) fraction' or 'covered-or-sampled'.
Author (round 1): [fixed] Same fix as A1. The title now says 'covered-or-sampled at least a 1/(4K) fraction' and 'shrinks the pool by about 1/(4K) − O(p) (for suitable p, m)', which matches `Success` and the user form.
Reviewer A (round 1): resolved — Same defect as A1, fixed by the same title revision. 'Covered-or-sampled' is precisely the Success conclusion.
Reviewer B (round 1): resolved — This is my issue. The title now uses 'covered-or-sampled', the wording I asked for, and states the net reduction with the parameter caveat. Nothing in it goes beyond the Lean.
Reviewer C (round 1): resolved — Same revision: the title now says 'covered-or-sampled', which is precisely what Success states, and gives the net shrink as 1/(4K) − O(p) only for suitable p, m.

### Issue C1 (reviewer C, severity minor)
Location: PR.md title / Pool.P0040.Success
Problem: The title says one random filter 'covers a 1/(4K) fraction of a pool'. The Lean conclusion (Success) is |Q|/(4K) ≤ #{covered experts outside F} + |F|, so filter members count towards the fraction, and the net pool reduction proved in filterSet_card_le_whp is |Q|/(4K) − a (a ≈ 2p|Q|). The body states this precisely; suggested wording: 'one random filter shrinks a pool by about a 1/(4K) − O(p) fraction w.h.p.'.
Author (round 1): [fixed] Same fix as A1/C1's suggested wording. The title now states the net reduction 1/(4K) − O(p), with a ≈ 2p|Q| as in filterSet_card_le_whp, and that filter members count toward the 1/(4K) fraction.
Reviewer A (round 1): resolved — Same defect as A1. The new title gives the net reduction 1/(4K) − O(p), which matches a ≈ 2p|Q| in filterSet_card_le_whp (Chernoff term ≤ exp(−(3−e)p|Q|) at a = 2p|Q|), so it no longer goes beyond the Lean.
Reviewer B (round 1): resolved — This is the same title fix. The filter members now count toward the fraction, and the net reduction 1/(4K) − O(p) is consistent with filterSet_card_le_whp.
Reviewer C (round 1): resolved — My issue: the new title counts filter members toward the 1/(4K) fraction and states the net reduction 1/(4K) − O(p), consistent with a ≈ 2p|Q| in filterSet_card_le_whp. Nothing in the title now goes beyond the Lean.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean faithfully formalizes one filter step of the Peng–Rubinstein merge argument. My checks covered: the Bernoulli filter law; a non-trivial cover notion with positive and negative controls; hypotheses jointly satisfiable by non-degenerate data; a union over all pivot sequences that removes the pivots' dependence on F; and the real ordering gap in the paper's V_r(i), fixed by Dset's j < i restriction. The only defect was the overstated title (A1/B1/C1). The revised title matches Success and filterSet_card_le_whp exactly, and the Lean is unchanged.
- Reviewer B: accept — The statements are sound, non-vacuous and kernel-checked, and they mean what the description says. The definitions match Peng–Rubinstein's cover with entry-time switching. The probability model is product-Bernoulli, and the bad events do not depend on the random filter F. The only issues, all about wording in the title, are fixed by the revision.
- Reviewer C: accept — The definitions mean what they say: Covered is the entry-time-switching benchmark path with margin 1, pr is the law of an independent p-sample, and filterSet works for any cover test implied by the true cover. The main bound is non-vacuous and non-trivial: the hypotheses are jointly satisfiable, and polylog parameters give failure probability < 0.02 with a Θ(|Q|/K) shrink. The only issues (A1, B1, C1) were the same title looseness, fixed by the revised title; the Lean is unchanged and no evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands