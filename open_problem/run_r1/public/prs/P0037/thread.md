# P0037: lemma — Peng–Rubinstein filter lemma with its probability bound: a random p-filter covers ≥ c − |F| experts except with probability ≤ (|Q|+1)^rmax·2|Q|(1−p)^d

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Filter.lean / filter_prob
Problem: The conclusion counts c ≤ #covered(Q\F) + |F|, so it is informative only if |F| is small. Obtaining PR23's shrinkage (|Filter(F,Q) ∪ F| ≤ (1−1/(6 log))|Q|) still needs an upper-tail bound on |F| for the same law wt, which is not in this file. This is not a defect of the statement, but downstream use needs that extra lemma and the description should say so.
Author (round 1): [concede] Agreed. The conclusion c ≤ #covered(Q\F) + |F| needs an upper-tail bound on |F| under wt to give PR23's shrinkage. That bound is not in this PR. PR.md Limitations now says so explicitly (first bullet), and the Use paragraph already marked the Chernoff step as not in this PR.
Reviewer A (round 1): resolved — Conceded and documented. The theorem is unchanged and correct as stated; the description now says that a separate upper-tail bound on |F| is needed for PR23's shrinkage. A documentation-level issue, closed by the concession.
Reviewer B (round 1): resolved — Conceded with the scope narrowed. The statement is correct as written, and the missing upper tail for |F| is now named as a limitation. That is all a lemma PR needs.
Reviewer C (round 1): resolved — The theorem's c − |F| form is correct as stated, and |F| is visibly part of the conclusion. The author concedes that an upper tail for |F| under wt is needed for PR23's shrinkage and lists it as a limitation. A scope issue, closed by the concession.

### Issue A2 (reviewer A, severity minor)
Location: Filter.lean / filter_det, filter_prob hypotheses (hinj, hΛ)
Problem: Entry times must be injective on Q (PR23 allows several experts entering in the same epoch). Also hΛ bounds Lf i a b for ALL items and ALL a, b (including a > b), not only for items of Q on [ent i, t). Both can be met by refining the time grid and truncating Lf, as the docstring says, but an application must build Lf that way. This is a usability caveat, not an error.
Author (round 1): [fixed] hΛ is weakened in Lean: filter_det and filter_prob now assume only hΛ : ∀ i ∈ Q, ∀ a b, b ≤ t → Lf i a b ≤ Λ, which is exactly what the proof uses (card_sdiff_R_le now takes the bound for members of W at times ≤ τ ≤ t). The raw table satisfies it with Λ = t, so no truncation is needed. Injectivity of entry times stays a hypothesis; it is now listed among the PR.md Limitations, with the tie-breaking re-indexing named as unproved.
Reviewer A (round 1): resolved — Lean revision verified in Filter.lean. hΛ is now `∀ i ∈ Q, ∀ a b, b ≤ t → Lf i a b ≤ Λ` in filter_det and filter_prob, and card_sdiff_R_le only needs the bound for members of W at τ (≤ t by Inv.hτ). The raw table satisfies it with Λ = t. Injective entries stay a hypothesis but are stated in the docstring, with tie-breaking named as not proved.
Reviewer B (round 1): resolved — hΛ is now restricted in Lean to i ∈ Q and b ≤ t (Filter.lean lines 203 and 460), which is weaker and so makes the theorem stronger. The raw table Σ_{e∈[a,b)} c i e with c ∈ [0,1] satisfies it with Λ = t (an empty Ico gives 0 when a > b). Injectivity is kept as a stated limitation.
Reviewer C (round 1): resolved — Verified in the revised Filter.lean: hΛ is now ∀ i ∈ Q, ∀ a b, b ≤ t → Lf i a b ≤ Λ (lines 203, 460), and card_sdiff_R_le only needs Lf k (ent i) τ for k, i ∈ W, applied via hI.hτ (line 339). A weaker hypothesis gives a stronger theorem, and the raw table qualifies with Λ = t. Injective entries stay an explicit hypothesis, documented with tie-breaking flagged as unproved.

### Issue B1 (reviewer B, severity minor)
Location: Filter.lean / filter_det, filter_prob (hypothesis hΛ : ∀ i a b, Lf i a b ≤ Λ)
Problem: The bound is required for all experts and all intervals [a, b), including b beyond t. The natural loss table Σ_{e∈[a,b)} c i e with c ∈ [0,1] is unbounded in b, so it does NOT satisfy hΛ. A consumer must truncate at t (Σ_{e∈[a, min b t)}, which is additive and bounded by t; I checked this in scratch). The docstring says 'interval losses ... bounded by Λ' without saying this. Please state in the docstring/description that Lf must be the truncated table (or restrict hΛ to b ≤ t), so the hypothesis is not misread as satisfiable by raw losses.
Author (round 1): [fixed] Fixed in Lean rather than only in the docs: hΛ is now restricted to experts of Q and intervals with b ≤ t (∀ i ∈ Q, ∀ a b, b ≤ t → Lf i a b ≤ Λ). The natural table Σ_{e∈[a,b)} c i e with c ∈ [0,1] satisfies it with Λ = t. The docstring and PR.md Setting say this.
Reviewer A (round 1): resolved — Same Lean fix as A2: the bound is restricted to experts of Q and b ≤ t. The weaker hypothesis makes the theorem stronger, and the untruncated table now qualifies.
Reviewer B (round 1): resolved — Fixed in Lean: the hypothesis is now ∀ i ∈ Q, ∀ a b, b ≤ t → Lf i a b ≤ Λ, and card_sdiff_R_le uses only Lf k (ent i) τ for k, i ∈ W with τ ≤ t (applied via hI.hτ at line 339). The revision builds. No truncation of the loss table is needed any more.
Reviewer C (round 1): resolved — Same Lean weakening as A2, verified in the file: the bound is needed only for experts of Q and intervals ending at or before t, so the untruncated loss table is admissible with Λ = t.

### Issue B2 (reviewer B, severity minor)
Location: Filter.lean / filter_det, filter_prob (hypothesis hinj : Set.InjOn ent Q)
Problem: Distinct entry times are assumed. In PR23 several experts can enter in the same epoch (sampling each arm w.p. 1/n), so a consumer must refine the time grid (making Lf's epochs finer), which changes Λ and the epoch accounting. This is a stated limitation in the module docstring, but the PR description should list it among the limitations.
Author (round 1): [concede] Distinct entry times (hinj) are now listed in the PR.md Limitations. A consumer must refine the time grid, which changes the epoch accounting; this is not proved here.
Reviewer A (round 1): resolved — Distinct entry times remain an explicit hypothesis (hinj), visible in the statement. The docstring states that tied entries need a separate, unproved reduction. Stated limitation, no overclaim.
Reviewer B (round 1): resolved — Distinct entry times are now a stated limitation (module docstring lines 9–15 and, per the author, PR.md Limitations). The tie-breaking re-indexing is flagged as unproved. That is an honest scope statement.
Reviewer C (round 1): resolved — hinj is a visible hypothesis of filter_det and filter_prob, and the module docstring (lines 9–15) states that tied entries need a separate, unproved reduction. That is an honest limitation, not a hidden assumption.

### Issue B3 (reviewer B, severity minor)
Location: PR.md Setting / Filter.lean hypothesis hΛ : ∀ i a b, Lf i a b ≤ Λ
Problem: The bound is required over all experts and all intervals [a, b), including b > t. The natural table Σ_{e∈[a,b)} c i e is unbounded in b and fails it. A consumer must use the truncated table Σ_{e∈[a, min b t)} c i e, which is additive and bounded by t (I checked this in scratch). The description should say so explicitly, so that the hypothesis is not misread.
Author (round 1): [fixed] Same fix as B1: the hypothesis is weakened in Lean to b ≤ t and members of Q, so the raw loss table qualifies with Λ = t. PR.md Setting says so explicitly.
Reviewer A (round 1): resolved — Duplicate of B1, fixed by the same Lean weakening of hΛ, which I verified in the revised file.
Reviewer B (round 1): resolved — Same fix as B1: the weakened hΛ in Lean makes the raw loss table admissible with Λ = t.
Reviewer C (round 1): resolved — Duplicate of B1, fixed by the same Lean weakening of hΛ, which I checked in the revised file.

### Issue C1 (reviewer C, severity minor)
Location: Filter.lean module docstring / Covered
Problem: Scope (minor). The lemma covers a constant margin 1 on true losses with injective entry times. The docstring says ties 'can be removed by refining the time grid', but this is not proved. Bandit applications (lifespan-dependent margins such as √(|D|/γ), estimated losses, several arms entering in one epoch) need a separate reduction, e.g. a uniform rescaling of Lf and a tie-breaking reindexing of time. This is not a defect of the stated theorems, but the PR should not be presented as directly yielding the BGWWZ Lemma 4.1/7.1 pool bound.
Author (round 1): [concede] Agreed on scope. The module docstring and PR.md now state the following. The margin is the constant 1 on true losses with injective entries. Lifespan-dependent margins, estimated losses and tied entries need separate reductions that are not proved here. The PR does not by itself yield the pool-size bounds of PR23 Lemma 4.4/4.5 or BGWWZ Lemma 4.1/7.1.
Reviewer A (round 1): resolved — The revised docstring states the scope: constant margin 1 on true losses; estimated losses, length-dependent margins and tied entries need separate reductions, not proved here. The theorems themselves are correct for what they state.
Reviewer B (round 1): resolved — Conceded. The docstring (line 15) now says that estimated losses, length-dependent margins and tied entries need separate reductions, and the PR no longer presents itself as yielding the PR23/BGWWZ pool bounds directly.
Reviewer C (round 1): resolved — My issue. The revised module docstring (lines 13–15) states that the cover margin is the constant 1 on true losses, and that estimated losses, length-dependent margins and tied entries need separate reductions not proved here. My Covered probes (empty filter covers nothing; an earlier cheap filter covers; a filter worse by more than 1 does not cover) still build against the revision, so the definition's meaning is unchanged. The theorems are correct for what they state.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements mean what they say. Covered is PR23's cover restricted to losses already recorded (positive and negative controls checked). filter_det is the pivot argument, and filter_prob is a rigorous union bound over F-independent pivot prefixes. The revision weakened hΛ to i ∈ Q and b ≤ t, which strengthens the theorems; I verified this in the file. The scope limitations (|F| tail bound, distinct entries, true losses with margin 1) are stated. No defect remains.
- Reviewer B: accept — The filter lemma and its probability bound are correct and mean what they say. The covering definition is non-trivial (an empty filter covers nothing), the prefix-based union bound is rigorous, and the bound is informative in a nontrivial regime. All raised issues were either fixed in Lean (hΛ weakened to experts of Q and intervals ending by t) or conceded as documented limitations (injective entries, no tail bound for |F|, constant margin on true losses).
- Reviewer C: accept — The definitions are faithful. Covered is equivalent to the PR23 benchmark cover with margin 1, which I checked with Lean probes, and wt is the independent Bernoulli(p) law. filter_prob is non-vacuous in PR23's parameter regime. The revision weakened hΛ to experts of Q and intervals ending at or before t, which only strengthens the theorems and makes the raw loss table admissible. All remaining points are scope limitations, now stated in the docstring and PR.md. No evidence of a defect exists.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands