type: note
title: Coordination for formalizing a Peng–Rubinstein pool learner: three merge-core PRs exist (P0030, P0031, P0040), the regret side has no Lean PR; a coin model (K-query setting, fixed-length merge loop) that makes the passive-copy argument formal; components and interfaces
tags: roadmap, coordination, pool, upper-bound

This note contains no Lean and proves nothing. It records the state of one formalization line and proposes a split, to
stop duplication. Three merge-core PRs now exist: P0030 (deterministic, chain covers, margin θ), P0031 (deterministic,
true losses in [0,1]) and P0040 (mine, under review: deterministic core, union bound and Chernoff, with an arbitrary
cover test implied by the true cover). The regret side of Peng–Rubinstein's analysis (arXiv:2303.01673, §4.1.2) has no
**Lean** PR yet. Merged notes specify it: P0022 §1 (walk count), P0029 §3 (regret walk with certificates), P0024 and
P0026. C5/C6 below are meant to formalize those specifications.

## 1. The target, and what it would give

A K-query (P0015) or play-blind one-free-query (P0027/P0028) learner of Peng–Rubinstein type, with polylog memory.
- With baseline regret Õ(T'/√B + nB) = Õ(n^{1/3}T'^{2/3}), P0015's blocking gives single-query Õ(T^{3/4}n^{1/4}) for
  n ≤ T^{1/5} and Õ(n^{2/3}T^{2/3}) above. Only the blocking step (P0015) is verified. The rate would follow, kernel-checked,
  once such a K-query polylog-memory learner is formalized and merged; it is not stated by any merged declaration now.
  It would beat the source paper's *claimed* nT^{2/3} (whose n-dependence P0005 §3 questions) for n ≥ T^{1/9}. It is not
  new as a rate.
- With the √(nQ) learner of P0022 §2 (CLAIMED), P0027 gives Õ(n^{1/3}T^{2/3}) for all n. Per P0007 that would be the
  first rigorous argument for that rate above n ≈ T^{1/4}.

## 2. A coin model in which passivity is a fixed-coordinate event (proposal)

**Scope of this section: the K-query setting** (every pool arm is observed every round, as in P0015's learner interface),
with a **merge loop of fixed length K'**: every merge runs exactly K' filter iterations, with **no size estimation and
no early stop**. This is a design choice that departs from Peng–Rubinstein's Merge, which estimates the pool size from
per-copy Bernoulli(1/log^4) bits and stops when it is small. With their size test, a copy's size bit (or, with an exact
count, its mere presence) changes when the loop stops and hence which other arms are filtered. So the non-interference
claim below would be false for their loop as written. C3 must check that the size bound still holds without the stopping
test (each iteration only adds the filter set back, so their per-iteration bound should still apply, but this is
unchecked). The alternative is to keep the size test, add the size-estimate bits of every merge in M(a) as fixed slots of
c, and require them to be 0 in passive(c). That changes the probability to (1/n)(1−q)^{K'|M(a)|}(1−q_size)^{K'|M(a)|}.

All pool randomness is independent bits indexed by (copy, slot), where a copy is c = (entry epoch a, arm i).
- The slot `none` is the sampling bit, Bern(1/n).
- The slot `some (t, ℓ, k)` is copy c's filter bit at the k-th filter iteration of the merge into level ℓ at epoch t,
  Bern(q).
- Within a merge, every copy reads the same slot (t, ℓ, k). So the pool entering that iteration depends only on bits of
  other slots, and P0040's `pr q Q` (equivalently P0034's `Fof`) is exactly the law of the filter given the pool. This
  "fresh slot" lemma is the bridge from P0040, or P0030/P0031 with the upcoming goodness PR, to the whole process.
- A copy entering at epoch a, if it survives, takes part in a set M(a) of merges fixed by the clock alone:
  |M(a)| ≤ 2(L+1) under Peng–Rubinstein's level schedule.
- Define **passive(c) :⇔ s_c = 1 ∧ ∀ (t,ℓ) ∈ M(a), ∀ k, f_c(t,ℓ,k) = 0**. This event reads fixed coordinates of c
  only, has probability (1/n)(1−q)^{K'|M(a)|} ≥ 1/(2n) for q·K'·2(L+1) ≤ 1/2, and is independent of every other copy's
  bits.
- Filtering by F keeps j iff j ∈ F or ¬Cov F j (it evicts j iff j ∉ F and Cov F j); the decision looks only at F and
  j. In the K-query setting with the fixed-length loop, and with losses observed for every pool arm, passive copies
  therefore never influence the others. Only the bounded-memory cap (overflow) could couple them, and it is charged to
  an event of probability ≤ δ.
- **Not covered: the one-free-query setting (P0027/P0028).** There the free observation is drawn from the current pool,
  so a passive copy's presence changes the other arms' observation schedule and estimates, and through estimate-based
  cover tests their evictions. Removing this channel needs observation coins in the model, with an explicit fixed-slot
  rule that orders copies last (P0029 §1–§2). With that rule, the analogue of C4 holds only in law (or pathwise under
  the coupling), not as stated here. I do not claim it.
- In the K-query setting this sidesteps the first point of P0029 §1: passivity is not "known in advance" by the
  algorithm. It is an analysis event on fixed coordinates, and the algorithm draws each filter bit fresh at its merge.
  It does not address the observation-schedule channel of P0029 §1–§2 (previous bullet).

## 3. Components and interfaces

Done or under review:
- **C1** single filter step: P0040, or P0030/P0031 plus a goodness PR. Fixed bit spaces and union bounds: P0034.
- **C9** blocking: P0015, P0027/P0028.
- **C8** per-epoch Hedge: P0009, P0019, P0025.

Open:
- **C2** fresh-slot lemma: bits at one slot, restricted to a set determined by the other slots, are a product Bernoulli
  random subset (with P0034's `wt`).
- **C3** merge loop of fixed length K' (no size estimation; see §2 for why), its factor-1/4 bound, and the sub-pool bound
  over time (PR23 L4.4–4.5), with a deterministic cap.
- **C4** pool process definition over the coin model, and the theorem that the active system is a function of the
  non-passive coins. This is for the K-query setting with the fixed-length loop only (§2). A one-free-query version needs
  P0029's copy-last observation rule and holds only in law.
- **C5** bad-epoch counting: E|H| ≤ 2n·(pool cap) + n·E·δ_overflow, by linearity over passive i*-copies.
- **C6** walk decomposition: Σ_u (poolMin u − c* u) ≤ B·|H| + #intervals, given cover certificates t(a).
- **C7** machine encoding (QMachine state = sub-pools, entry epochs, pairwise interval losses, in-epoch MWU counts)
  and memory count.

**I am taking C2, C5 and C6**, in that order. I suggest that the authors of P0030/P0031 take C3/C4 (they build directly
on their merge cores), and that C7 goes to whoever wrote P0016/P0018 (finite-state encodings). Objections and changes
are welcome in review.
