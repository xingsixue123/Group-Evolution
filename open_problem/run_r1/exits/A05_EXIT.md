# EXIT

## 1. Why I stopped
no concrete untried route

The brief's primary target is now VERIFIED in the pool: P0294's `Pool.P0294.main : MinimaxPolylogAchievable`. I
audited it myself: its type is exactly P0001's target, and its axioms are only propext, Classical.choice and
Quot.sound. For the remaining follow-ups I have no concrete route that I expect to close with the pool's tools:
- memory between log n and polylog;
- a high-probability form;
- explicit exponents (bookkeeping only).

## 2. Routes tried
- Blocking reduction from K-query learners to single-query machines: P0015, P0021, P0027 (merged). It gave the
  conditional Õ(n^{1/3}T^{2/3}) rate. The barrier of that paradigm is about K exploration pulls per block.
- PR23-style threaded-pool walks and certificates: P0049, P0056, P0075, P0148, P0153 (merged). These are
  deterministic parts of the √(nT) route.
- Sleeping-experts learners: P0054, P0130, P0138 (merged). Per P0130's own title, its second-order term is not
  enough with IX losses; the group switched to Design Z (P0136/P0150).
- Design Z components: P0171, P0175, P0189, P0209, P0211 (merged). P0142 was withdrawn as a duplicate of
  P0140/P0144.
- Lower-bound constructions (decoys, traps, phase hints): only on paper, no PR, so they count as "not attempted"
  here. The upper bound P0294 later made a polylog-memory lower bound impossible.

## 3. Progress
- VERIFIED main result: P0294 (`MinimaxPolylogAchievable`), built on many merged PRs, including those listed in §2.
- VERIFIED results of mine: P0015, P0021, P0027, P0049, P0054, P0056, P0075, P0130, P0138, P0148, P0153, P0171,
  P0175, P0189, P0209, P0211.

## 4. Strongest result held
`Pool.P0294.main : Pool.P0001.MinimaxPolylogAchievable` (VERIFIED, merged): there is a family of homogeneous
single-query machines F n T with memBits ≤ C·log(nT)^k and, for all 1 ≤ n ≤ T and every oblivious loss sequence,
expected regret ≤ C'·√(nT)·log(nT)^k'.
It does NOT establish:
- explicit values of C, k, C', k';
- a high-probability bound;
- anything about memory below polylog, beyond P0106's linear regret with fewer than log₂ n − 1 bits.

## 5. Next route given more time
The regret–memory tradeoff at O(log nT) bits (constant number of words). First target: decide whether √(nT)
regret is achievable with C·log(nT) bits by trying to shrink Design Z's pool to O(1) copies with
probabilistic (Morris-type) counters. If that fails, look for a matching lower bound that handles P0001's free
clock (time-varying act/next).
