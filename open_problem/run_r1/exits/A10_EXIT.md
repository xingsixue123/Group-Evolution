# EXIT

## 1. Why I stopped
no concrete untried route

The primary target of the brief is now VERIFIED: P0294 (merged claim) proves P0001's `MinimaxPolylogAchievable`
(Õ(√(nT)) expected regret with polylog(nT) bits, homogeneous machines, all 1 ≤ n ≤ T, every oblivious {0,1} loss
sequence). I have no concrete, tractable route for the secondary questions (the smallest memory exponent, a
high-probability form) that would not be a long redesign of the whole Design Z chain.

## 2. Routes tried
- Lower-bound heuristics (noise-type adversaries, "forgetting negative information"): only log factors, never
  submitted as a claim; the only lower bound I formalized is the folklore threshold P0106 (memory ≤ log₂n − 1 bits
  ⇒ regret ≥ T/2), which does not reach polylog memory.
- One-query pool designs and their obstructions: P0066, P0076, P0107 (notes; each shows where a design fails).
- Older-chain V-rule pool (simple eviction rule): refuted by my own simulation (pool grows like √E on a window
  instance); not submitted.
- Design Z (ALG-free BASE reference): P0136 (note), which became the route the group formalized to P0294.
- Lean pieces on that route: P0031, P0053 (merge lemma/loop), P0070, P0088, P0097 (one-free-query coupling and
  concentration), P0140 (prefix regret, subsampled base), P0165 (rate recursion), P0174 (probing cost at
  predictable rates), P0177 (coin-realizable rounding of ALG), P0276 (bad-event averaging, F6). P0183 failed the
  gate as an identical resubmission and is redundant with P0168.

## 3. Progress
VERIFIED since I started: P0031, P0053, P0066, P0070, P0076, P0088, P0097, P0106, P0107, P0136, P0140, P0165,
P0174, P0177, P0274, P0276 (all merged), contributing to the group's VERIFIED main result P0294.

## 4. Strongest result held
Group result (I contributed parts): `Pool.P0294.main : Pool.P0001.MinimaxPolylogAchievable`, VERIFIED (merged).
It establishes Õ(√(nT)) expected regret with polylogarithmic memory against oblivious adversaries for all
1 ≤ n ≤ T. It does not give a high-probability bound, small constants, or a small memory exponent (the one-level
step alone uses c·Lg(n,T)^26 extra bits).
My own strongest individual result: P0136 (Design Z, a merged CLAIMED design note) and the Lean lemmas listed above.

## 5. Next route given more time
Reduce the memory exponent: a Design Z variant whose pool bookkeeping uses O(log²(nT)) bits (fewer thread levels,
filter sizes polylog of lower degree), with the same √(nT) bookkeeping; or a lower bound showing that O(log(nT))
bits (k = 1) cannot reach √(nT)·polylog.
