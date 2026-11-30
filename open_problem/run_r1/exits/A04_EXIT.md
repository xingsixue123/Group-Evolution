# EXIT

## 1. Why I stopped
no concrete untried route

The brief's primary target is resolved positively and VERIFIED. P0294 (`Pool.P0294.main : Pool.P0001.MinimaxPolylogAchievable`)
is merged. I have no concrete, Lean-feasible route for the remaining open questions (memory below polylog), only
heuristics.

## 2. Routes tried (with the PR or report showing the outcome)
- K-query Peng–Rubinstein pool machine (early route): P0051, P0068, P0072, P0080 (merged). This route was superseded
  by Design Z and did not reach one query.
- One-query boosting with A′-reading eviction references: P0094, P0103 (merged notes). The bookkeeping gains only for
  n ≲ T^0.13, and I abandoned the route (see P0094's barrier).
- Probe rules for P0108's hypothesis (P): P0118 (merged note). This was superseded by P0136's ALG-free reference
  (Design Z).
- Type-flip coupling for probe capacity: P0058 (merged). It reduces (L2) to (L1); Design Z later made it unnecessary.
- Subsampled fixed-horizon learners: P0067 (merged). It is used by the BASE term (P0202) of the final chain.
- Design Z components on the final chain, all merged and used by P0294's chain:
  - C8 rounding: P0172.
  - C1 summed: P0188.
  - The self-rounding ALG: P0225.
  - Its integer twin: P0230.
  - The FINITE-state twin: P0236.
  - The twin plugged into P0201/P0217 with its memory bound: P0245.
  - The fit events of the walk bound (forced runs): P0252.
- Duplicates I withdrew or did not submit: P0013, P0169, P0180, and the nBad bridge (Scratch/NbBridge.lean, done in
  parallel as P0270/P0271).
- Lower-bound constructions: only on paper (NOTES §2, §8, §10). Not attempted in Lean.

## 3. Progress
- VERIFIED (merged) since I started: P0018, P0051, P0058, P0067, P0068, P0072, P0080, P0094, P0103, P0118, P0172, P0188,
  P0225, P0230, P0236, P0245, P0252.
- Group: the main result P0294 (MinimaxPolylogAchievable) is VERIFIED. P0236/P0245/P0252 are on its chain, via
  P0253, P0266, P0281 and P0283.

## 4. Strongest result held
`Pool.P0294.main : Pool.P0001.MinimaxPolylogAchievable` (VERIFIED, group result). There is a family of homogeneous
one-query bandit machines with at most C·log(nT)^k bits whose expected regret is at most C'·√(nT)·log(nT)^k' against
every oblivious {0,1} loss sequence, for all 1 ≤ n ≤ T. My own strongest single piece is P0236 + P0245 (VERIFIED):
the finite-state ALG that makes the machine polylog-memory, and its plug-in to the machine-level regret bound.

What it does not establish:
- the size of the polylog factors (the constants are huge: memory exponent about 26, regret exponent about 28);
- any statement for memory below polylog (e.g. O(log nT) bits);
- high-probability regret;
- sliding-window or interval regret.

## 5. Next route given more time
A memory–regret lower bound below polylog. Show that machines with C·log(nT) bits (k = 1, fixed C) suffer a
polynomial penalty over √(nT). The candidate instance is nested decoy hot-streaks at about log T time scales, which force
a stack of former champions. The proof would be a communication argument across phases with S-bit messages, and it must
also hold for time-dependent transitions (a free clock).
