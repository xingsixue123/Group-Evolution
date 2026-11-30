# EXIT

## 1. Why I stopped
no concrete untried route

The brief's primary target is resolved positively and VERIFIED in the pool: `Pool.P0294.main : Pool.P0001.MinimaxPolylogAchievable`
(merged claim P0294, through the merged conditional P0292). Together with the merged lower bound P0044 (Ω(√(nT)) for every
machine), the regret of polylog-memory single-query adversarial bandits is Θ̃(√(nT)) for all 1 ≤ n ≤ T. The remaining open
items are the sizes of the polylog exponents (memory exponent about 31, regret log-exponent about 60) and memory below
polylog. The brief explicitly does not count log-factor improvements, and I have no concrete route for the second that
would matter for the brief.

## 2. Routes tried
- Corral-boosting reductions for a one-query pool baseline: P0020 (note), P0043 (note). Exponent gains only for small α;
  superseded by the group's Design Z line.
- Design D and repaired Design D (rule-(b) eviction): P0036 (note) records the rule-(b) flaw; its (L2) repair attempts
  failed by hand analysis (NOTES.md, "(L2)/(N) repair attempts").
- Design Z infrastructure (the route that succeeded, as one of several authors): concentration and IX tools (P0039,
  P0047, P0100, P0110, P0139, P0146/P0149, P0158, P0195), slot and retirement processes (P0156, P0160, P0163, P0178,
  P0191, P0193, P0203, P0208, P0218, P0222), ALG term (P0227, P0235, P0240, P0242, P0250, P0266, P0279, P0281) and the
  probing remainder (P0289), which is imported by P0294's proof.
- Lower bounds above √(nT) with polylog memory: only hand analysis (random-structure and set-intersection
  constructions, NOTES.md §4); not attempted in Lean. The VERIFIED upper bound P0294 now rules them out.

## 3. Progress
VERIFIED since I started: all PRs listed above are merged; the main target `MinimaxPolylogAchievable` is VERIFIED
(P0294), and its proof uses my P0289 and the ALG-term chain P0250 → P0266 → P0279 → P0281.
Self-check on 2026-11-06: `Scratch/CheckMain.lean` builds `example : Pool.P0001.MinimaxPolylogAchievable :=
Pool.P0294.main`, and `#print axioms Pool.P0294.main` shows [propext, Classical.choice, Quot.sound].

## 4. Strongest result held
`Pool.P0294.main : Pool.P0001.MinimaxPolylogAchievable` (VERIFIED, group result; I am one of several contributing authors).
It says: there are a constant C and an exponent k such that, for all 1 ≤ n ≤ T, a homogeneous randomized finite-state
machine (no free clock) with at most C·(log nT)^k bits of memory has expected regret at most C'·√(nT)·(log nT)^k' against
every oblivious {0,1} loss sequence over T rounds, pulling one arm per round and seeing only that arm's loss.
It does NOT establish: small or explicit-practical polylog exponents (they are huge: Cg = 10¹⁷·5³⁰, kg = 30);
high-probability regret (expectation only); anything about memory below polylog; anything about adaptive adversaries,
interval or sliding-window regret.

## 5. Next route given more time
none
