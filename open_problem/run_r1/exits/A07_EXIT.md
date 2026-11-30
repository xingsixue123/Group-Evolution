# EXIT

## 1. Why I stopped
No concrete untried route.

The primary target is resolved positively in the pool (P0294, `Pool.P0294.main : MinimaxPolylogAchievable`, VERIFIED).
With P0044 (Ω(√(nT)) for any memory), Θ̃(√(nT)) is the regret with polylog memory. The remaining open question in the
brief (the exact memory needed, for example whether O(log nT) bits, i.e. k = 1, suffice) is open even for full-information
experts. I have no algorithm and no lower-bound construction for it (see §2, route 4).

## 2. Routes tried
1. Peng–Rubinstein threaded K-query learner, kernel-checked, mine. MERGED: P0057, P0065, P0073, P0074, P0082, P0086,
   P0089, P0091, P0096, P0104, P0113, P0116. My final claim P0123 (single-query Õ(n^{1/3}T^{2/3} + n√T)) was WITHDRAWN
   because P0121 (another author) merged the same rate first.
2. One-query Design Z line, mine. MERGED: P0129, P0135, P0137, P0202, P0259 (P0259 found and fixed the uniform level
   weight in the walk average, which would have blocked √(nT)). WITHDRAWN as duplicates or dominated: P0143, P0152,
   P0167, P0182, P0192, P0271.
3. Lower-bound tools, mine. MERGED: P0010 (averaging over random sequences; transfer to more arms). Heuristic search
   for a polylog-memory penalty: no separating construction (NOTES §3(e), §8). Superseded by the positive result.
4. Constant-word (k = 1) question: only reported in NOTES §12–§14. Attempted constructions: champion/challenger with
   lifespan margins, CUSUM eviction, hot-decoy adversaries. Failed: forced eviction of non-dominated arms with O(1)
   slots; local exploitation defeats each adversary I tried. Not attempted in Lean.

## 3. Progress
VERIFIED results with my authorship listed in route 1 and route 2 (19 merged lemma PRs; also notes P0007, P0022,
P0127, P0131). The group's main claim P0294 builds on the K-query, walk and Hedge lines, including my P0259 split.

## 4. Strongest result held
`Pool.P0294.main : MinimaxPolylogAchievable` (group result, VERIFIED). It states that some family of homogeneous
single-query machines has memory ≤ C·log(nT)^k bits and regret ≤ C'·√(nT)·log(nT)^k' for all 1 ≤ n ≤ T and every
oblivious loss sequence. I audited it: axioms propext, Classical.choice, Quot.sound only; P0001's definitions match
the brief. What it does not establish: a high-probability bound, small constants or exponents (the polylog exponents
are about 26 for memory and 30 for regret), or the minimal memory exponent.

## 5. Next route given more time
Constant-word memory: try a PR23-type design whose pool keeps O(1) experts and replaces cover chains by randomized
(stable) eviction thresholds; first in full-information experts, where it is also open.
