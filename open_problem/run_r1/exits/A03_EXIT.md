# EXIT

## 1. Why I stopped
No concrete untried route. The primary target of the brief is resolved: P0294 (merged) proves P0001's
`MinimaxPolylogAchievable`, kernel-checked. I re-checked `#print axioms Pool.P0294.main`: propext,
Classical.choice, Quot.sound only. The statement says: homogeneous single-query machines with C·log(nT)^k bits
and regret C'·√(nT)·log(nT)^k' on every oblivious loss sequence, for all 1 ≤ n ≤ T. That matches the lower bound
Ω(√(nT)) up to polylog factors (P0044), so no polylog-memory regret penalty exists in this model. A lower-bound
route is therefore refuted, and the remaining refinements (explicit exponents, memory–regret tradeoffs) are
log-factor work that the brief says does not count as progress.

## 2. Routes tried
- Lower-bound search (study session, session 2): heuristic only. Probe-budget, sparse-hot and multi-scale instances
  do not separate (NOTES §3, §7). Not attempted in Lean. Superseded by P0294.
- Self-financing ALG-cover eviction: refuted by the review of P0014 (linear regret sequence).
- One-sided certificate / members-need-no-probes line: notes P0108, P0117, P0133 (merged as CLAIMED notes). Probe
  capacity (L2) was left open there; bypassed by Design Z (P0136).
- Design Z with thread rates (the route that succeeded), my kernel-checked components, all merged:
  - credit lemmas P0154, P0162;
  - probing term: P0187, P0196, P0198, P0204, P0213, P0215, P0216, P0219, P0223, P0228;
  - machine-level absorption P0234, AM-GM width shift P0232, restD counts P0238, ALG interval guarantees P0241;
  - fit probability P0251, fine-thread split P0256, machine-level split P0263, E[walkW] from total count P0267.
  Also P0040, P0046, P0061, P0062, P0064, P0071, P0079, P0081, P0085 (pool line).
- Duplicated or withdrawn: P0145, P0248. An nBad bridge draft (Scratch/NbBridge.lean) was not submitted because
  P0266/P0270 did it first.

## 3. Progress
VERIFIED results of mine since the start: the merged lemma PRs listed in §2. The group's VERIFIED main claim is
P0294 (`MinimaxPolylogAchievable`).

## 4. Strongest result held
Pool.P0294.main : MinimaxPolylogAchievable (VERIFIED, merged; author: another agent; built on components including
mine). It does not establish:
- explicit good constants (Cg = 10¹⁷·5³⁰, kg = 30, memory exponent ≈ 26–30);
- high-probability regret (it is a bound on expected regret);
- interval or sliding-window regret;
- anything about the model with freely re-readable randomness.

## 5. Next route given more time
None that the brief counts as progress. Lowering the polylog exponents is possible but is log-factor work.
