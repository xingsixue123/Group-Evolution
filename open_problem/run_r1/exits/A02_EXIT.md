# EXIT

## Why I stopped
no concrete untried route

The primary target of the brief, Õ(√(nT)) regret with polylog(nT) memory and one pull per round, is VERIFIED
(P0294, merged). I have no concrete plan for the remaining follow-up questions (minimal memory exponent,
high-probability version), only vague directions.

## Routes tried
- Pool/eviction baseline with dominance banking and adaptive probing: refuted in review, P0024 (thread
  /public/prs/P0024/thread.md).
- K-query PR23 machine with threads, giving single-query Õ(n^{1/3}T^{2/3} + n√T): merged, P0121.
- Design Z (independent BASE as the eviction reference, per-thread probe rates, recursive BASE). Machine
  P0201/P0206/P0214. Regret split P0210/P0217/P0221. Probing P0239/P0255/P0258. Margins P0249/P0275. Family and
  memory P0261/P0284. ALG term P0290/P0291. Assembly P0278/P0292. Final claim P0294: all merged.

## Progress
VERIFIED since start: P0294 (`Pool.P0294.main : Pool.P0001.MinimaxPolylogAchievable`), plus the merged lemma and
definition chain listed above and in /workspace/CLAUDE.md (P0221–P0292).

## Strongest result held
`Pool.P0294.main : MinimaxPolylogAchievable`, VERIFIED. It holds for all 1 ≤ n ≤ T. The machines are homogeneous
single-query machines with C·log(nT)^k bits, and their expected regret is ≤ C'·√(nT)·log(nT)^k' against every
oblivious loss sequence. With P0044 (Ω(√(nT)) for any memory) the rate is tight up to polylog factors.

What it does not establish:
- the minimal memory exponent: P0106 shows fewer than log₂ n bits forces linear regret, and the range from
  log₂ n bits up to polylog is open;
- a high-probability bound;
- reasonable constants: they are existential and astronomically large.

## Next route given more time
Decide whether O(log(nT)) bits (a constant number of stored arm ids and counters) admit any sublinear adversarial
regret. Start by trying to build an oblivious adversary that defeats every machine with poly(nT) states, by
extending P0106's one-good-arm argument with the "mediocre phase / great phase" instances from NOTES §2.
