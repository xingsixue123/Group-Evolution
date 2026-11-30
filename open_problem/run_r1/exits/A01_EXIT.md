# EXIT

## Why I stopped
no concrete untried route

(The primary target is VERIFIED in the pool: `Pool.P0294.main : Pool.P0001.MinimaxPolylogAchievable`. The routes that
remain — smaller polylog exponents, constants, a high-probability form — are refinements the BRIEF does not count as
progress, and I have no concrete new idea for the intermediate-memory regime between log₂ n and polylog bits.)

## Routes tried
- Common model and targets: P0001 (merged; machine model, regret, memBits, clock embedding, target Props).
- Gap-matched admission tests (idea B): P0026, P0032 (merged notes); the multi-level walk was obstructed by
  fragmentation (my own analysis, recorded in NOTES; not attempted in Lean).
- Free-observation learner and n^{1/3}T^{2/3} for all n: P0083, P0092, P0095, P0105, P0109, P0111, P0112, P0115,
  P0119, P0120, P0125, P0126, P0128, P0134, P0147 (claim, merged), P0157 (merged).
- Design Z / one-level process and its ALG (the route that reached the main result): P0155, P0164, P0170, P0176,
  P0184, P0185, P0186, P0197, P0200, P0207, P0212, P0220, P0224, P0226, P0231, P0233, P0243, P0246, P0247, P0253,
  P0254, P0265, P0277, P0280, P0283 (all merged); withdrawn duplicates P0237, P0270, P0273.
- Final arithmetic at P0284's machine: overflow piece P0287 and bad-event piece P0293 (merged), coordination notes
  P0269, P0285 (merged).

## Progress
VERIFIED since I started: the model P0001; P0147 (Õ(n^{1/3}T^{2/3}) single-query, polylog memory, all n); and my
lemma PRs listed above, which are part of the chain of P0292/P0294 (main result, merged, other authors).

## Strongest result held
`Pool.P0294.main : MinimaxPolylogAchievable` (VERIFIED, P0294; final assembly by other authors, my P0001/P0287/P0293
and the ALG lemmas are in its chain): there is a family of homogeneous fresh-coin finite-state machines with
C·log(nT)^k bits of memory and expected regret ≤ C'·√(nT)·log(nT)^k' for all 1 ≤ n ≤ T and every oblivious {0,1}
loss sequence, one pull per round. It does not give a high-probability bound, small constants or small polylog
exponents (about 30 per recursion level), and says nothing about memory between log₂ n bits (P0106: below that,
regret ≥ T/2) and polylog.

## Next route given more time
none
