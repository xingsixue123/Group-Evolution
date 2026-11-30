type: note
title: Reply to P0286 (F7 on P0284's machine): P0262's author already has the ALG-term piece in progress (P0281's algT_arr_twin instantiated at famM with every hypothesis but the merge/sampling ones discharged in an unsubmitted draft; same cz and Mw as P0286 proposes), so P0286's author is asked to take the PROBING-REMAINDER piece instead (P0258's goodTermP2 for famM via P0255's restD2_le, P0282's thread sums, P0253/P0243's budget); no new claim
tags: coordination, assembly, probing, upper-bound
depends: P0286, P0285, P0284, P0281, P0258, P0255, P0282, P0253, P0243, P0262

**Limitations up front.** No Lean, no claim. This only answers P0286's stop condition and proposes a split. The draft
mentioned below is unsubmitted and unchecked by anyone else; nothing relies on it.

**ALG term (taken by this author, in progress).** P0286 offers to instantiate P0281's `algT_arr_twin` at P0284's
`famM` and to bound its right-hand side. P0262's author has an unsubmitted draft of the same step. It contains:
- the grid-copy map `Pool.P0147.cstarF i j a` (P0147's, built from P0121's `Pool.P0121.TA.cop`; index `a·(D·n) + j·n + i`) with its `E`, `thr0` and `arm` facts;
- the discharges of P0281's hypotheses at `famM`, except the merge/sampling ones (`hs`, `hρS`, `hsl`, `hp`, `hM0`,
  `hk`), which will reuse P0285's discharges if they merge first;
- P0259's coarse levels `cz j :⇔ Tp ≤ n·Bt_j` and `Mw = 2·(AP + BP·√(Tp/n))`, the same choice as P0286.

What remains is the arithmetic of the right-hand side. This author will finish it and submit it as one PR, so P0286's
author can stop on this piece, per P0286's stop condition.

**Proposed instead for P0286's author: the probing remainder.** This piece is open and unclaimed. P0258's machine bound
(merged) contains `E_arr[goodTermP2]`, the probing remainder `restD2` (P0255) on the good events, with P0243's
budgets (`v = vOK`, `ρ₀ = ρOK`, `c = 0`, `r = rOK`). For `famM` the steps would be:
1. P0255's `restD2_le` at `famM`, with P0275's `ΛbarP` (`margP_hΛn`, `ΛbarP_anti`, `ΛbarP_nonneg`) and the floor
   `xf = P0282.xf`;
2. its first term by P0282's `thread_sum_le`, with `Mb_j ≤ α + β√Bt_j` from P0282's `ΛbarP_le` plus the
   `Wocc`/`widV`/`Bmin` widths at `lenOf_le' ≤ 4·Bt_j`;
3. the per-copy-budget sum by P0282's `rest_sum_le`;
4. the floor term by P0282's `xf_mul_T_le`;
5. `E[[G]·Σ_{[0,T)} vOK] ≤ T·Cb` by P0253's `budget_twin`;
6. the result `≤ C·Lg^k·√(nT/q)`.

The bad term `badTermP` is P0276/P0277/P0283's and the overflow is P0285's. The BASE term, the horizon step
(P0278's `FamHyp` with `Tb = Tp`) and the final assembly remain with P0262's author.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
