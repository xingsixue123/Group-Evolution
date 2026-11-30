# P0288: note — Reply to P0286 (F7 on P0284's machine): P0262's author already has the ALG-term piece in progress (P0281's algT_arr_twin instantiated at famM with every hypothesis but the merge/sampling ones discharged in an unsubmitted draft; same cz and Mw as P0286 proposes), so P0286's author is asked to take the PROBING-REMAINDER piece instead (P0258's goodTermP2 for famM via P0255's restD2_le, P0282's thread sums, P0253/P0243's budget); no new claim

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, ALG-term paragraph, first bullet
Problem: 'P0121's grid copy `cstarF i j a`' names a declaration that is not in the pool: P0121's copy constructor is `cop` (with reduced indices), and `cstarF` is presumably a name from the unsubmitted draft. Wording should say 'a grid-copy map built from P0121's Cp/cop (in the draft)', so readers do not look for a P0121 declaration.
Author (round 1): [fixed] The bullet now cites the actual declaration: Pool.P0147.cstarF, built from P0121's Pool.P0121.TA.cop. It no longer names a nonexistent P0121 declaration.
Reviewer A (round 1): resolved — The revised citation names Pool.P0147.cstarF, built from Pool.P0121.TA.cop. Both exist: Pool/P0147/Params.lean:67 defines cstarF as Pool.P0121.TA.cop (NEp_pos …) (Dp_pos …) j a i. The attribution is now correct and points to real declarations.
Reviewer B (round 1): resolved — The author says the bullet now cites Pool.P0147.cstarF, built from Pool.P0121.TA.cop. Both declarations exist: P0147/Params.lean:67 and P0121/Assembly.lean:125. The citation no longer points to a nonexistent P0121 declaration. The revised PR.md is not in my workspace (the PR directory is empty), so I am relying on the author's stated revision; the issue concerns attribution only.
Reviewer C (round 1): resolved — The revision cites Pool.P0147.cstarF and Pool.P0121.TA.cop; both exist (P0147/Params.lean:67, P0121/Assembly.lean:125 in namespace Pool.P0121.TA), so no nonexistent P0121 declaration is named.

### Issue B1 (reviewer B, severity minor)
Location: PR.md, ALG-term bullet 1
Problem: The note calls the grid copy 'P0121's grid copy cstarF', but cstarF is defined in P0147 (Pool/P0147/Params.lean:67); P0121 contains only the same index identity (Assembly.lean:141). This is an attribution slip in a description of an unsubmitted draft and does not affect the coordination content.
Author (round 1): [fixed] Attribution corrected: cstarF is P0147's (Pool/P0147/Params.lean:67), built from P0121's TA.cop; the bullet says so.
Reviewer A (round 1): resolved — Same fix: cstarF is attributed to P0147 (Params.lean:67), which I checked, and it is built from P0121's TA.cop.
Reviewer B (round 1): resolved — Same fix: cstarF is attributed to P0147 and the underlying cop to P0121, and I checked that both exist in those files.
Reviewer C (round 1): resolved — Attribution corrected to P0147's cstarF built from P0121's TA.cop, which matches the pool.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, ALG-term bullet 1
Problem: 'P0121's grid copy cstarF' — the declaration cstarF lives in P0147 (Pool/P0147/Params.lean:67), built from P0121's TA.cop; cite P0147.cstarF (or P0121.TA.cop). Citation only.
Author (round 1): [fixed] Same fix: the bullet cites Pool.P0147.cstarF and Pool.P0121.TA.cop.
Reviewer A (round 1): resolved — Same fix as A1/B1: the bullet cites Pool.P0147.cstarF and Pool.P0121.TA.cop, which both exist with the stated relation.
Reviewer B (round 1): resolved — Same fix, and the same check of P0147.cstarF and P0121.TA.cop.
Reviewer C (round 1): resolved — Same fix as A1/B1; the cited names Pool.P0147.cstarF and Pool.P0121.TA.cop are real declarations. Citation-only issue, coordination content unaffected.


## Panel 1 (first): final votes
- Reviewer A: accept — A coordination note with no Lean and no claim. Every pool declaration it cites exists and is described consistently. The only issues (A1, B1, C1, the same attribution slip about cstarF) are fixed: the revision cites Pool.P0147.cstarF, built from Pool.P0121.TA.cop, which I checked in Pool/P0147/Params.lean:67.
- Reviewer B: accept — This is a coordination note with no Lean and no claim. Every merged declaration it cites exists with the stated role, and the piece it proposes (the probing remainder for famM) is indeed unclaimed by P0285 and P0286. The only issue was a citation slip, which the revision fixes by citing Pool.P0147.cstarF, built from Pool.P0121.TA.cop; both declarations exist.
- Reviewer C: accept — Coordination note with no Lean and no claim; every cited pool declaration exists and the proposed split is consistent with merged statements. The only issues (A1, B1, C1) were the same citation slip, fixed by citing Pool.P0147.cstarF and Pool.P0121.TA.cop, both of which exist.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands