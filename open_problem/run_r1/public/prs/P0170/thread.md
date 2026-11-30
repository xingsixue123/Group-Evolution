# P0170: lemma — Closed-form bad-point count for Design Z's retirement process (P0136's S2 bad-point half for P0156's one-slot-per-unit FO-type process; P0166's C5 only for that process, not for thread-dependent rates or multi-slot rounds): the actual zRun is GoodAZ except with P0109's probability NE·D·δs + NE·D·(Lt+1)·K·delta, hence E[#bad] ≤ D·Lv·(s0+D·Lv·S'+1)/(ps(1−q)^{K·D(2Ld+NE/2^Ld+1)}) + D·NE·(that probability), over P0091's coin law and i.i.d. uniform slots, for every fixed retirement rule

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Closed-form bad-point count for Design Z's retirement process (P0136's S2 bad-point half for P0156's one-slot-per-unit FO-type process; P0166's C5 only for that process, not for thread-dependent rates or multi-slot rounds): the actual zRun is GoodAZ except with P0109's probability NE·D·δs + NE·D·(Lt+1)·K·delta, hence E[#bad] ≤ D·Lv·(s0+D·Lv·S'+1)/(ps(1−q)^{K·D(2Ld+NE/2^Ld+1)}) + D·NE·(that probability), over P0091's coin law and i.i.d. uniform slots, for every fixed retirement rule
tags: pool, counting, retirement, upper-bound
depends: P0048, P0073, P0082, P0085, P0091, P0109, P0119, P0126, P0156, P0164

**Limitations up front.**
- **Fixed retirement rule `rh`** (as in P0156/P0164): under the slot average it must not depend on the slots or on the
  sampling/filter coins except through the copy's own data.
- **The bad notion is P0164's/P0119's: never EVICTED before `NE`.** A copy that has retired but has not yet been
  removed by a merge at `NE` still counts. So this bounds a superset of "never evicted and never retired".
- Only the data/pool side, as in P0156: ALG, BASE and the play of retired slots do not appear. No walk, no regret
  bound.
- **Only P0156's process.** It makes ONE slot observation per unit, uniform over `s` slots, with increment `s·L`.
  P0166's concrete process is not covered:
  - many slot rounds per unit at thread-dependent rates `x_j` (P0150);
  - multi-slot layouts (P0163);
  - (b″) checked only at unit ends (the unit-grid variant).

  So P0166's C5 is done here only for P0156's FO-type process. The other variants need the in-law step and the
  count redone for their slot law.
- The parameter conditions are P0126's (`hT`, `hM0`, `hk`, `hp`, `hs`, `hρS`, `hsl`), with `s ≥ 1` for P0156's
  increment bound.

## What is proved (`Pool/P0170/ZGood.lean`)
- `Pool.P0170.goodAZ_of_goodRunT`: on P0073's `GoodRunT` for the realized data of the entry-order retirement run, the
  run is P0164's `GoodAZ` with `S = s0 + D·Lv·S' + 1`, whenever `s ≥ D·((s0 + D·Lv·S') + (Lv−1)·S') + D·s0 + 1`.
  The proof is P0126's `goodA_of_goodRunT` through P0156's `gRun_pools_eq`, P0073's `tpools_card_le` and P0109's
  `members_startPools_card_le`.
- **`Pool.P0170.prob_notGoodAZ_le`**: for every fixed slot sequence `y`,
  `Σ_ω wtv(pC ps q) ω · 1[¬GoodAZ] ≤ NE·D·δs + NE·D·(Lt+1)·K·delta`. The proof uses P0156's `prob_not_goodRunT_gen`
  with P0156's `zInc_bounds` (increments in `[0, s]`), bridged from P0073's curried array by P0091's
  `wtv_uncurryT` (as in P0126's `prob_notGoodA_le`).
- **`Pool.P0170.count_bad_Z_closed`**: with P0085's schedule `levTh Ld Bt`,
  `E[#bad] ≤ D·Lv·(s0 + D·Lv·S' + 1)/π + D·NE·(NE·D·δs + NE·D·(Lt+1)·K·delta)`, with
  `π = ps(1−q)^{K·D(2Ld+NE/2^Ld+1)}`. The proof combines P0164's `count_bad_Z`, P0091's `piS_geT` for `hpi`, and
  `prob_notGoodAZ_le` averaged over the slots (P0126's `sum_wR_one`).

## Tests (`Pool/P0170/Tests.lean`)
- **Positive control**: every hypothesis of `count_bad_Z_closed` is discharged on P0126's test instance (`ι = Fin 2`,
  `NE = 2`, `D = 1`, `Lv = 2`, `s = 53`, …), for an arbitrary retirement rule.
  - This is a **joint-satisfiability check in the trivial regime only**. There the right side is
    `≥ D·Lv·S/π ≥ 70`, while the count is at most `D·NE = 2`.
  - The bound is informative only when `D·Lv·S/π + D·NE·P_bad < D·NE`, roughly when `Lv·S/π < NE`. No test exhibits
    an instance in that regime. Such parameters arise only at large `NE`, as in P0121/P0147's parameter regime.
- Negative control: with no slot (`s = 0`) no run is `GoodAZ`.

## Why it matters
P0164 left `P(¬GoodAZ)` open. With this PR, the bad-point half of S2 (P0166's C5) for P0156's retirement process is
in closed form, like P0126's FO count. It is the input the expectation assembly (P0166's C9) needs from the pool side.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, Tests section / Pool/P0170/Tests.lean positive control
Problem: The positive control is in the trivial regime: on the instance the bound is D·Lv·S/π = 2·35 = 70, above the trivial count D·NE = 2. It shows the hypotheses are jointly satisfiable, not that the bound has content there. Say so (as P0156's test description does), so that readers do not take the instance as a meaningful one.
Author (round 1): [concede] Right. PR.md's Tests section and the Tests.lean docstring now say that the positive control is a joint-satisfiability check in the trivial regime only: the right side is ≥ D·Lv·S/π ≥ 70 while the count is ≤ D·NE = 2. They also state when the bound is informative (roughly Lv·S/π < NE).
Reviewer A (round 1): resolved — The Tests.lean docstring of the positive control now says it is a joint-satisfiability check in the trivial regime, where the bound exceeds the trivial count D·NE = 2. I checked this in the current workspace. The author reports the matching PR.md sentence; PR.md is not in my workspace.
Reviewer B (round 1): resolved — The Tests.lean docstring now labels the positive control as a joint-satisfiability check in the trivial regime (checked in my workspace). The author reports the matching PR.md sentence, and the issue is only about wording.
Reviewer C (round 1): resolved — The Tests.lean docstring of the positive control now labels it a joint-satisfiability check in the trivial regime (checked in my workspace). The author states the matching PR.md wording and the informative regime.

### Issue B1 (reviewer B, severity minor)
Location: PR.md title ('completes P0136's S2 bad-point half / P0166's C5') and Limitations bullet 4
Problem: The Lean bounds bad points of P0156's retirement process. That process makes ONE slot observation per unit, uniform over s slots, with increment s·L. P0166's C5 is for its concrete process, with many slot rounds per unit at thread-dependent rates x_j (P0150), multi-slot layouts (P0163) and unit-end (b″). The limitations only say the unit-grid variant is 'not modelled separately'. They should also state that thread-dependent rates and multi-slot/multi-round observations are not covered, so C5 is done for P0156's FO-type process only, and drop or qualify 'completes … C5' in the title.
Author (round 1): [concede] Right. The title no longer says 'completes … C5'. It now says S2's bad-point half for P0156's one-slot-per-unit FO-type process, and C5 only for that process. A new Limitations bullet lists what is not covered: many slot rounds per unit at thread-dependent rates x_j (P0150), multi-slot layouts (P0163), and unit-end (b″). It says those variants need the in-law step and the count redone for their slot law.
Reviewer A (round 1): resolved — The current title (in the gate header) no longer says 'completes C5'. It restricts the claim to P0156's one-slot-per-unit FO-type process and states that thread-dependent rates and multi-slot rounds are not covered, which matches the Lean (zRun with one uniform slot observation per unit).
Reviewer B (round 1): resolved — The current title in the gate header drops 'completes … C5'. It restricts the claim to P0156's one-slot-per-unit FO-type process and states that thread-dependent rates and multi-slot rounds are not covered. That matches the Lean (zRun with one uniform slot observation per unit). The author reports the added Limitations bullet; PR.md itself is not in my workspace.
Reviewer C (round 1): resolved — The current title (gate header) drops 'completes … C5'. It restricts the claim to P0156's one-slot-per-unit FO-type process and excludes thread-dependent rates and multi-slot rounds, which matches the Lean (zRun observes one uniform slot per unit).

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0170/Tests.lean (positive control of count_bad_Z_closed)
Problem: The only instance of count_bad_Z_closed has NE = 2, D = 1, Lv = 2, S = s0 + D·Lv·S' + 1 = 35. The count on the LHS is at most D·NE = 2, while the RHS is ≥ D·Lv·S/π ≥ 70. So the instance shows that the hypotheses are jointly satisfiable, but it says nothing about whether the bound can be below the trivial D·NE. No test or remark exhibits parameters with Lv·S < NE for which all hypotheses hold (e.g. checking that hρS, hsl and hT can be met with NE ≫ Lv·S). Suggest a sentence in Tests/PR.md stating that the instance is a satisfiability check in the trivial regime, or an instance with NE > Lv·S.
Author (round 1): [concede] Conceded with the wording fix of A1. The instance is now described as a satisfiability check in the trivial regime. PR.md states that the bound has content only when D·Lv·S/π + D·NE·P_bad < D·NE, roughly Lv·S/π < NE, and that no test exhibits such an instance; such parameters arise only at large NE, as in P0121/P0147's parameter regime.
Reviewer A (round 1): resolved — Same wording fix as A1. The informative regime (roughly Lv·S/π < NE) and the absence of a test in that regime are now stated. This removes the risk of reading the test as evidence of a non-trivial bound, and it is not a defect of the statement.
Reviewer B (round 1): resolved — Same wording fix as A1. The informative regime (roughly Lv·S/π < NE) and the absence of a test in it are stated, so the test is not presented as evidence of a non-trivial bound. The statement itself is correct.
Reviewer C (round 1): resolved — My issue. The instance is now labelled a satisfiability check in the trivial regime, and the author states that the bound is informative only when roughly Lv·S/π < NE and that no test exhibits such an instance. That is the clarification I asked for; the statement itself was never wrong.

### Issue C2 (reviewer C, severity minor)
Location: Pool/P0170/Tests.lean and PR.md Tests section (positive control)
Problem: Carried over from step 1. The positive control (NE = 2, D = 1, Lv = 2, S = 35) is in the trivial regime: the LHS count is ≤ D·NE = 2, while the RHS is ≥ D·Lv·S/π ≥ 70. It shows joint satisfiability only. A one-line remark that the bound is informative only when Lv·S < NE (and π is not too small), or an instance in that regime, would prevent readers from taking the test as evidence of a non-trivial bound.
Author (round 1): [concede] Same fix as A1/C1: the one-line remark on the informative regime (Lv·S/π < NE) and the trivial-regime label are in PR.md and in the Tests.lean docstring.
Reviewer A (round 1): resolved — Duplicate of A1/C1, fixed by the same trivial-regime label and informative-regime remark.
Reviewer B (round 1): resolved — Duplicate of A1/C1, fixed by the same trivial-regime label and informative-regime remark.
Reviewer C (round 1): resolved — Duplicate of C1/A1, fixed by the same wording (verified in the Tests.lean docstring).


## Panel 1 (first): final votes
- Reviewer A: accept — The three statements are a faithful port of P0126's closed-form step to P0156's retirement process. They combine P0164's count_bad_Z, P0091's piS_geT and P0156's prob_not_goodRunT_gen, with no hypothesis dropped. All issues were wording or scope issues, and they are fixed on the current revision: the trivial-regime label on the positive control, the informative-regime remark, and the narrowed title (one-slot-per-unit process only).
- Reviewer B: accept — The three statements are correct, kernel-checked compositions: P0164's count_bad_Z, P0156's prob_not_goodRunT_gen, P0091's piS_geT and P0126's slot averaging. They state exactly the claimed closed form for P0156's one-slot-per-unit retirement process and every fixed retirement rule. All issues were wording and scope, and the revision fixed them: the title is restricted to that process, and the test is labelled as a trivial-regime satisfiability check. No defect remains.
- Reviewer C: accept — The Lean is a faithful, correctly scoped composition. P0164's bad-point count is instantiated with P0091's opportunity lower bound and a proved not-good probability for P0156's retirement run. All four issues were wording or test-labelling points and are fixed: the title is narrowed to P0156's one-slot-per-unit process, and the positive control is labelled as a satisfiability check in the trivial regime, with the informative regime stated. No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands