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
