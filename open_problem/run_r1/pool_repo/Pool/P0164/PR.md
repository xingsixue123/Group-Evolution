type: lemma
title: Bad walk points of Design Z's retirement process (P0136's step S2, bad-point half; P0119 for P0156's zRun): for every fixed retirement rule, E[#opportunities whose unsampled comparator copy, forced into its own copy-last zRun, is never evicted before NE] ≤ D·Lv·S/π + D·NE·P(actual run not GoodAZ), over sampling/filter coins and i.i.d. uniform slots; via the in-law step for zRun and P0119's real-weighted forced count
tags: pool, counting, retirement, upper-bound
depends: P0048, P0065, P0070, P0081, P0082, P0083, P0095, P0105, P0111, P0115, P0119, P0156

**Limitations up front.**
- **Fixed retirement rule.** `rh` is a fixed function, as in P0156. Under the slot average it must not depend on the
  slots or on the sampling/filter coins except through the copy's own data. A rule reading BASE's estimate `B̂` is
  covered when `B̂` is fixed (BASE's own rounds and coins, independent of the members' process).
- **The bad notion is P0119's:** never EVICTED before `NE` (P0065's `evict … = none`, with the forced run's own
  data). A copy that retires but has not been removed by a merge at `NE` still counts as bad. So the count bounds
  "never evicted", a superset of "never evicted and never retired". Bounding the superset is enough for a walk that
  ends records at retirement too, but this PR does not connect to any walk.
- `P(¬GoodAZ)` is not bounded here. P0156's `prob_members_large_Z` bounds its member part. The sub-pool part follows as
  in P0126's `prob_notGoodA_le` (P0073's `tpools_card_le` on P0156's `gRun_pools_eq`). Combining them is left to the
  assembly.
- `π` is a hypothesis (`hpi`), as in P0119.
- Only the data/pool side, as in P0156: ALG, BASE and the play of retired slots do not appear.

## What is proved (`Pool/P0164/ZCount.lean`)

**Generic in P0156's `gRun` (any update rule).**
- `Pool.P0164.GSt_ext`.
- **`Pool.P0164.gRun_congr_slots`**: if two filter arrays differ only at a copy's bits outside its clock slots, the
  generic runs coincide (pools, data and auxiliary state). The proof is P0119's `foRun_congr_slots`, through P0156's
  `gRun_pools_eq`, P0082's `tpools_congr_slots` and P0083's `tpools_congr`.
- **`Pool.P0164.gRun_force_eq`**: the generic run on P0048's forced opportunity coins is the forced run (`forceS`,
  `forceF`).

**The in-law step for the retirement process** (P0111's `law_occSort_occLast`).
- `zUpdO` and `zUpd_eq`: P0156's update reads the layout only through the observed slot content.
- `VstZ`, `zStepO` and `zRun_succ_obs`: one unit given the observed content.
- `zRun_congr_y`: causality in the slots.
- `trStepZ`, `tr0Z` and `run_trStepZ`: the trajectory is a P0070 `run`.
- `trajZ_law`: compatible layouts give the same law (P0070's `sum_run_eq`).
- `zRun_cap_eq`, `zRun_cap_eq'`, `NoOverflowZ`, `trajZ` and `trajZ_cap`: the capped layout of P0111 (`capOcc`,
  `compat_cap`) is invisible on overflow-free paths.
- **`Pool.P0164.law_occSort_occLast_Z`**: for every copy `c` and every trajectory event `G`, `P(NoOverflowZ ∧ G)` is
  the same for the entry-order and the copy-last runs, under i.i.d. uniform slots.

**The count** (P0119's `count_bad_FO`).
- `SurvZ` and `fSurvZ`.
- **`Pool.P0164.forced_lawZ`**: the slot probability that the forced copy-last run does not overflow and keeps `c`
  equals `fSurvZ` at the forced coins (`gRun_force_eq` plus `law_occSort_occLast_Z`).
- `Pool.P0164.VstZ_forced_card_le`: the forced copy-last run has at most one more start-pool member than the actual
  run (P0156's `z_forced_erase` and `z_free_eq`).
- `GoodAZ` (members `≤ s − 1` before `T`, sub-pools `≤ S − 1` at `T`, in the actual run).
- `bad_leZ`: a bad opportunity survives in its forced run, or the actual run is not good.
- `card_surv_leZ`, `fSurv_gridZ`, `cap_fSurvZ`, `card_bad_leZ`, `fGZ`, `cap_fGZ` and `hper_fGZ`: the cap `D·Lv·S`
  (P0082's `card_alive_le` on `gRun_pools_eq`) and the pointwise bound.
- **`Pool.P0164.count_bad_Z`**: over P0082's coin array (`wtv p`) and i.i.d. uniform slots,
  `E[#bad] ≤ D·Lv·S/π + D·NE·P(¬GoodAZ)`.

The proofs follow P0111/P0115/P0119 line by line. Two things change: the process is P0156's `zRun` (state with a
retired set), and the coupling facts are P0156's.

## Tests (`Pool/P0164/Tests.lean`)
- **Joint positive control for `count_bad_Z`**: every hypothesis is discharged on P0119's test instance (`ι = Fin 2`,
  `D = 1`, `Lv = 2`, `NE = 2`, `s = 1`, fair coins), for an arbitrary retirement rule `rh`. This is a satisfiability
  check only, as in P0119 and P0156. In this trivial regime the bound is not below `D·NE`, so no test shows that the
  bound is non-vacuous.
- With retirement disabled, `GoodAZ` is P0119's `GoodA` for P0095's process (through P0156's `zRun_noRetire`), an
  `iff`.
- `zUpd_eq` instantiated.

## Why it matters

P0136 §4 and P0156 leave S2's bad-point half open: P0119's forced-insertion count for the member process with
(b″)-retirement. This PR proves it for P0156's model. With P0156's sizes, it gives both halves of S2 for the
retirement process, up to combining `P(¬GoodAZ)` from P0156's member bound and P0073's sub-pool bound.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
