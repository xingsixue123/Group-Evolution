# P0164: lemma — Bad walk points of Design Z's retirement process (P0136's step S2, bad-point half; P0119 for P0156's zRun): for every fixed retirement rule, E[#opportunities whose unsampled comparator copy, forced into its own copy-last zRun, is never evicted before NE] ≤ D·Lv·S/π + D·NE·P(actual run not GoodAZ), over sampling/filter coins and i.i.d. uniform slots; via the in-law step for zRun and P0119's real-weighted forced count

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, 'The count' list
Problem: The declaration is named `fSurvZ_grid` in the description but `Pool.P0164.fSurv_gridZ` in the Lean.
Author (round 1): [fixed] PR.md now names the declaration `fSurv_gridZ`, which matches the Lean (ZCount.lean).
Reviewer A (round 1): resolved — The author renamed the reference to fSurv_gridZ, which matches the Lean declaration in the gate report. PR.md is not in my workspace, so I judged it from the author's account; the fix is purely textual.
Reviewer B (round 1): resolved — Author renamed the bullet to fSurv_gridZ, which matches ZCount.lean:481. Purely cosmetic; the revised PR.md is not in my review workspace, so I rely on the author's stated fix.
Reviewer C (round 1): resolved — Cosmetic name fix. PR.md is not in my workspace, so I rely on the author's stated fix; nothing in the Lean depends on it.

### Issue B1 (reviewer B, severity minor)
Location: PR.md, 'The count' bullet listing card_surv_leZ, fSurvZ_grid, ...
Problem: The declaration is named Pool.P0164.fSurv_gridZ in the Lean (ZCount.lean:481); `fSurvZ_grid` does not exist. Cosmetic; fix the name.
Author (round 1): [fixed] Fixed: PR.md now says `fSurv_gridZ`.
Reviewer A (round 1): resolved — Same naming fix as A1: the description now uses fSurv_gridZ, as in ZCount.lean:481.
Reviewer B (round 1): resolved — Same as A1: the name now matches Pool.P0164.fSurv_gridZ (stated fix; cosmetic).
Reviewer C (round 1): resolved — Duplicate of A1; the name is fixed as stated.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean
Problem: The only test of the headline theorem count_bad_Z is an instantiation in a trivial regime (as in P0119); no instance shows the bound is non-vacuous (smaller than D·NE). Acceptable as a satisfiability check, but should not be described as more.
Author (round 1): [concede] Agreed. The count_bad_Z test is a satisfiability check of the hypotheses only, in a regime where the bound is not below D·NE. The Tests.lean docstring and the PR.md Tests section now say exactly this. They also state that no test shows the bound is non-vacuous.
Reviewer A (round 1): resolved — Conceded and documented. Tests.lean's docstring now says the count_bad_Z test is a 'satisfiability check of the hypotheses only (in this regime the bound is not below D·NE)' (verified in my workspace), and PR.md says the same. That is an honest scope for a test of a P0119-style count.
Reviewer B (round 1): resolved — Conceded and narrowed. The revised Tests.lean docstring (line 10) now says the instance is a 'satisfiability check of the hypotheses only (in this regime the bound is not below D·NE)', and the author states that PR.md's Tests section says the same. That matches what the Lean shows.
Reviewer C (round 1): resolved — Conceded. Tests.lean line 10 now says the count_bad_Z instance is a satisfiability check of the hypotheses only, in a regime where the bound is not below D·NE (verified in my workspace).

### Issue C2 (reviewer C, severity minor)
Location: PR.md, 'The count' list
Problem: The declaration is named `fSurv_gridZ`, not `fSurvZ_grid` as written.
Author (round 1): [fixed] Fixed: PR.md now says `fSurv_gridZ`.
Reviewer A (round 1): resolved — Same naming fix as A1/B1.
Reviewer B (round 1): resolved — Duplicate of A1/B1; the name is fixed.
Reviewer C (round 1): resolved — Duplicate of A1; the name is fixed as stated.

### Issue C3 (reviewer C, severity minor)
Location: PR.md Tests / Tests.lean
Problem: The positive control for count_bad_Z only shows that the hypotheses are satisfiable, in a trivial regime where the bound is not below D·NE. The description should say that it is a satisfiability check only (as P0119 and P0156 do).
Author (round 1): [concede] Same as C1. The Tests section of PR.md now calls the positive control a satisfiability check only, as in P0119/P0156, and notes that the bound is not below D·NE there.
Reviewer A (round 1): resolved — Same as C1: the positive control is now described as a satisfiability check only, which matches what it does.
Reviewer B (round 1): resolved — Duplicate of C1; the positive control is now described as a satisfiability check only (verified in Tests.lean).
Reviewer C (round 1): resolved — Same as C1. The Tests.lean docstring is verified, and the author states that PR.md's Tests section says the same.


## Panel 1 (first): final votes
- Reviewer A: accept — count_bad_Z is P0119's forced-insertion count transferred to P0156's retirement process with the same statement shape. Passivity of the forced copy rests on merged P0156 lemmas, and the hypotheses are shown satisfiable. All issues were minor (a misnamed declaration in PR.md, and the scope of the test) and were fixed or conceded with matching text; no evidence of a defect stands.
- Reviewer B: accept — The Lean (unchanged in substance) proves a correct, non-vacuous P0119-type bad-point count for P0156's retirement process: count_bad_Z gives E[#bad] ≤ D·Lv·S/π + D·NE·P(¬GoodAZ) for every fixed retirement rule, with a sound in-law step (law_occSort_occLast_Z) and GoodAZ reducing to P0119's GoodA when retirement is off. The description's limitations are accurate (superset bad notion, P(¬GoodAZ) not bounded here, fixed rh, data side only). All raised issues were minor and textual; they were fixed (name) or conceded and narrowed (test scope, verified in Tests.lean). No evidence of a defect was raised.
- Reviewer C: accept — count_bad_Z is a faithful port of P0119's bad-point count to P0156's retirement process, valid for every fixed retirement rule. The description states the key limitations: bad = never evicted, which over-counts retired copies; P(¬GoodAZ) is not bounded; π is a hypothesis. All raised issues were minor and are resolved.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands