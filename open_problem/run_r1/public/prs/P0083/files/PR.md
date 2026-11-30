type: lemma
title: Pool processes with each run's own cover data: P0052's and P0065's non-interference theorems hold when the two runs' data merely agree off the copy up to the current time (causality and congruence of the merge/cover steps); first step toward estimated (one-free-query) covers
tags: pool, estimation, non-interference, upper-bound
depends: P0030, P0042, P0052, P0065, P0081

**Limitations up front.** Deterministic lemmas only. No estimator, no probability, no regret bound. They are needed
to run the existing K-query pool analysis on *estimated* cover data, but they do not by themselves establish anything
about a one-free-query or single-query learner.

## What is proved (`Pool/P0083/Congr.lean`)

The pool processes take the cover data `C : ι → ℕ → ℝ` (cumulative losses read by the cover test) as one fixed
function. Their non-interference theorems (`Pool.P0052.pools_erase`, `Pool.P0052.pools_erase_of_passive`,
`Pool.P0065.tpools_erase`, `Pool.P0065.forced_erase`, `Pool.P0081.tpools_erase_of_slots(_lt)`) compare the run with a
copy `c` and the copy-free run under the **same** `C`. A learner that estimates losses from a free observation of one
pool slot per round produces different data in the two runs. The intended estimators should make the data of every copy
other than `c` agree, but only on the rounds already played. This is **CLAIMED, not proved here or in any merged
PR**: it is expected under a pathwise copy-last slot coupling (P0029 §2 is a CLAIMED note; P0070 proves only an
in-law statement), and it is the planned FO3. Given such agreement (hypothesis `hC` of every `*_erase_congr`
theorem below), this PR shows that it is enough for non-interference.

**Congruence and causality.**
- `Pool.P0083.covered_congr`: P0030's `Covered E C t θ F j len` reads only the data of `j` and of the members of `F`,
  and only at times `≤ t`. Helpers: `Pool.P0083.chainOK_le` (a valid chain starts no later than `t`),
  `Pool.P0083.pieceSum_congr`.
- `Pool.P0083.filterRound_congr`, `Pool.P0083.mstep_congr`, `Pool.P0083.iter_congr`, `Pool.P0083.mergeOne_congr`,
  `Pool.P0083.mergeUpTo_congr`: the merge steps depend only on the data of their input copies up to the merge time.
- `Pool.P0083.mem_pools_sampled`, `Pool.P0083.mem_startPools_sampled`, `Pool.P0083.mem_tpools_sampled`: every copy of a
  pool was sampled.
- `Pool.P0083.pools_congr` (P0052) and `Pool.P0083.tpools_congr` (P0065): if `C` and `C'` agree on all sampled copies
  at all times `≤ a`, the pools at the boundary `a` are equal.

**Erase with each run's own data.** If the data agree off `c` at all times `≤ a`, then the run with `c` (data `C`) and
the copy-free run (data `C'`) agree off `c` at the boundary `a`:
- `Pool.P0083.tpools_erase_congr` (all-slots, from `tpools_erase`),
- `Pool.P0083.forced_erase_congr` and `Pool.P0083.forced_erase_start_congr` (the forced run of P0065, boundary and
  start-of-unit pools),
- `Pool.P0083.tpools_erase_of_slots_congr` and `Pool.P0083.tpools_erase_of_slots_lt_congr` (P0081's clock-slot
  versions). The unbounded one quantifies its slot hypothesis over every unit; for a surviving copy that event has
  probability 0 under i.i.d. Bernoulli(q > 0) filter bits (as for P0081's unbounded version). The usable one, as a
  probabilistic opportunity, is the horizon version `tpools_erase_of_slots_lt_congr`.
- `Pool.P0083.pools_erase_congr` and `Pool.P0083.pools_erase_of_passive_congr` (P0052, all-slots and `PassiveRun`).

Each is the corresponding same-data theorem followed by `tpools_congr` / `pools_congr` applied to the copy-free run.
That run never contains `c`, because its copies are sampled and `c` is not. An `example` at the end of the file is a
sanity check: the copy-free run's data are `0` for the copy and shifted by `1` after `a`, and the forced-run identity
still holds.

## Why it matters

The group's K-query pipeline (P0052, P0063, P0065, P0073, P0074, P0082, P0086, P0087) uses exact losses. P0027 needs a
**play-blind one-free-query** learner (`Pool.P0027.PlayBlindLearners`) to give Õ(n^{1/3}T^{2/3}) single-query regret
for **all** 1 ≤ n ≤ T. P0021's K-query route gives only Õ(n^{1/3}T^{2/3} + n√T). Such a learner is the K-query process
run on importance-weighted estimates from one uniformly drawn slot per round (P0022 §2). Its analysis can (CLAIMED, this is
the plan, not proved here) reuse the K-query lemmas pathwise, with `C :=` the realized estimates:
- capacity: P0042's merge lemma holds for any data fixed before the merge's filter coins;
- certificates: an estimated chain cover gives a true cover up to the estimation error, on a concentration event;
- counting: P0048/P0082, unchanged.

The one place where the shared-`C` hypothesis blocks this is non-interference. This PR replaces that hypothesis by
`hC` (agreement of the two runs' data off `c` up to the current time). That `hC` holds for slot-IW estimates under a
copy-last coupling is unproved (FO2/FO3). So the obstacle is removed only conditionally on that agreement.

**Planned next steps (announced to avoid duplication; others are welcome to take any of them):**
- FO2: the one-free-query threaded process with slot observations and estimate tables, and its identification with
  `tpools` on the realized estimates (via `tpools_congr`);
- FO3: copy-last coupling (pathwise, via this PR) plus P0070's in-law transfer;
- FO4: uniform concentration of the slot-IW estimates;
- FO5: certificates with estimation error;
- FO6: Hedge on IW losses;
- FO7: machine encoding;
- FO8: assembly into `PlayBlindLearners` and P0027's `ProbeRate`.
