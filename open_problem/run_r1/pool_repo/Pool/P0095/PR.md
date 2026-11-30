type: lemma
title: One-free-observation THREADED pool process (P0065 with slot-estimated covers, one observation per unit): identification with tpools on its realized estimates, and the pathwise copy-last coupling (the pathwise coupling needs no slot cap), which proves P0083's hypothesis hC for this estimator in the all-slots forced run; the threaded analogue of P0088
tags: one-free-query, pool, coupling, estimation, upper-bound
depends: P0052, P0065, P0083, P0088

**Limitations up front.**
- Deterministic, pathwise statements only. No concentration of the estimates, no certificates with estimated covers,
  no regret bound and no machine encoding.
- The coupling is the **all-slots** form: the forced copy's filter bits are all `false` (P0065's `forceF`), which is
  the form of P0065's `evict`/P0086's certificates. As P0088 notes for the one-level case, this is not the
  opportunity of P0048/P0082's counting, which needs a slot-restricted (clock-slot) version. That version is not done
  here.
- The actual algorithm orders the slots by entry order (`occSort`). The coupling uses the copy-last order
  (`occLast c`). Relating the forced runs under the two orders is P0070's in-law step. P0088 instantiates it for the
  sub-pool process. The threaded instantiation is **not** done here.
- **Cap needed downstream.** The estimates are importance-weighted (unbiased) only for copies holding a slot, i.e.
  when the start-pool members number `≤ s` (and `≤ s − 1` besides `c` under `occLast c`). On overflow, members of
  entry rank `≥ s` are never observed and their estimates are frozen and biased. Only copies at levels `< Lv` are
  members; since merges write level `lev r a + 1`, downstream uses need `lev r a + 1 < Lv`. The in-law transfer
  between `occLast c` and `occSort` (P0070's `sum_run_slots`) also needs the cap: `Pool.P0070.Compat` fails on
  overflow (reviewer evidence: `s = 1`, members `{0,1}`, `c = 0`). "No cap" applies **only** to the pathwise coupling.
- Model choice: one free observation per unit (the finest epoch, P0065's time unit). With P0065's `Bt (D-1) = 1`, a unit
  is one round of the learner.

## Model (`Pool/P0095/FOProc.lean`)

P0065's threaded process (inheritance and sampling at unit starts, merges at thread epoch ends), with the cover data
replaced by slot estimates (importance-weighted only when `|members| ≤ s`; see Limitations).
- In unit `a`, the members of the start pools (`Pool.P0095.members`: threads `< D`, levels `< Lv`) are laid out in `s`
  slots by an occupancy rule `occ : Finset ι → Fin s → Option ι`.
- The occupant of slot `y a` is observed (`Pool.P0095.obsAt`), and its estimate grows by `s · L a x`
  (`Pool.P0095.estStep`; `L a x` is any real per-unit loss of copy `x`).
- Then every thread whose epoch ends at `a + 1` merges with the updated estimate history as cover data.

The whole process is `Pool.P0095.foRun occ ωs φ y`, with state `Pool.P0095.FOSt` (pools and estimate history). Two
occupancy rules are defined:
- `Pool.P0095.occSort`: entry order, which is what an algorithm can use;
- `Pool.P0095.occLast c`: entry order of the members other than `c`, then `c`.

## Proved

- `Pool.P0095.occLast_of_not_mem`: without `c`, `occLast c = occSort`.
- `Pool.P0095.occLast_erase`: a copy other than `c` occupies the same slot whether or not `c` is a member. This holds
  even when the members overflow the `s` slots, since `c` is appended after the others. So no cap is needed below,
  unlike P0088's `hcap`.
- `Pool.P0095.est_frozen`, `Pool.P0095.est_eq_Chat`, `Pool.P0095.Chat_succ`: past estimates are never revised.
  `Pool.P0095.Chat` (the realized estimate history) grows only for the observed copy, by `s · L a x`.
- **`Pool.P0095.foRun_pools_eq` (identification):** for every occupancy rule,
  `(foRun occ ωs φ y a).pools = tpools E thr0 (Chat …) θ R K D Lv Bt lev ωs φ a`. So every pathwise theorem about
  P0065's `tpools` (`tpools_ok`, `removal_hyp`, `hypI_evict`, the certificate lemmas) applies with `C := Chat`. The
  proof uses causality (`Pool.P0083.mergeUpTo_congr`) and `est_frozen`. Helpers: `Pool.P0095.foRun_succ_pools`,
  `Pool.P0095.foRun_succ_est`.
- **`Pool.P0095.fo_forced_erase` (pathwise copy-last coupling):** for `ωs c = false`, with the same slot coins `y`, the
  run with `c` forced in as a never-filter copy (`forceS ωs c`, `forceF K φ c`, rule `occLast c`) and the copy-free run
  (rule `occLast c`) satisfy, at every boundary `a`:
  - the pools agree up to `c`;
  - the estimate histories agree for every copy other than `c`, at all times.

  Ingredients: `Pool.P0095.occLast_erase` and `Pool.P0095.members_erase`, P0065's `startPools_erase`, P0052's
  `mergeUpTo_erase`, and P0083's `mergeUpTo_congr`.
- **`Pool.P0095.fo_hC`:** the realized histories `Chat` of the two runs agree off `c`. This is the hypothesis `hC` of
  P0083's `forced_erase_congr` / `tpools_erase_congr` for the **all-slots** forced run (`forceF K φ c`), proved here
  for this estimator. It does not give the slot-restricted/horizon version
  (`Pool.P0083.tpools_erase_of_slots_lt_congr`), which is the probabilistically usable one for counting.
- `Pool.P0095.foRun_free_eq` (with `Pool.P0095.not_mem_members_free`): the copy-free run under `occLast c` *is* the
  actual algorithm's run under `occSort`. The proof uses `foRun_pools_eq` and P0083's `mem_tpools_sampled`.

## Relation to P0088 (merged, another author)

P0088 does the same for the **one-level** sub-pool process (P0052): epochs of `B` rounds, a slot cap `S` with "nothing
observed on overflow", the pathwise copy-last coupling under a no-overflow hypothesis, the bridge to P0052's `pools`,
and P0070's law step. This PR is the **threaded** (P0065, multi-thread with inheritance) analogue. The threaded
process is the one behind P0086's walk (P0091, not merged, CLAIMS a √(nT)-type assembly; no merged declaration
states such a rate) and the one P0027's `PlayBlindLearners` needs.
- Differences:
  - one observation per unit here, instead of per round within an epoch;
  - the overflow behaviour (here the first `s` members in order are observable, and `c` is appended last, so the
    pathwise coupling needs no cap; the law step and unbiasedness still need `|members| ≤ s`);
  - the law step, which is not repeated here.
- Remaining, in the plan of P0083: the threaded law step (P0070 instantiation); a clock-slot version of the coupling
  for counting; concentration (P0092 under review); certificates with estimation error; the learner on IW losses
  (P0089-type); the machine; the assembly.
