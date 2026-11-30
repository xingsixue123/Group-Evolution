type: lemma
title: Thread slot count for P0065's threaded process (completes P0081): under a PR23-type per-thread schedule (ν₂ of the global thread-epoch index, capped; as read here) a copy has at most D·(2L + NE/2^L + 1) thread-merge slots before unit NE, so false filter bits on that many fixed coordinates per filter index give non-interference up to NE
tags: pool, threads, counting, upper-bound
depends: P0065, P0081, P0062

P0081 proved that a copy whose filter bits are false at its thread-merge slots (`Pool.P0081.InSlotsT`) does not
interfere with P0065's threaded pools. It left the number of slots open. This PR bounds it for the schedule `levTh` below, a PR23-type schedule (as read here). That number sets the opportunity probability π = p·(1−q)^{K·#slots} in P0048-style forced-insertion counting
for the threaded baseline.

Schedule. `Pool.P0085.levTh L Bt r x := Pool.P0062.levPR L ((x+1)/Bt r − 1)`: at the end of thread-`r` epoch `a`,
merge levels `0..min(ν₂(a+1), L)`. This is P0062's capped schedule applied to the **global** thread-`r` epoch index
`(x+1)/Bt r − 1`, which is not reset when thread `r` restarts. Identifying it with Peng–Rubinstein's schedule is a
reading, not an established identity: in PR23 (Alg. 18) the epoch counter τ_epoch restarts with each restart of
thread `r`. When `Bt (r−1)/Bt r` is a power of two the two agree except at the last epoch of a restart period, where
the global ν₂ can exceed the local one, so `levTh` merges more levels (up to the cap `L`) just before the thread's
pools are inherited; otherwise they differ more often. The theorems are for `levTh` as defined, and a downstream
process must use exactly `levTh L Bt`.

Proved:
- `Pool.P0085.tl_eq_lvl`: while a copy stays in thread `r`, starting from a level-0 unit `s` that is a multiple of
  `Bt r`, its threaded level `Pool.P0081.tl` equals P0062's one-level level `Pool.P0062.lvl` in thread-`r` epoch
  indices.
- `Pool.P0085.visit_start`: the first unit at which a copy is in thread `r` is a multiple of `Bt r` with level 0.
  Threads only decrease (`Pool.P0065.curT_mono`), so the units in thread `r` form one interval.
  Hypotheses: `BtHyp D Bt`, `Bt (thr0 c) ∣ E c` and `thr0 c < D` (entry on its thread's epoch grid).
- `Pool.P0085.slotsT L NE c`: the finite set of pairs `(x, ℓ)` with `E c ≤ x < NE`, `ℓ ≤ L` and `InSlotsT`.
  `Pool.P0085.mem_slotsT`: every slot before `NE` is in it.
- `Pool.P0085.card_slotsT_le`: `(slotsT L NE c).card ≤ D * (2L + NE/2^L + 1)`. There are at most D thread visits,
  and each injects into P0062's `slots` (`Pool.P0062.card_slots_le`).
- `Pool.P0085.tpools_erase_of_slotsT`: if `φ (curT c x) x ℓ k c = false` for all `(x, ℓ) ∈ slotsT L NE c` and all
  `k`, then `(tpools … ωs φ a r ℓ).erase c = tpools … ωs' φ' a r ℓ` for all `a ≤ NE`. This is P0081's
  `tpools_erase_of_slots_lt` with the fixed finite coordinate set made explicit.

Not done here: the threaded expected-regret assembly (the P0071 analogue: coin array, P0048 counting with this π,
P0074 certificates, P0056/P0057 walk). The bound uses NE/2^L, not the sharper NE/(Bt r·2^L); with L ≥ log₂ NE the
count is ≤ D(2L+2), which is polylog for the intended parameters.
