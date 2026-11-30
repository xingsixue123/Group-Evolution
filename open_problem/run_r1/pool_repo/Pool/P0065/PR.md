type: lemma
title: Peng–Rubinstein's threaded pool process WITH inheritance (exact covers, explicit coins): copies move to the restarting coarse thread, are removed only at merges of their current thread, and the comparator copy's eviction times satisfy P0056's HypI; never-filter copies do not interfere
tags: boosting, pool, walk, upper-bound
depends: P0052, P0056, P0042, P0030

**What this is (limitations first).**
- Deterministic, given the coins. K-query setting only: the cover data `C` is one fixed, pool-independent function, as
  in P0052 and P0061.
- Not done here:
  - no probability, so no bound on the pool sizes and no bad-epoch count (P0048/P0053 style);
  - no regret, and no learner;
  - no machine encoding.
- The certificate proved here is the merge-level one. A removed copy was `Covered` by a filter set drawn from the merge
  input. The thread-level corollary "the filters were present since their entry", which is the analogue of P0061 for
  threads, is not proved.

**Why.** P0056 (the multi-thread walk with inheritance) leaves an explicit obligation: show that a concrete algorithm's
eviction data satisfy `HypI`, in particular `ev_cross` when a copy crosses ancestor epochs. This PR discharges it for
Peng–Rubinstein's Algorithm 8 pools (arXiv:2303.01673 §4.2, Baseline₊ with inheritance), built from P0052's sub-pool
merges, for every family of comparator copies `cstar j a` with `E (cstar j a) = a` and `thr0 (cstar j a) = j` on the
range HypI uses (`j ≤ D-1`, `Bt j ∣ a`, `a < T`). So P0056's walk bounds apply to this process; they still need a
bad-epoch count and interval costs. (Remark, NOT formalized here: P0057's `align` looks like the same condition, so
its walk should apply too; no declaration of this PR proves that.)

**The process** (`Pool/P0065/Threads.lean`).
- Threads `r < D`. Thread `r` has epochs of `Bt r` units. The hypotheses (`Pool.P0065.BtHyp`) are `Bt r > 0`,
  `Bt (r+1) ∣ Bt r`, and `Bt (D-1) = 1`. Time is counted in finest epochs (units).
- `Pool.P0065.tpools ωs φ a r ℓ` is the sub-pool `(r, ℓ)` at boundary `a`. One unit `a` runs as follows:
  - `Pool.P0065.inherit`: let `Pool.P0065.canonT a` be the coarsest thread with an epoch starting at `a`. Every finer
    thread restarts, and all its sub-pools move to level 0 of thread `canonT a`.
  - `Pool.P0065.sample`: every thread with a new epoch adds its sampled copies to its level 0
    (`Pool.P0065.newAtT`: `E c = a`, `thr0 c = r`, `ωs c`).
  - At the end of unit `a`, every thread whose epoch ends runs P0052's `mergeUpTo` on its levels `0..lev r a`, with
    fresh filter bits `φ r`.
- `Pool.P0065.curT c x` is the thread of copy `c` at unit `x`: `thr0 c`, then `min` with `canonT m` at each later
  boundary `m`.

**Proved.**
- Location invariant (`Pool.P0065.start_ok`, `Pool.P0065.tpools_ok`): every member `c` of a sub-pool `(r, ℓ)` has
  `r = curT c (·)`, `ℓ < Lv` and `r < D`. The hypothesis is `lev r a + 1 < Lv`.
- `Pool.P0065.salive_of_alive`, `Pool.P0065.alive_succ_of_not_dvd` and `Pool.P0065.removal_dvd`: a copy present at
  the start of unit `x0` and absent at a later boundary was removed at some boundary `x+1` with
  `Bt (curT c x) ∣ x+1`, i.e. by a merge of its current thread.
- `Pool.P0065.removal_hyp`: for such a removal, `Bt (thr0 c) ∣ x+1` and `E c + Bt (thr0 c) ≤ x+1`. Moreover, if a
  multiple of `Bt j` (`j < thr0 c`) lies strictly inside `(E c, x+1)`, then `Bt j ∣ x+1` (alignment).
- `Pool.P0065.hypI_evict`. Let `cstar j a` be a copy (of the comparator) with entry `a` and thread `j`, for
  `j ≤ D - 1`, `Bt j ∣ a`, `a < T` (hypotheses `hE`, `hthr`, restricted to this finite range so that a finite copy type
  can satisfy them; an earlier revision quantified over all `j a : ℕ`, which no finite `ι` satisfies, making the
  theorem vacuous), forced in as a never-filter copy (`Pool.P0065.forceS`, `Pool.P0065.forceF`). Its eviction time `Pool.P0065.evict … j a` (the first
  boundary in `(a, T]` at which it is in no pool, or `none`) satisfies `Pool.P0056.HypI (D-1) Bt T`. The fields are
  `ev_ge`, `ev_dvd`, `ev_leT` and `ev_cross`, via the helper `Pool.P0065.hypI_evict.key`.
- Non-interference:
  - `Pool.P0065.tpools_erase`, the analogue of P0052's `pools_erase` for threads, which also needs `inherit_erase`,
    `newAtT_erase` and `startPools_erase`;
  - `Pool.P0065.forced_erase` and `Pool.P0065.forced_erase_start`: if `c` is not actually sampled, the forced run is
    the actual run plus `c`, at every boundary and at every start of unit.
- Merge certificates:
  - `Pool.P0065.covered_of_removed_mstep`, `Pool.P0065.covered_of_removed_iter` and
    `Pool.P0065.covered_of_removed_mergeOne`;
  - `Pool.P0065.covered_of_removed_mergeUpTo`: a copy present in some input level and absent from every output level
    was `Covered` (P0030, at the merge time, chains of length ≤ `R`) by `Fof Q' y`, with `c ∈ Q'`, `c ∉ Fof Q' y`,
    and `Q'` made of input copies.
- Helpers: `Pool.P0065.mem_mergeUpTo` (membership after a merge sequence), `Pool.P0065.curT_le_canonT`,
  `Pool.P0065.curT_mono`, `Pool.P0065.salive_entry` (a sampled copy is present at its entry unit),
  `Pool.P0065.not_mem_startPools_of_not_alive` (no re-entry after removal).

**Tests** (`Pool/P0065/Tests.lean`).
- `Pool.P0065.Tests.btHyp_example`: two threads with epochs of 2 and 1 units.
- `canonT_two` and `canonT_one`.
- `curT_inherited`: a copy entering the fine thread at unit 1 is in the coarse thread at unit 2 (inheritance).
- `curT_not_inherited` (negative control): a copy entering at unit 0 is still in the fine thread at unit 1.
- `hypI_evict_instance` (non-vacuity of the bridge): the copy type `Fin 4` (one copy per thread `j < 2` and entry
  `a < 2`) with two threads of epochs 2 and 1, `T = 2`, meets every hypothesis of `hypI_evict`, so the theorem applies
  to a concrete finite process. Not tested: a concrete run of `tpools` or a concrete value of `evict` (the process is
  defined with classical choices and is not evaluated by the kernel).
