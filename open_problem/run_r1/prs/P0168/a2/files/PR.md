type: lemma
title: Design Z's retirement process satisfies P0135's walk hypotheses HypB (the missing "concrete process" for P0135/P0137/P0153's walk): outcomes of comparator copies forced into P0156's generic adapted-data process gRun (retired first → (b″)-end, removed first → covered, else bad) satisfy HypB on the unit grid (hypB_outZ_grid, for P0166's (b″)-at-unit-ends design) and with finest continuous arrivals through a filter-free holding thread (hypB_outZ); plus record certificates in the forced run (cover by filters from the start pools, no retirement on a covered record, alive until a (b″)-end, the retirement rule fired); pathwise and deterministic, no probability, no cost
tags: walk, pool, certificate, upper-bound
depends: P0135, P0156, P0065, P0057, P0030, P0052, P0042, P0034, P0095

**Limitations up front.**
- Pathwise and deterministic. No probability, no cost assembly, no regret bound.
- The outcome of a comparator copy is read from **its own forced run**, i.e. `gRun` with the copy forced in as a
  never-filter copy (P0065's `forceS`/`forceF`). Here "never a filter" covers the filter bits only. Size coins, slot
  laws, and the transfer from forced runs to the actual run (P0156's `z_forced_erase`, P0111/P0119's in-law step) are
  not part of this PR. The certificates here are about the forced run's own data (`fChat`).
- `hypB_outZ` (continuous arrivals) needs a **design constraint**: the finest thread `D - 1` (epoch one unit) draws no
  filters (`hpen : φ (D-1) ≡ false`). P0156/P0073's coin array draws filter bits for every thread, so pool-size
  statements for that variant are not covered by P0155/P0156 as stated. The unit-grid version `hypB_outZ_grid` needs
  no such constraint. It is the one P0166's roadmap uses (if P0166 merges).
- This PR does not identify the walk records' costs. That is P0148/P0160 (certificates → cost), P0137/P0153 (sums)
  and P0135 (`theWalkB_spec`).

## Why

P0135's walk with (b′)/(b″)-ends (and P0137/P0153's cost sums on top of it) is stated for abstract outcome functions
`t τ r`, `g u` satisfying `Pool.P0135.HypB`. Its PR says: "No concrete process is shown to satisfy `HypB`". P0156
merged Design Z's member process with (b″) as retirement (`zRun`, an instance of the generic `gRun`). This PR is the
link: forced comparator copies in `gRun` have outcomes satisfying `HypB`, so P0135's `theWalkB_spec` applies to them.

## Definitions (`Pool/P0168/HypZ.lean`)

For a copy `c`, `Pool.P0168.fRun … ωs φ c` is `gRun` with `c` forced in as a never-filter copy, and `fChat` is its
realized data.
- `Pool.P0168.retT T ωs φ c`: the first boundary in `(E c, T]` with `c` in the retired set `aux`, or `none`.
- `Pool.P0168.remT T ωs φ c`: the first boundary in `(E c, T]` with `c` in no pool, or `none`.
- `Pool.P0168.outZ jmax T ωs φ c : Pool.P0135.Out`:
  - retired first (at equal times retirement wins) gives `bev e (min (curT c e) jmax)`;
  - removed first gives `cov e`;
  - neither gives `bad`.
  The reported thread is the copy's thread after the inheritance at `e` (P0135's convention), **capped at `jmax`**.
  `jmax` is `D − 1` on the unit grid, where the cap never binds since `curT ≤ thr0 ≤ D − 1`. With a holding thread it is
  `D − 2`: a copy retired while still in the holding thread `D − 1` is reported as thread `D − 2`, not its actual
  `curT = D − 1`. This is what makes P0135's `fblt` (`j < R`) hold. It is the conservative choice for the bank: the walk
  resynchronises at the next level-`(D−2)` boundary. Downstream counts by thread (P0137/P0153's `K_j`, the bank `M_j`)
  must read `j` as this capped thread.

## Proved

**Removal and retirement schedules.**
- `Pool.P0168.fRun_pools`: the forced run's pools are P0065's `tpools` on its own data. This is P0156's
  `gRun_pools_eq`.
- `Pool.P0168.remT_spec`: a removal outcome is P0065's removal schedule (`removal_dvd`) on that data. The copy is alive
  before `e`, `e = x + 1`, and its current thread merges at `e`.
- `Pool.P0168.retT_spec`: the copy is retired at `e` and not before.

**Holding thread.**
- `Pool.P0168.mstep_false`, `Pool.P0168.iter_false` and `Pool.P0168.mem_mergeUpTo_false`: a merge with all filter bits
  false removes nothing, because the empty filter set covers nothing (P0030's `ChainOK []` is `False`).
- `Pool.P0168.curT_lt_of_removed`: a copy removed at a merge was therefore not in the filter-free thread `D − 1`.

**`HypB`.**
- **`Pool.P0168.hypB_outZ_grid`** (unit grid). Take `BtHyp D Bt` (finest epoch one unit), `Bt 0 ∣ T`, and comparator
  copies `cstar j a` with `E = a` and `thr0 = j` at every aligned `(j, a)`, `a < T`. Then
  `HypB D T Bt (fun τ r => outZ … (D−1) T ωs φ (cstar r τ)) (fun _ => .bad)`, for **every** update rule `upd`, filter
  bits `φ` and sampling bits `ωs`. Every record end is on the unit grid, so P0135's walk never uses `g`.
- **`Pool.P0168.hypB_outZ`** (finest continuous arrivals). The same, with walk levels `0..D−2` (P0135's `R = D − 1`)
  and `g u` the outcome of `cstar (D−1) u`, under `hpen`. Thread `D − 1` is a holding thread: a copy entering it at any
  unit waits there (no covers) until the next level-`(D−2)` boundary, where P0065's inheritance moves it to `canonT`.
  This is P0131 §3's "mid-unit alignment", proved for this implementation of it.
- **`Pool.P0168.hypB_outZ_grid_each`, `Pool.P0168.hypB_outZ_each`** (one run per comparator copy). The same with an
  update rule `U c` and an initial auxiliary state `A c` per copy, so that each comparator copy `c` can be read from
  its own run, e.g. P0156's copy-last layout `occLast c`, which is what `z_forced_erase` and P0112-type walks use.
  `hypB_outZ_grid` and `hypB_outZ` are their constant-rule special cases.
- Shared lemmas: `Pool.P0168.outZ_cov`, `Pool.P0168.outZ_bev` (unpacking), `Pool.P0168.nob_of_le_curT` (no boundary of
  a coarser level than the current thread is crossed, via `curT_le_canonT`), and `Pool.P0168.cov_sched` (P0065's
  `removal_hyp` for a covered outcome).

**Certificates (in the forced run).**
- **`Pool.P0168.cov_certZ`.** Outcome `cov e` implies all of:
  - `E c < e ≤ T`;
  - the copy is **never retired on `(E c, e]`**. For P0156's `zRun` this means (by `zInc_active`) that its whole record
    has slot data, not the fake increments. For a general `upd`, the statement is only "not retired";
  - it is alive on `(E c, e)`;
  - at time `e` it is `Covered` (P0030, margin `θ`, at most `R` pieces) on `fChat` by a filter set drawn from
    start-pool members of its current thread at unit `e − 1`. These are the inputs of P0148's `cover_cert` and of
    P0160's retirement variant.
- **`Pool.P0168.bev_certZ`.** Outcome `bev e j` implies that the copy is retired at `e`, not retired before, and alive
  on `(E c, e)`.
- **`Pool.P0168.rule_of_bevZ`** (for P0156's `zRun` with retirement rule `rh`). Outcome `bev e j` implies that at unit
  `e − 1` the copy was a start-pool member and `rh (e−1) c (its own data at e) = true`. For (b″) this is "slot estimate
  since entry minus BASE's estimate ≥ Λ", the hypothesis of P0148's `bend_cert`. It uses
  `Pool.P0168.E_lt_of_mem_aux` (a copy retires only after its entry).

## Tests (`Pool/P0168/Tests.lean`)

- `Pool.P0168.Tests.hyp_grid_inst`: `hypB_outZ_grid`'s hypotheses are jointly satisfiable, on three copies (one
  thread, unit epochs), for every `upd`, `ωs`, `φ`. (`HypB` is trivially true for an always-`bad` outcome, so this test
  alone does not show that the covered/(b″) branches occur; see `outZ_retire`.)
- **`Pool.P0168.Tests.outZ_retire` (positive control).** One copy, one thread with unit epochs, P0156's `zUpd` with the
  always-retire rule `rh ≡ true`, `T = 1`. Then `outZ … = .bev 1 0`: the forced copy retires at the first boundary, and
  it is still in a pool at that boundary (its merge has no other copy to filter with). So `outZ` takes a non-`bad` value
  on a concrete run, and a `bev` outcome exercises `HypB`'s `blt`/`bnc` fields.
- `Pool.P0168.Tests.hyp_pen_inst`: `hypB_outZ`'s hypotheses are jointly satisfiable with two threads (epochs 2, 1), four copies
  (copy `2a + j` enters thread `j` at unit `a`) and a filter-free holding thread.
- `Pool.P0168.Tests.outZ_bad_T0` (control): with `T = 0` the outcome is `bad`.
- `Pool.P0168.Tests.not_cov_of_bev` (control): an outcome is never both `bev` and `cov`.

## How it is used (CLAIMED)

P0135's `theWalkB_spec`, applied with these `t`/`g`, gives the record tiling and counts for Design Z's comparator copies.
P0153's per-record cost bound then needs:
- `cov_certZ` with P0148/P0160 for covered records;
- `rule_of_bevZ` with P0148's `bend_cert` for (b″)-records;
- a P0048/P0119-type count for the bad points.

The transfer from the forced runs to the actual run is P0156's `z_forced_erase` plus an in-law step (open for `zRun`).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
