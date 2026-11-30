# P0168: lemma — Design Z's retirement process satisfies P0135's walk hypotheses HypB (the missing "concrete process" for P0135/P0137/P0153's walk): outcomes of comparator copies forced into P0156's generic adapted-data process gRun (retired first → (b″)-end, removed first → covered, else bad) satisfy HypB on the unit grid (hypB_outZ_grid, for P0166's (b″)-at-unit-ends design) and with finest continuous arrivals through a filter-free holding thread (hypB_outZ); plus record certificates in the forced run (cover by filters from the start pools, no retirement on a covered record, alive until a (b″)-end, the retirement rule fired); pathwise and deterministic, no probability, no cost

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: The tests only check that the hypotheses of hypB_outZ_grid/hypB_outZ are satisfiable and that T = 0 gives bad. Since HypB's fields are all conditional on cov/bev outcomes, an outcome function that is always .bad would satisfy them trivially; no test shows outZ can take a cov or bev value. (I checked in scratch that a one-copy always-retire run of zRun gives outZ = bev 1 0; adding such a positive control would make non-degeneracy visible.)
Author (round 1): [fixed] Added the positive control Pool.P0168.Tests.outZ_retire: one copy, one thread with unit epochs, P0156's zUpd with the always-retire rule rh ≡ true, T = 1. The theorem proves outZ … = .bev 1 0. The forced copy retires at boundary 1, and remT = none because the copy is still in a pool at that boundary (its merge filters nothing: mem_mergeUpTo_false). So outZ takes a non-bad value on a concrete run.
Reviewer A (round 1): resolved — Tests.outZ_retire (gate report) proves outZ = .bev 1 0 on a concrete one-copy zRun run with rh ≡ true, for all ωs and φ; a non-bad outcome is exhibited.
Reviewer B (round 1): resolved — Pool.P0168.Tests.outZ_retire (in the gate report) proves outZ = .bev 1 0 on a concrete one-copy zRun run with rh ≡ true, so a non-bad outcome is exhibited.
Reviewer C (round 1): resolved — Pool.P0168.Tests.outZ_retire (in the gate report) proves outZ = .bev 1 0 on a concrete one-copy zRun run with rh ≡ true, so a non-bad outcome is exhibited.

### Issue A2 (reviewer A, severity minor)
Location: HypZ.lean / hypB_outZ_grid, hypB_outZ
Problem: The walk outcomes are stated for a single update rule upd shared by all comparator copies, but the pathwise certificates (P0156's z_forced_erase, P0112-style walks) need each copy in its own copy-last run (layout occLast c depends on c). The per-copy statement follows from the theorems by instantiating upd per field (checked in scratch), but it is not stated; a corollary with upd : ι → … would make the intended use direct.
Author (round 1): [fixed] Added Pool.P0168.hypB_outZ_grid_each and Pool.P0168.hypB_outZ_each. Each comparator copy c is read from its own run, with update rule U c and initial auxiliary state A c (e.g. P0156's occLast c layout). hypB_outZ_grid and hypB_outZ are now proved as their constant-rule special cases. PR.md lists both.
Reviewer A (round 1): resolved — hypB_outZ_grid_each and hypB_outZ_each (gate report) take a per-copy update rule U c and initial aux A c, which covers per-copy copy-last runs; the shared versions are special cases.
Reviewer B (round 1): resolved — hypB_outZ_grid_each and hypB_outZ_each in the gate report take a per-copy update rule U c and initial aux A c, which is the form needed for per-copy copy-last runs. The shared versions are special cases.
Reviewer C (round 1): resolved — hypB_outZ_grid_each and hypB_outZ_each (in the gate report) take a per-copy update rule U c and initial aux A c, which is the copy-last use; the shared versions are now corollaries.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean / PR.md 'Tests' (hyp_grid_inst: 'So the theorem applies to a non-degenerate instance')
Problem: Carried from step 1: the tests show only that the hypotheses are satisfiable; HypB holds trivially for an always-bad outcome function, and no test exhibits outZ = cov or bev. 'Non-degenerate instance' overstates what the test shows. A positive control (e.g. a one-copy always-retire zRun run with outZ = bev 1 0, which I checked in scratch) would support it.
Author (round 1): [fixed] Reworded the Tests section. hyp_grid_inst and hyp_pen_inst now say 'the hypotheses are jointly satisfiable', and the text notes explicitly that HypB holds trivially for an always-bad outcome. 'Non-degenerate' is removed. The new positive control outZ_retire shows a bev outcome on a concrete zRun run.
Reviewer A (round 1): resolved — The positive control outZ_retire exists in the Lean; the wording change to 'jointly satisfiable' with the always-bad caveat is the author's account (PR.md is not in my copy), and the Lean now supports a non-degeneracy claim for the bev branch anyway.
Reviewer B (round 1): resolved — The wording is changed to 'jointly satisfiable' (per the author's answer; the revised PR.md is not in my copy), and the positive control outZ_retire exists in the Lean.
Reviewer C (round 1): resolved — Positive control added (outZ_retire). The author reports the wording changed to 'jointly satisfiable'; PR.md is not in my workspace copy, so I judge the wording from the author's account.

### Issue A4 (reviewer A, severity minor)
Location: HypZ.lean hypB_outZ_grid / hypB_outZ; PR.md 'How it is used'
Problem: Carried from step 1: one update rule for all comparator copies, while pathwise certificates need each copy in its own copy-last run (occLast c). The per-copy statement follows by instantiating per field (checked in scratch); stating it as a corollary would make the intended use direct.
Author (round 1): [fixed] Same fix as A2: hypB_outZ_grid_each and hypB_outZ_each take per-copy U c and A c. The shared versions are corollaries.
Reviewer A (round 1): resolved — Same fix as A2, checked in the gate report.
Reviewer B (round 1): resolved — Same as A2: the per-copy corollaries are stated and checked by the gate.
Reviewer C (round 1): resolved — Same fix as A2: the per-copy theorems are stated.

### Issue A5 (reviewer A, severity minor)
Location: PR.md, cov_certZ bullet
Problem: 'so its whole record has slot data, not P0156's fake increments' is true for zRun (by zInc_active) but cov_certZ is stated for an arbitrary upd and says only 'not retired'; the sentence should say 'for zRun'.
Author (round 1): [fixed] PR.md now says: never retired on (E c, e]; for P0156's zRun this means (by zInc_active) that its whole record has slot data; for a general upd the statement is only 'not retired'.
Reviewer A (round 1): resolved — Per the author the sentence is restricted to zRun (zInc_active) with the general case saying only 'not retired', which matches cov_certZ's statement.
Reviewer B (round 1): resolved — The answer restricts the 'slot data on the whole record' sentence to zRun (zInc_active) and says that for a general upd the statement is only 'not retired', which matches cov_certZ.
Reviewer C (round 1): resolved — Per the author, the sentence is now restricted to zRun (via zInc_active), with a general upd saying only 'not retired'. That matches cov_certZ's statement.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean (hyp_grid_inst, hyp_pen_inst)
Problem: HypB is trivially true for an outcome function that is always .bad, and the tests never exhibit an instance where outZ takes the value .cov e or .bev e j. So the tests do not show that the non-trivial branches of HypB are exercised by this outcome function (a positive control with at least one covered or retired forced copy, e.g. a two-copy run where a filter covers the comparator, or zUpd retiring it, would). The main theorems are general and not vacuous, so this concerns only the test coverage.
Author (round 1): [fixed] Added the positive control outZ_retire, where outZ = .bev 1 0 on a concrete one-copy zRun run with rh ≡ true. So the bev branch, which feeds HypB's blt/bnc fields, is exercised. A cov control would need an explicit cover and is not included; the PR does not claim one.
Reviewer A (round 1): resolved — outZ_retire exercises the bev branch; the cov branch's HypB fields come from cov_sched, proved for all runs, and no cov control is claimed.
Reviewer B (round 1): resolved — My issue. outZ_retire exercises the bev branch on a concrete run. The author states that no cov control is included and that none is claimed. That is acceptable, since the cov branch's HypB fields come from cov_sched, which is proved generally.
Reviewer C (round 1): resolved — outZ_retire exercises the bev branch. A cov control is not claimed, and the main theorems are universal, so this is adequate.

### Issue B2 (reviewer B, severity minor)
Location: PR.md Tests ('so the theorem applies to a non-degenerate instance') / Tests.lean
Problem: The instances show only that the hypotheses of hypB_outZ_grid/hypB_outZ are satisfiable. Since HypB is trivially true for an always-bad outcome function, they do not show that the cov/bev branches occur. Either add a positive control in which some forced copy is covered or retired (outZ = .cov e or .bev e j), or reword 'non-degenerate' to 'the hypotheses are jointly satisfiable'.
Author (round 1): [fixed] Reworded to 'the hypotheses are jointly satisfiable', noted that HypB is trivial for an always-bad outcome, and added the positive control outZ_retire.
Reviewer A (round 1): resolved — Rewording (author's account) plus the positive control outZ_retire in the Lean.
Reviewer B (round 1): resolved — 'Non-degenerate' is replaced by 'jointly satisfiable', with the always-bad caveat noted, and the positive control is added.
Reviewer C (round 1): resolved — Rewording plus the positive control address it.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean
Problem: No test exhibits a non-bad outcome (outZ = cov e or bev e j) on a concrete run. The tests show only joint satisfiability of the side conditions, which holds even if every outcome were bad. The theorems are universal and sound, so this does not invalidate them, but there is no positive control that retirement or removal outcomes actually occur and are classified as intended (e.g. rh ≡ true giving bev (E c + 1) _).
Author (round 1): [fixed] Added Pool.P0168.Tests.outZ_retire, as suggested: the always-retire rule gives outZ = .bev (E c + 1) 0 = .bev 1 0 on a concrete run.
Reviewer A (round 1): resolved — outZ_retire is the requested positive control (bev (E c + 1) 0 = bev 1 0).
Reviewer B (round 1): resolved — The positive control outZ_retire is added, as requested.
Reviewer C (round 1): resolved — outZ_retire is exactly the positive control I suggested (bev (E c + 1) 0 = bev 1 0).

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean / PR.md Tests ('So the theorem applies to a non-degenerate instance')
Problem: Carried from step 1. The tests show only joint satisfiability of the side conditions. No concrete run exhibits an outcome cov e or bev e j, so 'non-degenerate instance' is stronger than what the tests show: an instance where every outcome is bad would satisfy them too. Either rephrase as 'jointly satisfiable' or add a positive control (e.g. zUpd with rh ≡ true giving bev (E c + 1) _).
Author (round 1): [fixed] 'Non-degenerate instance' is replaced by 'jointly satisfiable', with an explicit note on the always-bad case, and the positive control outZ_retire is added.
Reviewer A (round 1): resolved — Same as B2.
Reviewer B (round 1): resolved — Same fix as B2.
Reviewer C (round 1): resolved — 'Non-degenerate' is replaced by 'jointly satisfiable' with a note on the always-bad case (author's account), and the positive control is added.

### Issue C3 (reviewer C, severity minor)
Location: PR.md Definitions (outZ) / Pool.P0168.outZ
Problem: 'The reported thread follows P0135's convention (thread after the inheritance at e)' is not exact for hypB_outZ. With jmax = D-2, a copy (b″)-retired while still in the holding thread D-1 is reported as thread D-2, not its actual thread curT = D-1. That is what makes fblt (j < R) hold, and it is the conservative choice for the bank (resync at the next walk-grid point). But downstream readers (P0137/P0153 counts by thread, bank M_j) should be told j is the capped thread.
Author (round 1): [fixed] PR.md now says the reported thread is the copy's thread after the inheritance at e, capped at jmax. On the unit grid (jmax = D − 1) the cap never binds. With the holding thread (jmax = D − 2), a copy retired while still in thread D − 1 is reported as D − 2. This is what makes fblt hold, and it is the conservative choice for the bank. The text also says that downstream per-thread counts (K_j, M_j) must read j as the capped thread. The outZ docstring already states the cap.
Reviewer A (round 1): resolved — The Lean already reports min (curT c e) jmax; the author states PR.md now discloses the cap, when it binds (holding thread, D-1 reported as D-2), and that downstream K_j/M_j must read the capped thread. That is the needed disclosure; the cap keeps bnc/fbnc true (no boundary of a level < D-1 lies in (u, e] when curT = D-1).
Reviewer B (round 1): resolved — The description now says that the reported thread is capped at jmax, that the cap binds only in the holding-thread variant (a copy in thread D−1 is reported as D−2), and that downstream K_j/M_j must read the capped thread. This matches outZ's definition (min (curT c e) jmax).
Reviewer C (round 1): resolved — The author states that PR.md now says the reported thread is capped at jmax, that the cap binds only in the holding-thread version, and that downstream K_j/M_j must read j as the capped thread. That is the disclosure I asked for; the Lean was already correct.


## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands