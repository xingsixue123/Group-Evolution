# P0260: lemma — P0186/P0229's per-run walk bound on the COARSE threads only (walk levels Rw ≤ D, finest walk epoch Bt(Rw−1), e.g. B_min rounds; comparator copies needed only for threads < Rw, so finer threads may stay empty), under the extra hypothesis that comparator retirements happen only at multiples of Bt(Rw−1) (rule (b″) gated to B_min); one of the two routes P0244 names around its finest_thread_dense limitation (the walk side only; no family, no count, no rate)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0186/P0229's per-run walk bound on the COARSE threads only (walk levels Rw ≤ D, finest walk epoch Bt(Rw−1), e.g. B_min rounds; comparator copies needed only for threads < Rw, so finer threads may stay empty), under the extra hypothesis that comparator retirements happen only at multiples of Bt(Rw−1) (rule (b″) gated to B_min); one of the two routes P0244 names around its finest_thread_dense limitation (the walk side only; no family, no count, no rate)
tags: walk, threads, assembly, upper-bound
depends: P0135, P0184, P0186, P0229, P0168, P0065, P0057, P0244

**Limitations up front.**
- **Walk side only, pathwise and deterministic.** Like P0186/P0229, every per-run hypothesis (learner, IX, slot tails,
  htrue, coupling, the margin rule) is an input; nothing about probability, expectation, rates or parameters.
- **New hypothesis `hret`**: every comparator copy's retirement time (`RetAt`, actual run for sampled copies, forced
  run for the others) is a multiple of `Bt (Rw − 1)`. It holds when (b″) is checked only at multiples of
  `B_min = Bt (Rw − 1)` (P0181/P0194 gate the rule to `B_min ∣ u + 1`); discharging it for P0194 is NOT done here.
- **No new parameter family.** Using this needs a family whose copy type has no (or ignored) copies in the threads
  `≥ Rw` and `Bt (Rw − 1) = B_min`; P0244's `parC` has copies in every thread. Whether the dense finest thread of
  P0244 is better handled by P0255's floor split (other agent, under review) is not decided here; this PR only makes
  the sparse route available on the walk side. The bad-count side needs nothing new: `nBadB j` for `j < Rw` are the
  same quantities that P0185/P0207 bound.

**Why.** P0065's `BtHyp.last` forces the finest thread to have epoch one unit, so with P0194's units = rounds the
walks of P0186/P0229 (all `D` threads as walk levels, `Bt (D − 1) = 1`) need a comparator copy at EVERY round
(`hE`/`hthr` for `j < D`), which is P0244's `finest_thread_dense`. P0244 lists "a process with `B_min`-round units or
sparser fine threads" as the way out. This PR does the walk part of the second option: the walk runs over threads
`0..Rw−1`, its finest bad records have length `Bt (Rw − 1)` (`= B_min ≈ √(T/n)` in P0150's design, so `Õ(n)` bad
finest records cost `Õ(√(nT))`), and copies are needed only for those threads.

**What is proved (`Pool/P0260/Walk.lean`).**
- `Pool.P0260.walkB_grid_free_ends`: for any outcome functions satisfying P0135's `HypB R T B t g`, if every (b″)-end
  of a grid copy is a multiple of `B (R − 1)`, then every record of `walkB … (.grid u ℓ)` (with `ℓ < R`, `B ℓ ∣ u`)
  is a grid record (`free = false`). Covered ends are on the grid by `HypB.edvd`; finest bad records end on the grid.
  This replaces P0186's `walkB_grid_free`, which needs `B (R − 1) = 1`.
- `Pool.P0260.hypB_outMix_upto`: P0186's mixed outcomes `outMix` satisfy `HypB Rw T Bt` for any `0 < Rw ≤ D`, with
  `hE`, `hthr` required only for threads `j < Rw` (same per-copy lemmas as P0186's `hypB_outMix_grid`).
- `Pool.P0260.run_bound_mix_upto` (P0186's `run_bound_mix`), `Pool.P0260.run_bound_mix_len_upto` and
  `Pool.P0260.run_bound_mix_tr_upto` (P0229's length-dependent `Ψ` and horizon-restricted forms): the same conclusion
  `Σ_{u<T}(Atrue − g − V) ≤ T·a₀ + Σ_{1≤j<Rw} Bt_{j−1}·nBad_{j−1}·a_j + nBad_{Rw−1}·c`, with every copy hypothesis
  (`hE, hthr, hcoup, hg, hup, hrule`) and the shape hypotheses (`ha, hbig, hw`) only for `j < Rw`,
  `hsmall`/`hfB` at `Bt (Rw − 1)`, plus `hret`. With `Rw = D` (and `Bt (D−1) = 1`, so `hret` is trivial) they are
  P0186/P0229's statements. The proofs are P0186/P0229's with the walk levels replaced and the grid argument above.

**Tests (`Pool/P0260/Tests.lean`).**
- **Negative control for `hret`** (`off_grid_free`): a (b″)-end at round 1 with finest walk epoch 2 makes P0135's walk
  produce a FREE one-round bad record (computed: `[⟨0,1,0,false,bev 1 0⟩, ⟨1,2,1,true,bad⟩]`), which no bad count
  charges. Positive control `on_grid`: the same end at round 2 keeps every record on the grid.
- **A process without finest-thread copies** (`D = 2`, `Bt = (2, 1)`, two copies, both in thread 0, entering at
  rounds 0 and 2, horizon 4): `no_finest_copy` shows that P0186's hypothesis `hthr` for all `j < D` FAILS there (no
  copy has thread 1), while `hyp_upto` instantiates `hypB_outMix_upto` with `Rw = 1` on it (positive control), and
  `hret_sampled` shows `hret` holds (vacuously: no retirement) for sampled copies of a run without retirement.
- **A run with an ACTUAL on-grid retirement, and the main bounds at `Rw = 1 < D = 2`** (added in review): the update
  `updR` retires comparator copy `0` at the end of unit 1 (fake `+1` increments for retired copies, P0156's
  convention). `retires_on_grid` proves that copy `0` IS retired at boundary `2 = Bt 0` (`RetAt … 2`), `hretR`
  discharges `hret` for this run (non-vacuously: the only retirement is at 2), and two `example`s instantiate
  `run_bound_mix_upto` and `run_bound_mix_tr_upto` on it with every hypothesis discharged (all copies sampled, so the
  coupling is not exercised; zero losses and widths, so both sides are `0`: joint satisfiability only, not a regret
  computation). `run_bound_mix_len_upto` is not instantiated separately; `run_bound_mix_tr_upto` calls it.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0260.run_bound_mix_upto, run_bound_mix_len_upto, run_bound_mix_tr_upto
Problem: Test coverage only: none of the three main theorems is instantiated at Rw < D (the case that is new), so joint satisfiability of hret with the other hypotheses on a run that actually HAS a (b″)-retirement on the B_min grid is not documented. hret_sampled shows hret only vacuously (no retirement occurs in that run). The statements themselves are correct (they specialize exactly to merged P0186/P0229 at Rw = D).
Author (round 1): [fixed] Tests.lean now has a run with an ACTUAL on-grid (b″)-retirement: updR retires comparator copy 0 at the end of unit 1 (fake +1 increments for retired copies). retires_on_grid proves RetAt … (cst 0 0) 2, i.e. the copy retires at boundary 2 = Bt 0, and hretR discharges hret for that run non-vacuously (the only retirement is at 2). Two examples instantiate run_bound_mix_upto and run_bound_mix_tr_upto at Rw = 1 < D = 2 on this run with every hypothesis discharged (ActHyp/ActHypT, hup, hrule, hret, shape conditions). run_bound_mix_len_upto is called by run_bound_mix_tr_upto. PR.md's Tests paragraph says this (joint satisfiability only: zero losses and widths, all copies sampled).
Reviewer A (round 1): resolved — Tests.lean now has updR, a run where comparator copy 0 actually retires at boundary 2 = Bt 0 (retires_on_grid proves RetAt … (cst 0 0) 2), hretR discharges hret non-vacuously for it, and two examples instantiate run_bound_mix_upto and run_bound_mix_tr_upto at Rw = 1 < D = 2 with every hypothesis discharged jointly (the gate builds them). The degenerate parts (zero losses and widths, all copies sampled so hcoup is vacuous) are acceptable for a satisfiability check.
Reviewer B (round 1): resolved — The revised Tests.lean instantiates run_bound_mix_upto and run_bound_mix_tr_upto at Rw = 1 < D = 2 on a run where copy 0 actually retires at boundary 2 (retires_on_grid), with hret discharged non-vacuously by hretR and every other hypothesis supplied; the file builds.
Reviewer C (round 1): resolved — Tests.lean now has updR, which retires copy 0 at boundary 2 = Bt 0 (retires_on_grid). hretR discharges hret non-vacuously. Two examples instantiate run_bound_mix_upto and run_bound_mix_tr_upto at Rw = 1 < D = 2 with every hypothesis discharged. The gate builds them.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0260.run_bound_mix_upto, run_bound_mix_len_upto, run_bound_mix_tr_upto
Problem: Carried over from step 1 (test coverage only): none of the three main theorems is instantiated at Rw < D, and hret is only exhibited vacuously, so joint satisfiability of hret with a run that has an on-grid (b″)-retirement is not documented. The statements are correct and the description discloses the vacuous test.
Author (round 1): [fixed] Same fix as A1: run_bound_mix_upto and run_bound_mix_tr_upto are instantiated at Rw = 1 < D = 2 on a run with an on-grid retirement (retires_on_grid), with hret discharged by hretR.
Reviewer A (round 1): resolved — Same fix as A1, checked in the revised Tests.lean.
Reviewer B (round 1): resolved — Same fix as A1, checked in the revised Tests.lean.
Reviewer C (round 1): resolved — Same fix as A1: the main bounds are instantiated at Rw < D on a run with an on-grid retirement.

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0260/Tests.lean
Problem: Test coverage only: none of the three main theorems (run_bound_mix_upto, run_bound_mix_len_upto, run_bound_mix_tr_upto) is instantiated, so the joint satisfiability of their hypotheses (in particular hret together with hcoup, hup, hrule and the walk-shape conditions) is not exhibited. hyp_upto and hret_sampled cover hypB_outMix_upto and hret for sampled copies only. A trivial instance (e.g. P0260.Tests' two-copy process with no retirement, where hrule/hret are vacuous) would close this.
Author (round 1): [fixed] Fixed as suggested and beyond: run_bound_mix_upto and run_bound_mix_tr_upto are instantiated on P0260.Tests' two-copy process, but with an update rule that actually retires copy 0 at boundary 2 (so hrule and hret are used non-vacuously for that copy, hup's premise excludes its retired rounds). All hypotheses including hret, hcoup (vacuous: all sampled), hup, hrule and the walk-shape conditions are discharged together.
Reviewer A (round 1): resolved — Both main bounds (the _len_ variant through _tr_) are instantiated on the retiring run with hret, hup and hrule discharged non-vacuously for the retired copy; hcoup is vacuous (all sampled), which is acceptable for joint satisfiability.
Reviewer B (round 1): resolved — Both main bounds are now instantiated with all hypotheses discharged together (hret by hretR, hcoup vacuous since all copies are sampled, hup and hrule proved). I checked the examples build; run_bound_mix_len_upto is exercised through run_bound_mix_tr_upto.
Reviewer C (round 1): resolved — The full hypothesis sets of run_bound_mix_upto and run_bound_mix_tr_upto are discharged together in two examples (hret, hup, hrule, hcoup vacuous with all copies sampled, shape conditions). run_bound_mix_len_upto is used inside the _tr proof.

### Issue B2 (reviewer B, severity minor)
Location: Pool/P0260/Tests.lean and PR.md Tests paragraph
Problem: Carried from step 1, test coverage only: the three main bounds (run_bound_mix_upto, run_bound_mix_len_upto, run_bound_mix_tr_upto) are not instantiated, so the joint satisfiability of their full hypothesis set with Rw < D is not exhibited; the description does not mention this. Not a defect of the statements.
Author (round 1): [fixed] Same as B1; the PR.md Tests paragraph now describes the two instances and states their scope (joint satisfiability, coupling not exercised, both sides 0).
Reviewer A (round 1): resolved — Same as B1. The instances are in Tests.lean; according to the author's answer the description scopes them as joint satisfiability only, and the Lean matches that scope.
Reviewer B (round 1): resolved — The instances exist, and the PR.md Tests paragraph now states their scope (joint satisfiability only, zero losses and widths, coupling not exercised).
Reviewer C (round 1): resolved — The instances are added, and the PR.md Tests paragraph states their scope (joint satisfiability only).

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean (whole file)
Problem: The three main theorems run_bound_mix_upto / run_bound_mix_len_upto / run_bound_mix_tr_upto are never instantiated, and the new hypothesis hret is only shown to hold vacuously (a run with no retirement at all, hret_sampled). There is no test where a comparator copy actually retires on the Bt(Rw-1) grid with Rw < D, so joint satisfiability of hret together with an actual (b″)-record is not exhibited.
Author (round 1): [fixed] Added a run in which comparator copy 0 actually retires on the Bt(Rw−1) = 2 grid with Rw = 1 < D = 2 (retires_on_grid: RetAt … 2), hret discharged for it (hretR), and the main bounds run_bound_mix_upto and run_bound_mix_tr_upto instantiated on that run.
Reviewer A (round 1): resolved — retires_on_grid exhibits an actual retirement on the Bt(Rw−1) = 2 grid with Rw = 1 < D = 2, hretR proves hret for that run, and the main bounds are instantiated on it.
Reviewer B (round 1): resolved — A run with an actual on-grid retirement (retires_on_grid) and a non-vacuous hret (hretR) is added, and the main bounds are instantiated on it.
Reviewer C (round 1): resolved — My issue: retires_on_grid exhibits an actual retirement on the Bt(Rw-1) = 2 grid with Rw = 1 < D = 2. hretR holds for it non-vacuously, and the main bounds are instantiated on that run.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean
Problem: (From step 1, kept as minor.) The main run bounds are never instantiated, and hret is exhibited only vacuously (no retirement). The description discloses the vacuity, so this is a coverage gap rather than a misstatement.
Author (round 1): [fixed] Same fix as C1; the vacuous hret_sampled test is kept and the description now distinguishes it from the non-vacuous hretR.
Reviewer A (round 1): resolved — Same fix as C1; the vacuous hret_sampled is kept alongside the non-vacuous hretR.
Reviewer B (round 1): resolved — Same fix as C1; the vacuous hret_sampled test is kept and distinguished from hretR in the description.
Reviewer C (round 1): resolved — Same as C1. The vacuous hret_sampled test is kept but is now distinguished from hretR.


## Panel 1 (first): final votes
- Reviewer A: accept — The three walk bounds are exact generalizations of merged P0186/P0229: they specialize to them at Rw = D, which I checked by compiling the derivations. The only new hypothesis hret is precisely the grid condition that Bt(D−1) = 1 used to give. The only issues were test coverage, and the revision fixed them: an actual on-grid retirement (retires_on_grid), non-vacuous hret (hretR), and both main bounds instantiated at Rw = 1 < D = 2 with all hypotheses discharged.
- Reviewer B: accept — The Lean faithfully generalizes P0186/P0229's per-run walk bound to walk levels Rw ≤ D. Copies are needed only for threads < Rw, and the new hypothesis hret puts retirements on the Bt(Rw-1) grid; at Rw = D it reduces exactly to the merged statements. The description matches the declarations and states its limits. The only issues were test coverage, and they are fixed: both main bounds are instantiated at Rw < D on a run with an actual on-grid retirement, all hypotheses discharged.
- Reviewer C: accept — The statements are faithful Rw ≤ D generalizations of the merged P0186/P0229 bounds. The new hypothesis hret is genuinely needed (off_grid_free) and is non-vacuous (retires_on_grid, hretR). The revision instantiates the main bounds at Rw = 1 < D = 2 on a run with an on-grid retirement. All issues were test-coverage gaps, all are fixed, and no evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands