# P0252: lemma — The two fit hypotheses of P0242's run_bound_occ (hfit: the actual run fits; hfF: every unsampled copy's forced copy-last run fits) follow from P0185's GoodAD, because forced runs are the actual run plus one copy and GoodAD leaves one free slot per thread block; hence, for every fixed round-coin prefix, both fail with array probability ≤ P0221's overflow bound T·D·δs + T·D·(Lf+1)·K·delta

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: The two fit hypotheses of P0242's run_bound_occ (hfit: the actual run fits; hfF: every unsampled copy's forced copy-last run fits) follow from P0185's GoodAD, because forced runs are the actual run plus one copy and GoodAD leaves one free slot per thread block; hence, for every fixed round-coin prefix, both fail with array probability ≤ P0221's overflow bound T·D·δs + T·D·(Lf+1)·K·delta
tags: assembly, design-z, overflow, forced-runs
depends: P0185, P0176, P0065, P0207, P0218, P0221, P0242

**Limitations first.**
- The statements are about the run of a given P0194 parameter set `P` (resp. `m.P` for an MPar `m`). P0242's
  `run_bound_occ` is stated for `withAlgG P … ρG`, and the finite-state machine (P0245's `mTwin`) uses
  `withTwin`. Their pools are the same (P0245's `sp_swap`), but the transfer of `FitsAll` between these parameter
  sets (actual run and `PL` forced runs) is not done here.
- Entry-order layout (`P.lay = sortLay P.sl`) is needed for the actual run (`fits_actual`), as in P0221. The forced
  runs use P0218's `PL P c` (layout `lastLay`) and need no layout hypothesis.
- `prob_not_fitsAll` is for a FIXED round-coin prefix `rc` (expectation over the sampling/filter array only), in the
  same form as the per-prefix step `hrc` inside P0221's `sum_ovf_le`. Averaging over round coins is not done here.
- The hypotheses of `prob_not_fitsAll` are exactly those of P0221's `sum_ovf_le` (minus `hcap`, which is not
  needed). The bound is P0185's `prob_notGoodAD_le`. Nothing about its size is new.
- Both fit lemmas are stated on the coin path `extω rc0 rc` (the prefix `rc` extended by `rc0`). P0242's
  `run_bound_occ` takes an arbitrary path `ω`, so it is used with `ω := extω rc0 rc`, the natural choice for prefix
  expectations. For other paths, nothing is claimed here.
- The process-level tests use P0221's tiny instance `mB` (horizon 2, two copies). There every run fits regardless of
  `GoodR`, so they are satisfiability checks of the hypotheses. The "+1 forced copy" content is tested separately on
  explicit pools (see Tests below), not on a non-trivial forced run of the process.

**Why.** P0242 (merged) gives the per-run walk bound `run_bound_occ` for the self-rounding ALG on P0194's process.
Two of its good-event hypotheses are not concentration events: `hfit` (every start pool before `T` fits P0176's
`Fits`) and `hfF` (for every unsampled comparator copy `c`, the forced run `sp (PL P c) … (forceS ωs c)
(forceF φ c)` fits). P0221 bounds the probability of overflow of the actual run through P0185's `GoodAD`, but nothing
in the pool gave `hfF`. This PR shows that `GoodAD` (which already asks for `card + 1 ≤ sl j`, one spare slot per
block) gives both. The forced run is the actual run plus `c`, via P0065's `startPools_erase` and P0176's
`dz_forced_erase` + `dz_free_eq` (the copy-last layout without the forced copy is the entry-order run). So the
expectation step of the walk line can pay both fit events with P0221's existing bound.

**Proved** (`Pool/P0252/Fits.lean`):
- `Pool.P0252.GoodR P ℓ T S rc ωs φ`: P0185's `GoodAD` for P0194's run on the prefix `rc` (P0207's prefix rule
  `rhXR` and slot coins `zE`), the event P0221 uses.
- `Pool.P0252.sBE_PL`, `Pool.P0252.BhE_PL`, `Pool.P0252.rhXR_PL`: P0207's recomputed BASE state, estimate and rule are
  the same for `PL P c` and `P` (by induction; not definitional because of the recursive definitions).
- `Pool.P0252.blockMem_subset_insert`: if `(A r ℓ).erase c = B r ℓ` for all `r ℓ`, then block members of `A` ⊆
  `insert c` (block members of `B`).
- **`Pool.P0252.fits_actual`**: `GoodR` (and `lay = sortLay`) ⇒ `∀ u < T, Fits P.Lv P.sl (sp P ℓ (extω P rc0 rc) ωs φ u)`.
- **`Pool.P0252.fits_forced`**: `GoodR` ⇒ for every `c` with `ωs c = false`, `∀ u < T`,
  `Fits (PL P c).Lv (PL P c).sl (sp (PL P c) ℓ (extω (PL P c) rc0 rc) (forceS ωs c) (forceF (PL P c).K φ c) u)`.
  This is the form of `run_bound_occ`'s `hfF`, with the path `ω = extω rc0 rc`.
- `Pool.P0252.FitsAll m T ℓ rc0 rc arr`: both fit events with the array's sampling/filter bits (`ωsC`, `φC`).
- **`Pool.P0252.prob_not_fitsAll`**: for every round-coin prefix `rc`,
  `Σ_arr wtv(pC ps q) arr · [¬FitsAll] ≤ T·D·δs + T·D·(Lf+1)·K·delta(|ι|, q, R, kk, M0)`, under P0221's hypotheses.

`Pool/P0252/Tests.lean`:
- Process level (satisfiability only): `goodR_mB` (P0221's `GoodAD` witness is a `GoodR` witness on `mB`);
  `fits_actual_mB`, `fits_forced_mB` and `prob_not_fitsAll_mB` (named instances with every hypothesis
  discharged); `not_goodR_zero` (a control of `GoodR`'s definition: with sub-pool bound `S = 0` it is false).
- The core of `fits_forced`, on explicit pools: actual pools `Bact` (block `{1}`) and forced pools `Afor` (block
  `{0, 1}`, the actual pools plus the forced copy `0`, `Afor_erase`). These give:
  - `tight_subset` (`blockMem_subset_insert` on this instance);
  - `tight_card` (the `+1` is attained);
  - positive control `actual_fits_one` (the actual block fits one slot exactly, with no free slot);
  - negative control `forced_not_fits_one` (the forced block then does NOT fit, so without GoodAD's free slot a
    forced run can overflow);
  - `forced_fits_two` (with one free slot it fits).


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / not_goodR_zero
Problem: The only negative control falsifies GoodR through its second clause (sub-pool bound S = 0), which plays no role in the fit lemmas. No test exercises the fit content (e.g. a run where a block has no free slot, so GoodR fails and/or the forced run does not fit). Coverage gap only; the statements are correct.
Author (round 1): [fixed] Added tests of the fit content on explicit pools: actual pools Bact (block {1}) and forced pools Afor = actual + forced copy 0 (Afor_erase). tight_subset instantiates blockMem_subset_insert, and tight_card shows the +1 is attained. The positive control actual_fits_one shows the actual block fits one slot exactly. The negative control forced_not_fits_one shows the forced block then does NOT fit, so without GoodAD's free slot the forced run can overflow. forced_fits_two shows that with one free slot it fits. not_goodR_zero is now described as a control of GoodR's definition only.
Reviewer A (round 1): resolved — New explicit-pool tests (Bact/Afor, Afor_erase, tight_subset, tight_card, actual_fits_one, forced_not_fits_one, forced_fits_two) exercise the +1 forced-copy bound and show the forced block overflows without a free slot and fits with one; listed by the gate.
Reviewer B (round 1): resolved — Tests now exercise the fit content: Afor_erase/tight_subset instantiate blockMem_subset_insert, tight_card shows the +1 is attained, actual_fits_one/forced_not_fits_one show that a block filling all slots in the actual run overflows once the forced copy is added, and forced_fits_two shows one free slot suffices. These are explicit-pool controls of the combinatorial step, which is what the lemma's content is.
Reviewer C (round 1): resolved — Tests.lean now has explicit-pool controls: Afor_erase/tight_subset instantiate blockMem_subset_insert, tight_card shows the +1 is attained, forced_not_fits_one shows a forced block overflowing without a free slot, forced_fits_two shows that one free slot suffices (checked in the current Tests.lean and the gate report).

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean / not_goodR_zero
Problem: (from step 1) The negative control only falsifies GoodR's sub-pool clause, which the fit lemmas do not use; no test exercises a non-fitting path. The description acknowledges that the tests are satisfiability checks only, so this is a coverage remark, not a defect.
Author (round 1): [fixed] Same fix as A1: tight_card / actual_fits_one / forced_not_fits_one / forced_fits_two exercise a non-fitting configuration and the role of the free slot.
Reviewer A (round 1): resolved — Same fix as A1: a non-fitting configuration is now exhibited (forced_not_fits_one) together with its fitting counterpart (forced_fits_two).
Reviewer B (round 1): resolved — Same revision as A1: a non-fitting forced configuration (forced_not_fits_one) is now exhibited.
Reviewer C (round 1): resolved — Same revision as A1: a non-fitting configuration (forced_not_fits_one) is exhibited.

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0252/Tests.lean (examples for fits_forced, fits_actual, prob_not_fitsAll)
Problem: The only instance (P0221's mB: two copies, one thread of 53 slots) makes Fits true on every run independently of GoodR, so the tests never exercise the content of fits_forced (a block that is full up to one slot in the actual run and gets the forced copy as its last member). There is no positive control where the free slot of GoodAD is actually needed, nor a negative control showing that without GoodR's free slot the forced run can overflow. The positive instantiations are also `example`s, so they are not listed by the gate.
Author (round 1): [fixed] Added the requested controls on explicit pools. Positive: the actual block {1} fits one slot exactly, and the forced block {0,1} fits with one free slot (forced_fits_two). Negative: with no free slot the forced block does not fit (forced_not_fits_one). The +1 is attained (tight_card). The positive process-level instantiations are now named theorems (fits_actual_mB, fits_forced_mB, prob_not_fitsAll_mB) with explicit statements, so the gate lists them. The description still says that the mB instances are satisfiability checks only, and that the +1 content is tested on explicit pools, not on a non-trivial forced process run.
Reviewer A (round 1): resolved — The process-level instantiations are now named theorems (fits_actual_mB, fits_forced_mB, prob_not_fitsAll_mB) shown in the gate report, and the free-slot argument is exercised on explicit pools; the mB instances remain satisfiability checks, which is disclosed.
Reviewer B (round 1): resolved — The process-level instantiations are now named theorems (fits_actual_mB, fits_forced_mB, prob_not_fitsAll_mB) listed by the gate, and the free-slot and +1 argument is exercised on explicit pools (tight_card, forced_not_fits_one, forced_fits_two). The process-level instance remains trivial, but that is disclosed and the combinatorial content is now tested.
Reviewer C (round 1): resolved — The process-level instantiations are now named theorems listed by the gate (fits_actual_mB, fits_forced_mB, prob_not_fitsAll_mB). The free-slot argument is tested on explicit pools. The triviality of the mB instance is disclosed.

### Issue B2 (reviewer B, severity minor)
Location: Pool/P0252/Tests.lean
Problem: As in step 1: the test instance mB (two copies, 53 slots) makes every run fit regardless of GoodR, so the free-slot and '+1 forced copy' argument of fits_forced is never exercised, and the positive instantiations are `example`s not listed by the gate. The description acknowledges the triviality, so this is coverage only.
Author (round 1): [fixed] As B1: named theorems instead of examples, and the free-slot argument is exercised by tight_card / forced_not_fits_one / forced_fits_two.
Reviewer A (round 1): resolved — As B1.
Reviewer B (round 1): resolved — Same revision as B1.
Reviewer C (round 1): resolved — Same revision as B1.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / not_goodR_zero
Problem: The only negative control shows that GoodR is false for S = 0 (its second clause). It does not touch the fit lemmas: no test shows a run that does NOT fit, or that fits_forced's conclusion can fail without GoodR (for example with sl j = 0). It is a control of the event's definition, not of the lemmas; wording or coverage only.
Author (round 1): [fixed] Added forced_not_fits_one: a block that fits one slot exactly in the actual run, plus the forced copy, does NOT fit. So fits_forced's conclusion fails without GoodR's free slot. tight_card shows the +1 bound is attained. The description now calls not_goodR_zero a control of the event's definition.
Reviewer A (round 1): resolved — forced_not_fits_one shows fits_forced's conclusion fails without GoodR's free slot; tight_card shows the +1 is attained.
Reviewer B (round 1): resolved — forced_not_fits_one shows the conclusion of the fit step fails without the free slot; tight_card shows the bound is attained; not_goodR_zero is now described only as a control of GoodR's definition.
Reviewer C (round 1): resolved — forced_not_fits_one exhibits the failure of the fit conclusion without GoodAD's free slot, and tight_card shows the +1 is attained. not_goodR_zero is now described as a control of GoodR's definition.

### Issue C2 (reviewer C, severity minor)
Location: Fits.lean / fits_actual, fits_forced
Problem: Both lemmas conclude for sp on the coin sequence extω rc0 rc (the prefix extended by rc0), while P0242.run_bound_occ's hfit and hfF are stated for an arbitrary ω. Using them in P0242 requires ω := extω rc0 rc. That is the natural choice for prefix expectations, and I checked that the instantiation type-checks (Scratch/Chk252.lean), but the description should say so explicitly.
Author (round 1): [fixed] PR.md now says in Limitations that both lemmas are stated on the path extω rc0 rc, that P0242's run_bound_occ is used with ω := extω rc0 rc (the natural choice for prefix expectations), and that nothing is claimed for other paths.
Reviewer A (round 1): resolved — Wording fix: the author states the Limitations now name the path extω rc0 rc and the instantiation ω := extω rc0 rc; this matches the Lean statements (my own scratch check also confirmed the instantiation type-checks).
Reviewer B (round 1): resolved — The Lean is unchanged and correct; the author reports the Limitations now state that both lemmas are on the path extω rc0 rc and that run_bound_occ is used with ω := extω rc0 rc. My own step-1 scratch check confirmed that instantiation type-checks. (PR.md is not in my review copy, so I rely on the author's stated wording; this is a wording-only issue.)
Reviewer C (round 1): resolved — Wording-only issue. The Lean is unchanged and correct, and my step-1 scratch check (Scratch/Chk252.lean) confirms the instantiation ω := extω rc0 rc type-checks against P0242's hfit/hfF. The author states that the Limitations now name this path; PR.md is not in my review copy, so I rely on that statement.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean / not_goodR_zero
Problem: (kept from step 1, minor) The negative control only refutes GoodR at S = 0; no test exhibits a non-fitting run or a forced run with a non-trivial extra copy. The PR.md tests bullet discloses that the tests are satisfiability checks, so this is coverage only.
Author (round 1): [fixed] Same fix as C1: the new explicit-pool tests exhibit a non-fitting forced block with a non-trivial extra copy (forced_not_fits_one), and its fitting counterpart with one free slot (forced_fits_two).
Reviewer A (round 1): resolved — Same fix as C1.
Reviewer B (round 1): resolved — Same revision as C1: a forced block with a non-trivial extra copy that does not fit (forced_not_fits_one) and its fitting counterpart with one free slot (forced_fits_two).
Reviewer C (round 1): resolved — Same revision as C1: a forced block with a non-trivial extra copy that does not fit (forced_not_fits_one), and its fitting counterpart (forced_fits_two).


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean proves what is claimed: GoodAD's spare slot per block gives the fit of the entry-order actual run and of every unsampled copy's forced copy-last run (forced run = actual run plus the copy, rule unchanged by the layout), and for a fixed round-coin prefix both fail with P0185/P0221's overflow probability. All issues were minor coverage/wording remarks and are fixed by the revision (explicit-pool controls of the +1 step, named instantiation theorems, the extω path stated in Limitations).
- Reviewer B: accept — The statements are correct and mean what the description says: GoodAD's free slot per block gives the actual-run fit (under sortLay) and every unsampled copy's forced copy-last run fit, in the shapes of P0242's hfit/hfF on the path extω rc0 rc, and the fixed-prefix failure probability is P0221's bound. All issues were minor coverage/wording points and were fixed by the revision (explicit-pool controls of the +1 step, named process-level instantiation theorems, path wording).
- Reviewer C: accept — fits_actual and fits_forced state exactly P0242's hfit and hfF on the path extω rc0 rc (instantiation at P := withAlgG checked in Scratch/Chk252.lean), proved via forced run = actual run + one copy and GoodAD's spare slot. prob_not_fitsAll is P0185/P0221's bound for the failure of both events per fixed round-coin prefix. All issues were minor test-coverage or wording points and are fixed in the current revision; no evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands