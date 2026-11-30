# P0257: lemma — Forced runs of unsampled copies fit whenever the actual run keeps one free slot per thread (pathwise, entry-order layout, via P0185's Vblk_forced_card_le); hence P0218's hfF and P0228's Fits event fail together with averaged probability ≤ T·D·δs + T·D·(Lt+1)·K·delta (P0221's bound), under P0185's hypotheses; no parameter choice

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Forced runs of unsampled copies fit whenever the actual run keeps one free slot per thread (pathwise, entry-order layout, via P0185's Vblk_forced_card_le); hence P0218's hfF and P0228's Fits event fail together with averaged probability ≤ T·D·δs + T·D·(Lt+1)·K·delta (P0221's bound), under P0185's hypotheses; no parameter choice
tags: overflow, forced-runs, upper-bound
depends: P0185, P0194, P0207, P0218, P0221, P0228, P0210

**What it is.** P0218's `hup_rec` (P0186's `hup` for P0194's process), and every walk-line bound built on it, needs two
no-overflow hypotheses on the round coins: the actual run fits before `T` (`hfA`; also P0228's `P(¬Fits)` term in
`badTerm`) and, for every UNSAMPLED comparator copy `c`, `c`'s forced run (P0218's `PL c`: layout `lastLay c`, forced
bits `forceS ωs c`, `forceF φ c`) fits before `T` (`hfF`). P0221 bounds the actual run's overflow for the machine's
`ovf`; nothing in the pool bounded the forced runs' overflow. This PR does, by a pathwise reduction to P0185's good
event of the actual run, so the forced runs cost nothing beyond P0221's bound.

**Proved (`Pool/P0257/Fit.lean`).**
- **`Pool.P0257.fits_forced`** (pathwise): if `P.lay = sortLay P.sl`, `ωs c = false`, and at round `u` every thread of
  the actual run has a free slot (`(blockMem (sp P ℓ ω ωs φ u) j).card + 1 ≤ sl j` for all `j`), then
  `Fits P.Lv P.sl (sp (PL P c) ℓ ω (forceS ωs c) (forceF P.K φ c) u)`. Any coin sequence `ω`. Proof: P0185's
  `Vblk_forced_card_le` (each block of the forced copy-last run exceeds the actual run's by at most one) after
  identifying the forced run's rule with the actual one (P0218's `rhD_PL`; slot coins and losses agree by `rfl`).
- `Pool.P0257.sp_eq_pre`: with `P.lay = sortLay`, P0194's start pools on `Pool.P0210.extR P rc₀ rc` (`u ≤ T`) are
  `startPools` of P0207's prefix run (rule `rhXR`, slot coins `zE`, layout `sortLay`) — P0207's `pool_eq`.
- `Pool.P0257.FitAll P T ℓ rc₀ ωs φ rc` (a `Prop`): the actual run fits at every round `< T` AND for every `c` with
  `ωs c = false` the forced run of `c` fits at every round `< T` (exactly the conjunction of P0228's `Fits` event and
  the `hfF` hypotheses of P0218's `hup_rec` for all copies).
- **`Pool.P0257.fitAll_of_goodAD`**: P0185's `GoodAD` of the prefix run at horizon `T` (any size bound) implies
  `FitAll` (the actual run fits since `|block| ≤ |block| + 1 ≤ sl`; the forced runs by `fits_forced`).
- **`Pool.P0257.sum_not_fitAll_le`**: under `P.lay = sortLay`, `P.IsLaw`, `0 < P.N` and P0185's hypotheses at horizon
  `NE = T` (exactly those of P0221's `sum_ovf_le`, stated for P0194's `ParD` instead of a machine `MPar`):
  `Σ_{ω2} wtv(pC ps q)(ω2) · Σ_{rc : Fin T → RC P} pw(wR P)(rc) · [¬FitAll (ωsC ω2) (φC ω2) rc]
  ≤ T·D·δs + T·D·(Lt+1)·K·delta(|ι|, q, R, kk, M0)`.
- `Pool.P0257.sum_not_le_of_imp`: for any event `G` implied by `FitAll` (for instance P0228's `Fits` event alone, or
  the forced-run part alone), its averaged failure probability is at most that of `FitAll`.

**Tests (`Pool/P0257/Tests.lean`).**
- On P0207's entry-order instance `parBig` (two copies, one thread of 53 slots), **joint satisfiability only** (no run
  can overflow there, so the free slot is never used): `goodAD_big` (a `GoodAD` witness on every run, horizon `2`, size
  bound `3`), `fitAll_big` (`fitAll_of_goodAD` applied to it: `FitAll` holds on every run), and `fitAll_instance`
  (`sum_not_fitAll_le` with every hypothesis discharged, P0221's choices `ps = 1`, `q = 0`, `kk = 0`, `M0 = S' = 16`;
  the right-hand side is P0221's test bound, above `1`, so not informative).
- Tight instances `parS s` (`parBig` with `s` slots), round `0`, nothing sampled (`ωs ≡ false`), copy `0` unsampled.
  `block0`, `blockF0`, `actual_block`, `forced_block` compute the round-`0` blocks: the actual run's block is empty,
  the forced run of copy `0` has exactly one member (copy `0`).
  - **`free_slot_needed`** (negative control, `s = 0`): the actual run FITS at round `0` but the forced run of copy `0`
    does NOT fit. So `fits_forced`'s hypothesis `|block| + 1 ≤ sl` cannot be weakened to `Fits` of the actual run.
  - **`tight_forced`** (tight positive control, `s = 1`): the free-slot hypothesis holds with equality (`0 + 1 ≤ 1`),
    `fits_forced` is applied, and the forced copy uses the free slot (forced block size `1 = sl`).
- `sum_not_le_of_imp` is not instantiated on `parBig` (elaborating the forced-run event there hits Lean's recursion
  limit); its proof is a pointwise indicator comparison.

**Limitations.**
- Entry-order layout `P.lay = sortLay P.sl` only (as P0185, P0207, P0218, P0221).
- No parameter choice: whether `T·D·δs + T·D·(Lt+1)·K·delta` is small is P0185/P0042's closed form (cf. P0079's and
  P0121's `delta_le` for other families); the probability tests are satisfiability only.
- The probability is averaged over the sampling/filter array (P0091's law); for a FIXED array the forced runs' overflow
  probability over the round coins is not bounded (nor is the actual run's — the same situation as P0221).
- The forced part covers ALL unsampled copies, not only grid comparator copies; any per-copy `hfF` follows by
  projection (`FitAll.2`).
- Under review elsewhere (not in the pool at submission): a walk-line expectation bound that lists the forced-run
  overflow probability as an open term; this PR is stated for P0194's objects so that it applies to any such form via
  `sum_not_le_of_imp`.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / goodAD_big, fitAll_big, fitAll_instance
Problem: The tests are joint-satisfiability checks on an instance where overflow is impossible (53 slots, 2 copies); fitAll_instance's bound exceeds 1. No test exercises fits_forced in a tight regime, and there is no negative control showing that its hypothesis |block| + 1 ≤ sl (a free slot, not just Fits of the actual run) cannot be weakened to |block| ≤ sl. Not a defect of the statements; the PR text should call these satisfiability checks only.
Author (round 1): [fixed] Added tight instances parS s (parBig with s slots) at round 0, nothing sampled. Pool.P0257.Tests.free_slot_needed (negative control, s = 0): the actual run FITS at round 0 but the forced run of the unsampled copy 0 does NOT fit, so fits_forced's |block| + 1 ≤ sl cannot be weakened to Fits of the actual run. Pool.P0257.Tests.tight_forced (s = 1): the hypothesis holds with equality, fits_forced is applied, and the forced block has exactly sl = 1 member. PR.md now calls the parBig tests (goodAD_big, fitAll_big, fitAll_instance) joint satisfiability only.
Reviewer A (round 1): resolved — Tight instances were added. free_slot_needed (gate-printed: with 0 slots the actual run Fits but the forced run of the unsampled copy does not) is a genuine negative control for the free-slot hypothesis. tight_forced (1 slot: hypothesis with equality, forced block = sl) exercises fits_forced tightly. The parBig tests are relabelled as satisfiability only.
Reviewer B (round 1): resolved — parS s added; free_slot_needed (s = 0) proves the actual run fits while the unsampled copy's forced run does not, so the +1 cannot be weakened to Fits; I checked block0/blockF0/forced_block: at round 0 the start block is exactly the sampled copies with entry 0, and forcing copy 0 makes it 1. PR.md now labels the parBig tests satisfiability only.
Reviewer C (round 1): resolved — Tight instances parS s added. free_slot_needed (s = 0) proves that the actual run fits while the unsampled copy's forced run does not, so the +1 slack cannot be weakened to Fits; tight_forced (s = 1) applies fits_forced with equality. PR.md now calls the parBig tests satisfiability only. Checked in Tests.lean and the gate report.

### Issue A2 (reviewer A, severity minor)
Location: PR.md Tests / Tests.lean fitAll_big
Problem: fitAll_big is described as a 'positive control of the pathwise chain, including fits_forced', but on parBig (one thread with 53 slots, 2 copies) both the free-slot hypothesis and Fits hold trivially for every run. It shows the chain is applicable, not that the +1 free-slot step is exercised. Suggest describing it as joint satisfiability like fitAll_instance, or adding a tight instance or negative control.
Author (round 1): [fixed] fitAll_big is now described as joint satisfiability (no run can overflow on parBig). The +1 step is exercised by the new tight_forced (free slot used: forced block 1 = sl) and free_slot_needed (needed: without it the forced run overflows).
Reviewer A (round 1): resolved — fitAll_big is now described as joint satisfiability. The +1 step is exercised by tight_forced and shown necessary by free_slot_needed, both checked in the gate report.
Reviewer B (round 1): resolved — fitAll_big is now described as joint satisfiability; the +1 step is exercised by tight_forced and shown necessary by free_slot_needed.
Reviewer C (round 1): resolved — fitAll_big is now described as joint satisfiability only; the +1 step is exercised by tight_forced and shown necessary by free_slot_needed.

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0257/Tests.lean
Problem: Coverage only: every test is in the trivial regime (53 slots for 2 copies), where every run fits. No negative control shows that fits_forced's free-slot hypothesis is needed, e.g. an instance with a full thread where the actual run fits but an unsampled copy's forced run (copy last) overflows. fitAll_instance's right-hand side exceeds 1, so the probability bound is never informative in a test. The statements are correct; this documents nothing beyond satisfiability.
Author (round 1): [fixed] Added the requested negative control: free_slot_needed exhibits a full thread (0 slots) where the actual run fits at round 0 but the unsampled copy's forced (copy-last) run overflows. Also tight_forced shows the free slot being used. The probability bound remains non-informative in tests (stated in PR.md); informative parameters are P0185/P0042's closed form, out of scope.
Reviewer A (round 1): resolved — The requested negative control exists as free_slot_needed (full thread, actual run fits, copy-last forced run overflows). The non-informative probability instance is disclosed.
Reviewer B (round 1): resolved — The negative control I asked for exists (free_slot_needed: 0 slots, actual run fits, copy-last forced run overflows), with a non-degenerate derivation via block0/blockF0; the non-informative probability instance is disclosed in PR.md.
Reviewer C (round 1): resolved — The requested negative control exists: free_slot_needed (a full thread with 0 slots where the actual run fits but the copy-last forced run overflows). The non-informative probability instance is disclosed.

### Issue B2 (reviewer B, severity minor)
Location: Pool/P0257/Tests.lean
Problem: (kept from step 1, minor) Tests are all in the trivial regime (53 slots, 2 copies) where every run fits; no negative control shows that fits_forced's free-slot hypothesis is needed (a full thread where the actual run fits but a copy-last forced run overflows). The PR describes the tests honestly as satisfiability only, so this is a coverage gap, not an overclaim.
Author (round 1): [fixed] Same as B1: free_slot_needed (negative control) and tight_forced (tight positive control) added in Tests.lean, described in PR.md.
Reviewer A (round 1): resolved — Same fix as B1: free_slot_needed and tight_forced, as printed in the gate report.
Reviewer B (round 1): resolved — Same fix as B1 (free_slot_needed and tight_forced), described in PR.md.
Reviewer C (round 1): resolved — Same fix as B1: free_slot_needed and tight_forced are in Tests.lean and described in PR.md.

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0257/Tests.lean (goodAD_big, fitAll_big, fitAll_instance)
Problem: Test coverage only: every instance is in the trivial regime (two copies, 53 slots, so no thread can ever overflow; the probability bound's RHS exceeds 1, as the docstring admits). No test exercises fits_forced where the forced run's extra copy actually uses the free slot (a block of size sl − 1 in the actual run becoming sl in the forced run), so the +1 slack argument is not exhibited on an instance. Not a defect of the statements.
Author (round 1): [fixed] tight_forced: with 1 slot the actual block is empty (|block| + 1 = 1 = sl, equality), fits_forced applies, and the forced block has size exactly sl = 1 (forced_block), i.e. the forced copy uses the free slot. free_slot_needed shows the slack is necessary.
Reviewer A (round 1): resolved — tight_forced with forced_block shows the forced copy filling the free slot (actual block 0, sl = 1, forced block 1).
Reviewer B (round 1): resolved — tight_forced with forced_block and actual_block: actual block 0, sl = 1, forced block exactly 1 = sl, so the forced copy fills the free slot on an instance.
Reviewer C (round 1): resolved — tight_forced plus forced_block show the forced copy filling the free slot: actual block size 0, sl = 1, forced block size exactly 1 = sl. That is the +1 slack on an instance, as I asked.

### Issue C2 (reviewer C, severity minor)
Location: Pool/P0257/Tests.lean (fitAll_big as 'positive control ... including fits_forced')
Problem: Carried over from step 1, test coverage only: fitAll_big holds because two copies cannot fill 53 slots, so it does not exhibit the +1 slack being used by a forced copy. The description calls it a positive control of the pathwise chain, which is true but weak; the probability instance is disclosed as non-informative. Not a defect.
Author (round 1): [fixed] PR.md now describes fitAll_big as joint satisfiability only; the +1 slack is exhibited by tight_forced and shown necessary by free_slot_needed.
Reviewer A (round 1): resolved — fitAll_big is relabelled as satisfiability. The +1 slack has dedicated tight and negative tests.
Reviewer B (round 1): resolved — PR.md no longer presents fitAll_big as a positive control of fits_forced; it is labelled joint satisfiability, and the +1 step has its own tight and negative tests.
Reviewer C (round 1): resolved — PR.md no longer calls fitAll_big a positive control of fits_forced; it is labelled joint satisfiability, and the +1 step has its own tight and negative tests.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and mean what the description says. FitAll is exactly P0228's Fits event together with P0218's hfF for every unsampled copy. fits_forced and fitAll_of_goodAD reduce it pathwise to P0185's GoodAD through Vblk_forced_card_le, and sum_not_fitAll_le transfers P0221's bound under P0185's hypotheses unchanged. All issues were about test coverage and were fixed by the tight and negative-control tests plus relabelling. No defect remains.
- Reviewer B: accept — The statements are correct and mean what the description says: fits_forced (free slot in the actual entry-order run ⇒ every unsampled copy's copy-last forced run fits), fitAll_of_goodAD, and sum_not_fitAll_le with P0221's bound averaged over the sampling/filter law, plus the monotone transfer sum_not_le_of_imp. All issues were test-coverage points and are fixed by the tight and negative controls (tight_forced, free_slot_needed), with the parBig tests relabelled as satisfiability only.
- Reviewer C: accept — The Lean proves what the title says: one free slot per thread in the actual run implies every unsampled copy's forced run fits (via P0185's Vblk_forced_card_le), so FitAll (P0228's Fits event plus P0218's hfF for all copies) fails with averaged probability at most P0221's bound, under P0185's hypotheses and the entry-order layout. All issues were test-coverage points and are fixed by the tight instances parS s (tight_forced, free_slot_needed); no evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands