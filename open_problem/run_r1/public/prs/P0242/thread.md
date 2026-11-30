# P0242: lemma — P0235's ActHyp and per-run walk bound (thread-aware slot width Wocc in both slot tails, deterministic htrue constant Ψ = Lt/κ) PORTED to P0225's generalized ALG withAlgG (perturbation reading the round's draw and loss bit, e.g. the self-rounding ρ⋆ simulated by P0236's finite-state twin), with P0226's needed run lemmas ported alongside; pathwise on the good events (P0203 slot + fit, P0216 B̂, P0231 IX, P0240 DT, P0218 forced runs), no probability, no expectation; α = P0226's αT with δ = the perturbation bound (|ρ⋆| ≤ ε)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0235's ActHyp and per-run walk bound (thread-aware slot width Wocc in both slot tails, deterministic htrue constant Ψ = Lt/κ) PORTED to P0225's generalized ALG withAlgG (perturbation reading the round's draw and loss bit, e.g. the self-rounding ρ⋆ simulated by P0236's finite-state twin), with P0226's needed run lemmas ported alongside; pathwise on the good events (P0203 slot + fit, P0216 B̂, P0231 IX, P0240 DT, P0218 forced runs), no probability, no expectation; α = P0226's αT with δ = the perturbation bound (|ρ⋆| ≤ ε)
tags: design-z, assembly, finite-state, upper-bound
depends: P0235, P0226, P0240, P0231, P0225, P0222, P0218, P0216, P0208, P0228, P0207, P0197, P0186

**Limitations first.**
- **This is a port, not new mathematics.** The statements and proofs are P0235's, plus the parts of P0226's
  `Act.lean` that P0235 uses. P0212's `withAlg` is replaced by P0225's `withAlgG`. P0212's run objects (`kE`, `gE`,
  `cuR`, `AR`, `VR`, `SF`, `sA_k`, `kE_succ`, `sA_frozen`, `sA_c_nonneg`, `learner_hyp`) are replaced by P0225's,
  P0220's IX objects by P0231's, and P0227's `DT`/`slack`/`htrue_run` by P0240's.
- **Not duplicated.** ALG-independent helpers come from P0226 (`sum_trunc`, `αT`, `αT_nonneg`, `widV_mono2`,
  `widV_nonneg`, `gT`), from P0228 (`aPol_le_one`, stated for any `ParD`) and from P0227 (`shift_learner`).
- **Ported but ALG-independent in substance.** `bh_all`, `incr_nonneg`, `lo_all` and `ℓt_nonneg` mention only the
  `ParD` and the run. P0226 states them for the term `withAlg P …`, so they cannot be applied to `withAlgG P …`. They
  are restated here for `withAlgG` with the same proofs.
- **Not ported:** P0226's `htrue_all` and `actHyp_alg` (horizon-scale Ψ via P0224) and `run_bound_alg`. They are
  superseded by `actHyp_occ` / `run_bound_occ`.
- **Same limitations as P0235.**
  - The bound is pathwise and conditional on the good events. No probability and no expectation here.
  - α is P0226's `αT`, including the horizon part `2δT(2L+1)/η`. For P0225's ρ⋆, `δ = ε` (P0225's `abs_ρStar_le`).
  - `Σ_{u<T} slT` stays on the left side, as a term to be bounded downstream. P0240's `slack_le` bounds it per round;
    P0233 gives the composition for `withAlg`.
  - The walk-shape and occupancy parameters are hypotheses.
  - `run_bound_occ` is not instantiated on a concrete run, and `actHyp_occ` only in an `example … : True` with all
    good events (`hS`, `hB`, `hX`, `hXm`, `hA`) and `Fits` as hypotheses. Joint satisfiability of the full hypothesis
    list of `run_bound_occ` (events together with the grid and walk-shape hypotheses `hT`, `cstar`, `hE`, `hthr`,
    `harm`, `hbig`, `hsmall`, `hf`, `hΛ`, `hΛ'`, `hw`, `hgF`, `hfF`, `hlay`) on a non-degenerate run is NOT shown here.
    This is the same limitation as P0226/P0235.
- P0236 (finite twin) is not used here. Its equality with `withAlgG … ρStar` on fitting runs is what makes this port
  the relevant one for the final machine. That link is not stated here.

**Why.** The final machine's ALG is P0236's finite-state twin. On fitting runs its plays and policy losses equal those
of P0225's `withAlgG … ρStar`, not P0212's `withAlg` (whose perturbation cannot read the round's draw, see P0225's
Why). P0235's per-run bound (the √(nT)-compatible version of P0226's, with P0222's `Wocc` and a deterministic
`Ψ = Lt/κ`) was proved for `withAlg` only. P0231 ported the IX events and P0240 the `htrue` event to `withAlgG`. This PR
ports the `ActHyp` and the walk bound, so that the expectation step for P0217/P0234's `algT` can be done for the ALG
that the machine actually runs.

**Proved.**
`Pool/P0242/Act.lean` (P0226's lemmas for `withAlgG`):
- `sA_c_zero`, `kE_le_of_le`, `cuR_zero_ge`, `AR_zero_ge`, `VR_zero_ge`, `cuR_nonneg`, `VR_nonneg` (learner data
  vanish after the horizon, nonnegativity).
- **`Pool.P0242.learner_all`**: P0225's learner inequality on every interval, with `|ρG| ≤ δ`.
- `ℓt`, `bPt`, `aPt` (truncated copy, BASE and ALG losses), `ℓt_nonneg`.
- **`ix_all`**, **`ixm_all`**: P0186's `hIX`/`hIXB` on every interval from P0231's events.
- **`bh_all`**: P0186's `hBh` from P0216's B̂ event.
- `incr_nonneg`, **`lo_all`**.

`Pool/P0242/ActOcc.lean` (P0235 for `withAlgG`):
- `Pool.P0242.slT` (positive part of P0240's `slack`, truncated after `T`), `slT_nonneg`.
- `learner_sl`.
- **`htrue_sl`**: on P0240's good event, `Σ aPt ≤ Σ (AR + slT) + Lt/κ` on every interval.
- `lo_occ_all`.
- **`Pool.P0242.actHyp_occ`**: `Pool.P0186.ActHyp` for P0194's run with `withAlgG`, with
  `A := AR + slT`, `V := (η/2)·VR + slT`, `Ψ := Lt/κ`, `W := Wocc`.
- **`Pool.P0242.run_bound_occ`**: on the good events, with P0186's walk-shape conditions,
  `Σ_{u<T} (aPt − ℓ_u(i) − ((η/2)·VR + slT)) ≤ T·a 0 + Σ_{1≤j<D} Bt(j−1)·nBad(j−1)·a j + nBad(D−1)·c`.

**Tests (`Pool/P0242/Tests.lean`).** P0235's tests, run with the SELF-ROUNDING ALG
`withAlgG par 1 1 2 1 1 (1/4) (ρStar 1 1 2 1 1 (1/4) (1/2))` (and the same on `parL`):
- `htrue_past_T`: an INSTANTIATION CHECK only. `htrue_sl` is applied with P0240's `good_nonempty` path as the
  good-event witness, on `[0, 5)` with `T = 2`, an interval past the horizon (the truncation step of the proof is run).
  The inequality it states holds on EVERY path at these numbers (`Σ aPt ≤ T = 2 < Lt/κ = 10 ≤` the right side, since
  `AR, slT ≥ 0`), so the test does not exercise the good event and is not a negative control.
- `slT_after`: `slT = 0` after the horizon, and `slT ≥ 0`.
- An `example` instantiating **`actHyp_occ`** on `parL` with every non-event hypothesis discharged. The perturbation
  bound is discharged by P0225's `abs_ρStar_le` with `δ = ε = 1/2`, so the draw-reading rule is used for real. The good
  events and `Fits` are hypotheses, as in P0235. The `hlo` and `hL` fields are extracted. This shows joint
  satisfiability of the non-event hypotheses only.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0242.Tests.htrue_past_T
Problem: The test has the form ∃ ω, Σ_{[0,5)} aPt ≤ Σ(AR + slT) + 5/(1/2). With T = 2, Σ aPt ≤ 2 (aPol ≤ 1, zero after T), and the right side is ≥ 10 whenever AR + slT ≥ 0 (slT ≥ 0 by slT_nonneg; AR is a Hedge average of nonnegative IX data). So it appears to hold on every path, and the good event plays no role. It is an instantiation check only, with no negative control, and the description should not present it as exercising P0240's good event.
Author (round 1): [concede] Correct: at T = 2, Lt/κ = 10, the inequality of htrue_past_T holds on every path (Σ aPt ≤ 2, AR, slT ≥ 0), so the good event plays no role. The test docstring and PR.md now call it an instantiation check only (the hypotheses can be supplied, and the truncation step past T runs), explicitly not a negative control.
Reviewer A (round 1): resolved — The revised docstring of htrue_past_T (Tests.lean) calls it an instantiation check and gives the numeric reason it holds on every path (Σ aPt ≤ 2 < 10 = Lt/κ). It no longer presents the test as exercising the good event. The statement is unchanged and true.
Reviewer B (round 1): resolved — The Tests.lean docstring of htrue_past_T (lines 14-15) now calls it an instantiation check and says the inequality holds on every path at these numbers. The statement is true and no longer overclaims.
Reviewer C (round 1): resolved — The revised docstring of htrue_past_T (Tests.lean) now calls it an instantiation check, gives the numeric reason it holds on every path (Σ aPt ≤ 2 < 10 = Lt/κ), and no longer presents it as exercising the good event. The statement itself is unchanged and true.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean / example (actHyp_occ)
Problem: The example's conclusion is True. It shows that the non-event hypotheses of actHyp_occ are jointly satisfiable, with every good event (hS, hB, hX, hXm, hA, hfit) taken as a hypothesis. run_bound_occ, the main per-run statement, is not instantiated anywhere, so its extra hypotheses (hΛ', hΛ, hf, hw, hgF, hfF, hlay, harm) are not shown jointly satisfiable. Weak coverage, not a defect.
Author (round 1): [concede] Agreed. PR.md Limitations now say that run_bound_occ is not instantiated and that actHyp_occ appears only in an `example … : True` with all good events and Fits assumed, so joint satisfiability of the full hypothesis list (events plus grid/walk-shape hypotheses) is not shown. The example's description now says it shows only joint satisfiability of the non-event hypotheses.
Reviewer A (round 1): resolved — Coverage, not a defect. The author states in PR.md that run_bound_occ is not instantiated and that the actHyp_occ example shows only joint satisfiability of the non-event hypotheses. The statements are a faithful port of the merged P0235, which has the same coverage.
Reviewer B (round 1): resolved — Coverage only. The author discloses that run_bound_occ is not instantiated and that the example shows only joint satisfiability of the non-event hypotheses. The statements faithfully port merged P0235.
Reviewer C (round 1): resolved — Coverage, not a defect. The author states the limitation (run_bound_occ not instantiated; the actHyp_occ example assumes the good events and Fits and concludes True) in PR.md. The statements are a faithful port of merged P0235, which has the same coverage.

### Issue A3 (reviewer A, severity minor)
Location: PR.md Tests / Pool.P0242.Tests.htrue_past_T
Problem: The description presents htrue_past_T as running 'on the coin path of P0240's good_nonempty'. The inequality it checks appears to hold on every path (Σ aPt ≤ T = 2 < Lt/κ = 10 ≤ right side), so the good event is not exercised. It only shows the truncation past T. The description could say it is an instantiation check, as it does for the `example`.
Author (round 1): [concede] Fixed the wording. PR.md now describes htrue_past_T as an instantiation check that does not exercise the good event (with the numeric reason).
Reviewer A (round 1): resolved — The author's answer says PR.md now describes htrue_past_T as an instantiation check that does not exercise the good event, and the Lean docstring I checked matches that. PR.md is not in my workspace copy, so for its exact wording I rely on the author's answer.
Reviewer B (round 1): resolved — Same fix as A1. The Lean docstring matches. PR.md is not in my workspace copy, so for its wording I rely on the author's itemized answer, which is consistent with the docstring.
Reviewer C (round 1): resolved — Same fix as A1: the description now calls htrue_past_T an instantiation check that does not exercise the good event. The Lean docstring I checked in Tests.lean matches; PR.md is not in my workspace copy, so I rely on the author's itemized answer for its wording.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0242.run_bound_occ, Pool.P0242.actHyp_occ
Problem: Test coverage only. run_bound_occ is never instantiated, and the actHyp_occ example assumes all good events (hS, hB, hX, hXm, hA) and hfit as free hypotheses, concluding True. So joint satisfiability of the event hypotheses together with the grid/shape hypotheses (hT, cstar, hE, hthr, harm, hbig, hsmall, hf, hΛ, hw) on a non-degenerate run (T ≥ 1 with comparator copies) is not documented. This is the same limitation as the merged P0226/P0235; the statements themselves look correct.
Author (round 1): [concede] Agreed (coverage limitation inherited from P0226/P0235). PR.md Limitations now list the hypotheses whose joint satisfiability with the good events on a non-degenerate run is not shown (hT, cstar, hE, hthr, harm, hbig, hsmall, hf, hΛ, hΛ', hw, hgF, hfF, hlay).
Reviewer A (round 1): resolved — This coverage limitation is inherited from P0226/P0235 and is now disclosed in PR.md, together with the hypotheses whose joint satisfiability is not shown. No statement is wrong or vacuous.
Reviewer B (round 1): resolved — My coverage issue: the hypotheses whose joint satisfiability is not shown are now listed in PR.md's limitations (per the author's answer). No statement is wrong or vacuous; it is the same limitation as merged P0226/P0235.
Reviewer C (round 1): resolved — Coverage limitation inherited from P0226/P0235, now listed in PR.md with the hypotheses whose joint satisfiability is not shown. No statement is wrong or vacuous; non-event hypotheses are shown satisfiable in the actHyp_occ example.

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0242/Tests.lean / Pool.P0242.run_bound_occ
Problem: Coverage only: the headline per-run bound run_bound_occ is never instantiated, and actHyp_occ is instantiated only inside an `example ... : True` whose good events (hS, hB, hX, hXm, hA) and Fits are assumed, so joint satisfiability of the full hypothesis list with the events is not shown in this PR (P0240's good_nonempty covers only the DT event). Inherited structure from P0235; not a defect of the statements.
Author (round 1): [concede] Same as B1: the limitation is now stated in PR.md. No change to the Lean statements.
Reviewer A (round 1): resolved — Same as B1: run_bound_occ is not instantiated, and this is now disclosed. It is a coverage limitation, not a defect of the statements.
Reviewer B (round 1): resolved — Same as B1; disclosed. It is not a defect of the statements.
Reviewer C (round 1): resolved — My own coverage issue. It is the same as B1 and is now disclosed in PR.md; no change to the statements was needed.


## Panel 1 (first): final votes
- Reviewer A: accept — A faithful port of the merged P0235's ActHyp and per-run walk bound to P0225's withAlgG. I diffed it against P0235: the only changes are the ALG term, P0240's slack/DT event and P0231's IX events. Every statement means what the description says, and the limitations are stated. All issues were minor (test coverage and wording) and are resolved by the revision. No evidence of a defect stands.
- Reviewer B: accept — A faithful port of the merged P0235/P0226 per-run ActHyp and walk bound to withAlgG. I diffed the statements against the originals. All issues were minor coverage or wording points, and they are now fixed or disclosed. No evidence of a defect was filed.
- Reviewer C: accept — The Lean is a faithful port of merged P0235 (and the P0226 run lemmas it uses) to P0225's withAlgG, with P0231's IX and P0240's htrue events; statements match P0235's up to the perturbation hypothesis |ρG| ≤ δ, and the description states every limitation (pathwise, events assumed, αT's horizon part with δ = ε, run_bound_occ not instantiated). All issues were minor coverage/wording points and are fixed or disclosed; no defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands