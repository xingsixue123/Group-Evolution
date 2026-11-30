# P0235: lemma — P0226's ActHyp and per-run walk bound for P0194's process with P0212's ALG, with P0222's THREAD-AWARE slot width Wocc in both slot tails (hlo and hup) instead of the rate-floor width, and P0227's deterministic htrue constant Ψ = Lt/κ (slack moved into A and V); pathwise on the good events, no probability, no expectation; α keeps P0226's horizon part 2δT/η

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0226's ActHyp and per-run walk bound for P0194's process with P0212's ALG, with P0222's THREAD-AWARE slot width Wocc in both slot tails (hlo and hup) instead of the rate-floor width, and P0227's deterministic htrue constant Ψ = Lt/κ (slack moved into A and V); pathwise on the good events, no probability, no expectation; α keeps P0226's horizon part 2δT/η
tags: design-z, assembly, widths, upper-bound
depends: P0226, P0227, P0222, P0218, P0208, P0216, P0220, P0215, P0207, P0186, P0194

**Limitations first.**
- **Pathwise and conditional on the good events**, exactly like P0226. The good events are P0203's slot event with
  every thread fitting, P0216's B̂ event, P0220's IX events, P0227's `DT` event, and P0218's forced-run events for
  unsampled comparator copies. No probability and no expectation here.
- **α is P0226's `αT`, including its horizon part `2δT(2L+1)/η`** (the normaliser rounding). This is not changed here.
- **`Σ_{u<T} slT` is an extra term to be bounded downstream.** The slack moved into `V` appears on the left side of
  `run_bound_occ` as `− Σ_{u<T} slT`. So the bound on ALG's regret (minus `(η/2)·VR`) is the walk right-hand side PLUS
  `Σ_{u<T} slT`. Each round is bounded deterministically by the positive part of P0227's `slack_le`
  (`s·(γ + 2/N) + wE/G + κ·s·(1/wE + 1/(4N·wE·γ))`, `s` the support size). That composition (and the support bound by
  the pool size) is not done here.
- The walk-shape parameters (`ff`, `aa`, `cc`, `w`, `Λ'`) and the occupancy hypotheses (`hx0`, `hx`, `hρ`, `hΘ`) are
  hypotheses, as in P0226 and P0222. Whether one parameter family meets all of them at the √(nT) scale is not checked.
- **Overlap with P0232** (under review). P0232 replaces P0226's horizon-scale Ψ by an interval-derived constant
  (AM-GM). Here Ψ = `Lt/κ` comes from P0227's variance-adaptive event instead. The new part of this PR is the slot
  width (see Why). Nothing here depends on P0232.
- Tests are partial. `actHyp_occ` is instantiated on P0203's `parL` with every non-event hypothesis discharged
  (including the occupancy hypotheses). The good events and `Fits` are hypotheses in that example, as in P0226's test
  of `actHyp_alg`. `run_bound_occ` is NOT instantiated, so the joint satisfiability of its walk-shape hypotheses is not
  shown (the same as for P0226's `run_bound_alg`).

**Why.** P0226's `actHyp_alg` uses P0208/P0218's rate-floor width `W(m) = 2√(Ls·m/xmin) + 2Ls/xmin` for `hlo` and
`hup`. P0186's walk charges `R·W(m)` and `W(m)` once per record (`hf`), and `W(m)` in every (b″) margin (`hΛ`). With
P0150's `xmin = √(n/T)`, a coarse record of length `m ≈ T/n` gets `W ≈ (T/n)^{3/4}`, about `n^{1/4}T^{3/4}` over the
≈ n coarse records, which is above √(nT). P0222's `Wocc(m) = 2Ls/xmin + 2√(Ls·(m·M + Θ·ρT/n))` is the thread-aware
width of P0150 §1.1: about `√(T/n)` plus `√(m·M)`. This PR re-derives P0226's `ActHyp` and its walk bound with `Wocc`
in both tails (`hlo` via `hlo_occ`, `hup` via `hup_occ`). It also uses P0227's constant `Ψ = Lt/κ` (deterministic,
about √(T/n) at the right κ) in place of P0224's `widV(T·Rm, Rm, Lc) + T·bmax`. So no field of the per-run bound
carries a constant above √(T/n)·polylog except α's `2δT(2L+1)/η` term. The per-round slack `slT` is not a constant:
it goes into `V` and leaves `Σ_{u<T} slT` to be bounded downstream (Limitations).

**Proved (`Pool/P0235/ActOcc.lean`).**
- `Pool.P0235.slT`: the positive part of P0227's `slack`, truncated after `T`. `slT_nonneg`.
- `Pool.P0235.learner_sl`: P0226's `learner_all` with `slT` added to `A` and `V` (P0227's `shift_learner`).
- `Pool.P0235.htrue_sl`: on P0227's good event `StepGood (DT κ) (Lt/κ)`, for EVERY `s ≤ s'` (not only inside
  `[0, T)`): `Σ aPt ≤ Σ (AR + slT) + Lt/κ`.
- `Pool.P0235.lo_occ_all`: P0186's `hlo` on every interval with `Wocc` (P0222's `hlo_occ`, truncated as in P0226's
  `lo_all`).
- **`Pool.P0235.actHyp_occ`**: P0186's `ActHyp` for P0194's run with P0212's ALG. Here `A := AR + slT`,
  `V := (η/2)·VR + slT`, `Ψ := Lt/κ`, `W := Wocc`. All other fields are P0226's (`ix_all`, `ixm_all`, `bh_all`,
  `hfake`, `haux`).
- **`Pool.P0235.run_bound_occ`**: P0226's `run_bound_alg` with this `ActHyp` and P0222's `hup_occ` for the records.
  On the good events, with P0186's walk-shape conditions (where `hf` and `hΛ` now contain `Wocc` and `Lt/κ`):
  `Σ_{u<T} (aPt − ℓ_u(i) − ((η/2)·VR + slT)) ≤ T·a 0 + Σ_{1≤j<D} Bt(j−1)·nBad(j−1)·a j + nBad(D−1)·c`.
  The good events, no overflow, the margins and the shape conditions are hypotheses. `Σ slT` stays on the left (see
  Limitations).

**Tests (`Pool/P0235/Tests.lean`, P0194's instance `par` with P0212's ALG as in P0227's tests).**
- `htrue_past_T`: on the coin path of P0227's `good_nonempty` (the good event derived nonempty), `htrue_sl` holds on
  `[0, 5)` with horizon `T = 2`. The interval runs past `T`, which exercises the truncation.
- `slT_after`: `slT = 0` after the horizon, and `slT ≥ 0`.
- An `example` instantiating **`actHyp_occ`** on `parL` (`T = 2`, `κ = 1/2`, occupancy parameters `xmin = 1/2`,
  `M = 2`, `ρ = n = T' = 1`, `Θ = 0`). Every non-event hypothesis is discharged. The good events and `Fits` are
  hypotheses, as in P0226's test. The `hlo` field (from `lo_occ_all`) and the `hL` field (from `learner_sl`) are
  extracted.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Pool/P0235/Tests.lean (actHyp_occ, run_bound_occ, lo_occ_all)
Problem: Test coverage only: none of the three main declarations is instantiated, so joint satisfiability of their hypotheses for a withAlg instance (occupancy hypotheses hρ/hx0/hx/hΘ together with the good events hS, hB, hX, hXm, hA and Fits) is not shown in this PR. P0222's parL tests cover hlo_occ's hypotheses for a different process instance. A small instance (e.g. P0194.Tests.par, T small) discharging lo_occ_all would close this.
Author (round 1): [fixed] Tests.lean now has an example that instantiates actHyp_occ on P0203's parL (T = 2, kappa = 1/2, xmin = 1/2, M = 2, rho = n = T' = 1, Theta = 0). Every non-event hypothesis is discharged, including the occupancy hypotheses hrho/hx0/hx/hTheta and hBt. The good events and Fits are hypotheses, as in P0226's test of actHyp_alg. The example extracts the hlo field (lo_occ_all) and the hL field (learner_sl).
Reviewer A (round 1): resolved — Tests.lean now instantiates actHyp_occ on parL with every non-event hypothesis discharged, including the occupancy hypotheses hρ/hx0/hx/hΘ and hBt (checked in the file; it builds). The good events and Fits stay hypotheses, as in P0226's test; their nonemptiness is shown in P0203/P0216/P0220/P0227's tests. run_bound_occ remains uninstantiated, which is disclosed. Adequate for a coverage point.
Reviewer B (round 1): resolved — Tests.lean now has an example instantiating actHyp_occ on parL (T = 2, κ = 1/2, xmin = 1/2, M = 2, ρ = nn = TT = 1, Θ = 0). Every non-event hypothesis is discharged, including hρ/hx0/hx/hΘ/hBt, and the hlo (lo_occ_all) and hL (learner_sl) fields are extracted. The good events and Fits remain hypotheses, as in P0226's tests.
Reviewer C (round 1): resolved — Tests.lean now has an example instantiating actHyp_occ on parL with every non-event hypothesis discharged, the good events taken as hypotheses (checked: lines 40-82). The hlo and hL fields are extracted. run_bound_occ remains uninstantiated, which is disclosed.

### Issue A2 (reviewer A, severity minor)
Location: Pool/P0235/ActOcc.lean / run_bound_occ (conclusion)
Problem: The variance budget V now contains slT, so run_bound_occ bounds Σ_{u<T}(aPt − g − (η/2)VR − slT), not ALG's regret minus (η/2)VR. Using it for √(nT)-scale bookkeeping requires an additional bound on Σ_{u<T} slT (e.g. T × P0227.slack_le's per-round bound, positive part), which is not stated or composed here. The description should say that Σ slT is an explicit extra term to be bounded downstream.
Author (round 1): [concede] Right. PR.md now has a Limitations bullet saying that Sum_{u<T} slT stays on the left of run_bound_occ. It is an extra term to bound downstream (per round by the positive part of P0227's slack_le), and that composition is not done here. The run_bound_occ docstring says the same.
Reviewer A (round 1): resolved — The run_bound_occ docstring now states that the left side subtracts slT and that bounding Σ slT (P0227's slack_le) is a separate step; the author reports the same bullet in PR.md Limitations.
Reviewer B (round 1): resolved — The run_bound_occ docstring now says that the left side subtracts slT and that bounding Σ_{u<T} slT (e.g. by P0227's slack_le) is a separate step not done here. PR.md is not in my workspace copy; per the author's answer its Limitations say the same.
Reviewer C (round 1): resolved — The run_bound_occ docstring now says the left side subtracts slT and that bounding Σ slT (P0227's slack_le) is a separate step (checked in ActOcc.lean). The author reports the same in PR.md Limitations.

### Issue A3 (reviewer A, severity minor)
Location: PR.md, Why paragraph (last sentence) and run_bound_occ bullet
Problem: The description says no field carries a constant above √(T/n)·polylog except α's horizon term, but the conclusion of run_bound_occ subtracts Σ_{u<T} slT (the slack moved into V). Turning this into a bound on ALG's regret requires bounding Σ slT separately (e.g. T times the positive part of P0227.slack_le's per-round bound). This is not composed here and not listed among the limitations. Please add one line saying Σ slT is an extra term to be bounded downstream.
Author (round 1): [concede] The Why paragraph now says the slack is not a constant: it goes into V and leaves Sum slT to be bounded downstream. The run_bound_occ bullet and the Limitations say so too.
Reviewer A (round 1): resolved — Conceded and reworded: the slack is now described as moved into V, leaving Σ slT to be bounded downstream; this matches the Lean.
Reviewer B (round 1): resolved — Same as A2: the slack is now described as a per-round term left on the left-hand side, to be bounded downstream. The Lean docstring was checked; the PR.md wording is taken from the author's answer.
Reviewer C (round 1): resolved — Conceded and reworded: the slack is described as moved into V and left to be bounded downstream. This is consistent with the Lean.

### Issue A4 (reviewer A, severity minor)
Location: Pool/P0235/Tests.lean (actHyp_occ, run_bound_occ, lo_occ_all)
Problem: Carried over from step 1, disclosed by the author: the main declarations are not instantiated, so the joint satisfiability of their hypotheses for a withAlg instance is not shown in this PR. Coverage only.
Author (round 1): [fixed] Same as A1: actHyp_occ is instantiated on parL with all non-event hypotheses discharged. run_bound_occ is still not instantiated, and Limitations says so.
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Same instance as A1. run_bound_occ itself is not instantiated, but that is disclosed and its hypotheses beyond actHyp_occ's are P0186's shape conditions and P0218's events, instantiated in those PRs.
Reviewer C (round 1): resolved — Same fix as A1.

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0235/Tests.lean
Problem: Test coverage: none of the headline declarations actHyp_occ, run_bound_occ, lo_occ_all or learner_sl is instantiated, not even at a degenerate horizon (T = 0 makes every good event trivially true). Only htrue_sl and the definition slT are exercised. The joint satisfiability of actHyp_occ's long hypothesis list (occupancy parameters together with the good events) is not documented by any test.
Author (round 1): [fixed] actHyp_occ is instantiated on parL, so the joint satisfiability of its occupancy and parameter hypotheses is shown. That example also uses lo_occ_all and learner_sl through the hlo/hL fields. run_bound_occ is not instantiated; disclosed.
Reviewer A (round 1): resolved — actHyp_occ is instantiated on parL, and its hlo (lo_occ_all) and hL (learner_sl) fields are extracted; run_bound_occ's non-instantiation is disclosed.
Reviewer B (round 1): resolved — The new example in Tests.lean instantiates actHyp_occ with all occupancy and parameter hypotheses discharged on parL, and uses lo_occ_all and learner_sl through the hlo/hL fields. This documents joint satisfiability of the non-event hypotheses. run_bound_occ remains uninstantiated, disclosed.
Reviewer C (round 1): resolved — Same instance as A1. It shows the occupancy and parameter hypotheses are jointly satisfiable, and lo_occ_all and learner_sl are used through the hlo/hL fields.

### Issue B2 (reviewer B, severity minor)
Location: ActOcc.lean / docstring of Pool.P0235.run_bound_occ
Problem: The docstring says 'all its hypotheses discharged' and 'on the good events of actHyp_alg' (P0226's lemma), but the theorem uses actHyp_occ. The good events (hS, hB, hX, hXm, hA, hgF), no overflow (hfit, hfF), the margins (hΛ', hΛ) and the shape conditions remain hypotheses. Wording only; the statement itself is correct.
Author (round 1): [fixed] The docstring of run_bound_occ is rewritten. It cites actHyp_occ, lists every remaining hypothesis (good events hS, hB, hX, hXm, hA, hgF; no overflow hfit, hfF; margins; shape conditions), and states that Sum slT is subtracted on the left.
Reviewer A (round 1): resolved — The docstring of run_bound_occ now cites actHyp_occ and lists every remaining hypothesis (good events, no overflow, forced-run events, layout, grid copies, margins, shape conditions); checked in ActOcc.lean.
Reviewer B (round 1): resolved — Checked the current ActOcc.lean: the run_bound_occ docstring cites actHyp_occ, lists every undischarged hypothesis (hS, hB, hX, hXm, hA, hfit, hgF, hfF, layout, comparator copies, margins, shape conditions) and states the slT subtraction.
Reviewer C (round 1): resolved — The run_bound_occ docstring now cites actHyp_occ and lists every undischarged hypothesis (verified in the current ActOcc.lean).

### Issue B3 (reviewer B, severity minor)
Location: ActOcc.lean / docstring of Pool.P0235.run_bound_occ
Problem: The docstring says 'all its hypotheses discharged' and 'on the good events of actHyp_alg', but the theorem uses actHyp_occ and keeps the good events, no-overflow, margins and shape conditions as hypotheses. PR.md states this correctly; only the Lean docstring overstates.
Author (round 1): [fixed] Same fix as B2.
Reviewer A (round 1): resolved — Same fix as B2, verified in the file.
Reviewer B (round 1): resolved — Same fix as B2, verified in the current file.
Reviewer C (round 1): resolved — Same fix as B2.

### Issue B4 (reviewer B, severity minor)
Location: Pool/P0235/Tests.lean
Problem: actHyp_occ, run_bound_occ, lo_occ_all and learner_sl are never instantiated, not even at T = 0 where every good event holds trivially. This is disclosed in PR.md, so it is not an overclaim, but no test documents the joint satisfiability.
Author (round 1): [fixed] Same as B1.
Reviewer A (round 1): resolved — Same as B1.
Reviewer B (round 1): resolved — Same as B1.
Reviewer C (round 1): resolved — Same as B1.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean
Problem: The headline theorems actHyp_occ and run_bound_occ, and lo_occ_all and learner_sl, are never instantiated. The tests cover only htrue_sl (htrue_past_T) and slT. I checked in a scratch file that actHyp_occ instantiates on parL with every non-event hypothesis discharged (good events as hypotheses, as in P0226's Tests), so its hypotheses are satisfiable. Adding that instance, and ideally one for run_bound_occ, would document non-vacuity, in particular of the new occupancy-width hypotheses hx0/hx/hΘ/hρ. This is about test coverage only.
Author (round 1): [fixed] Added the instance you suggested: actHyp_occ on parL with every non-event hypothesis discharged and the good events as hypotheses. run_bound_occ is not instantiated; this is disclosed in Limitations.
Reviewer A (round 1): resolved — The suggested parL instance of actHyp_occ is now in Tests.lean and builds.
Reviewer B (round 1): resolved — The suggested actHyp_occ instance on parL was added (non-event hypotheses discharged, good events as hypotheses). run_bound_occ not instantiated, disclosed.
Reviewer C (round 1): resolved — The instance I suggested (actHyp_occ on parL) is now in Tests.lean and builds. run_bound_occ's non-instantiation is disclosed; its extra hypotheses are P0186's shape conditions and P0218's events, which are instantiated in those PRs.

### Issue C2 (reviewer C, severity minor)
Location: ActOcc.lean / Pool.P0235.run_bound_occ (docstring)
Problem: The docstring says 'on the good events of `actHyp_alg`' (P0226's lemma), but the theorem builds on this PR's actHyp_occ: the slot width is Wocc, not the rate-floor width, and the htrue event is P0227's hA with Ψ = Lt/κ. It should cite actHyp_occ. The docstring also does not say that the left-hand side subtracts the slack slT, a per-round term that must be bounded separately (P0227's slack_le). This is wording only.
Author (round 1): [fixed] The docstring now cites actHyp_occ (Wocc, P0227's hA with Psi = Lt/kappa) and says the left side subtracts slT, which has to be bounded separately (P0227's slack_le).
Reviewer A (round 1): resolved — The docstring now cites actHyp_occ (Wocc, P0227's hA with Ψ = Lt/κ) and states that slT is subtracted on the left and must be bounded separately.
Reviewer B (round 1): resolved — The docstring now cites actHyp_occ (Wocc, P0227's hA with Ψ = Lt/κ) and states that the left side subtracts slT, to be bounded separately via P0227's slack_le. Verified in the current file.
Reviewer C (round 1): resolved — The docstring now cites actHyp_occ (Wocc, Ψ = Lt/κ) and states the slT subtraction (verified).

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean
Problem: (From step 1, now disclosed in the Limitations.) actHyp_occ, run_bound_occ, lo_occ_all and learner_sl are never instantiated. In a scratch file I checked that actHyp_occ instantiates on P0203's parL with all non-event hypotheses discharged (good events as hypotheses), as P0226's Tests does for actHyp_alg. Adding that example would document that the occupancy hypotheses are satisfiable. Coverage only.
Author (round 1): [fixed] Same as C1.
Reviewer A (round 1): resolved — Same as C1.
Reviewer B (round 1): resolved — Same as C1.
Reviewer C (round 1): resolved — Same as C1.

### Issue C4 (reviewer C, severity minor)
Location: ActOcc.lean / Pool.P0235.run_bound_occ docstring
Problem: (From step 1.) The docstring says 'on the good events of `actHyp_alg`', but the theorem uses this PR's actHyp_occ (slot width Wocc, P0227's hA event with Ψ = Lt/κ). It should cite actHyp_occ. Wording only.
Author (round 1): [fixed] Same as C2.
Reviewer A (round 1): resolved — Same as C2.
Reviewer B (round 1): resolved — Same as C2.
Reviewer C (round 1): resolved — Same as C2.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean re-derives P0226's ActHyp and per-run walk bound with P0222's thread-aware width Wocc in both slot tails and P0227's deterministic htrue constant, moving the positive part of P0227's slack into A and V. Statements match the description, the run_bound_occ docstring now lists every undischarged hypothesis and states the slT subtraction, and actHyp_occ is instantiated on parL with all non-event hypotheses discharged. No defect remains; all issues were coverage or wording points and are fixed or disclosed.
- Reviewer B: accept — The Lean correctly re-derives P0186's ActHyp and per-run walk bound for P0194's process with P0212's ALG. Both slot tails use P0222's thread-aware width Wocc, htrue holds with P0227's deterministic constant Lt/κ, and the slack is moved into A and V. Every field extends correctly past the horizon by truncation. All issues were minor and are fixed: actHyp_occ is instantiated on parL with all non-event hypotheses discharged, and the run_bound_occ docstring now cites actHyp_occ, lists the undischarged hypotheses and states the slT subtraction. No defect remains.
- Reviewer C: accept — The Lean correctly re-derives P0186's ActHyp and per-run walk bound for P0194's process with P0212's ALG, using P0222's thread-aware width Wocc in both slot tails and P0227's deterministic Ψ = Lt/κ, with the slack moved soundly into A and V and truncated past T. All issues were minor coverage or wording points and are fixed: actHyp_occ is now instantiated on parL with every non-event hypothesis discharged, and the run_bound_occ docstring cites actHyp_occ, lists every undischarged hypothesis and states the slT subtraction. No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands