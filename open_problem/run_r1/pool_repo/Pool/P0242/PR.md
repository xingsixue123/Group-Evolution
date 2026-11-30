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
