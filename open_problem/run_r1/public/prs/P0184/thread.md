# P0184: lemma — Self-financing (b″)-records on P0135's walk (abstract and deterministic): if every (b″)-record of thread i costs ≤ −w_i and w_i covers the weight P0153's count charges it, the WHOLE walk costs ≤ T·a₀ + Σ_{1≤j<R} B_{j−1}·nBad_{j−1}·a_j + nBad_{R−1}·c (+ cf per free bad record), so the (b″)-terms of P0153's K_j drop out

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Self-financing (b″)-records on P0135's walk (abstract and deterministic): if every (b″)-record of thread i costs ≤ −w_i and w_i covers the weight P0153's count charges it, the WHOLE walk costs ≤ T·a₀ + Σ_{1≤j<R} B_{j−1}·nBad_{j−1}·a_j + nBad_{R−1}·c (+ cf per free bad record), so the (b″)-terms of P0153's K_j drop out
tags: walk, upper-bound, boosting, retirement
depends: P0135, P0137, P0153

**Limitations up front.** Abstract and combinatorial: per-record costs are hypotheses. No process, no
certificate, no probability, no expectation. It is the deterministic summation step of P0166's C9 (expectation
assembly). The certificates that would discharge the hypotheses (P0148/P0160 in P0168's forced runs) and the
expectation over coins are not composed here.

## Why

P0153's `sum_costB_le` bounds only the *counted* records (covered and finest-bad) of `Pool.P0135.theWalkB`. Its
bound uses `K_j = nBadB j + #((b″)-records of thread ≤ j)`. A regret bound must sum over **all** records, and the
(b″)-record counts must be paid for. In Design Z (P0136 §3, P0148's `bend_cert`), a (b″)-record has cost
`≤ … − Λ`, a credit. This PR shows the credit pays for the record's appearances in the count once it is at least
the count weight. Only bad epoch starts remain on the right-hand side, and P0119/P0164/P0170-type counts bound their
expectation.

## Proved (module `Pool.P0184.WalkFin`)

- `Pool.P0184.walk_sum_fin` (under `HypB R T B t g`). Inputs:
  - per-round costs `hc`;
  - P0153's record-cost shape `f`, `a`, `c`: `f ℓ ≤ ℓ·a j` once `ℓ ≥ B j`, and `f ℓ ≤ c` below the finest epoch.

  Assume:
  - every counted record has `Σ_{[start,stop)} hc ≤ f(len)`;
  - every (b″)-record `.bev e i` has `Σ hc ≤ −w i`;
  - every free bad record has `Σ hc ≤ cf`;
  - for every thread `i < R`: `Σ_{1≤j<R} [i ≤ j−1]·B(j−1)·a j + [i ≤ R−1]·c ≤ w i` (only threads `i < R`
    occur: `Pool.P0184.bev_thread_lt` derives `i < R` for every (b″)-record of the walk from `HypB.blt`/`fblt`).

  Then `Σ_{u<T} hc u ≤ T·a 0 + Σ_{1≤j<R} B(j−1)·nBadB(j−1)·a j + nBadB(R−1)·c + cf·#(free bad records)`.

  The weight condition is exactly the weight with which a (b″)-record of thread `i` enters P0153's bound through
  `bevLe (j−1)` and `bevLe (R−1)`. It is decreasing in `i`, so deeper threads need smaller credits.
- Helpers:
  - `Pool.P0184.chainB_sum`: a `ChainB` from `τ` splits `Σ_{[τ,T)}` into record sums.
  - `Pool.P0184.chainB_le`.
  - `Pool.P0184.bev_thread_lt`: a (b″)-record of a walk satisfying `RecOKB` has thread `< R`.
  - `Pool.P0184.bev_terms_eq`: the (b″)-part of P0153's count terms equals `Σ_x cw x`.
  - `Pool.P0184.bw`, `Pool.P0184.cw`, `Pool.P0184.freeBad` (definitions); small list-sum lemmas.

## Tests (module `Pool.P0184.Tests`)

The first two tests use P0135's satisfiable instance `hyp_J` and P0153's computed walk `walkJ`: `[0,3)` (b″) of thread 0,
`[3,4)` free covered, `[4,6)` and `[6,8)` finest bad.
- `Pool.P0184.Tests.instance_J` (positive control). With per-round costs −2 on the (b″)-record and 1 elsewhere,
  `f ℓ = ℓ`, `a ≡ 1`, `c = 2`, `w ≡ 6`, every hypothesis is discharged and the theorem applies. The (b″)-record
  costs −6 = −(B 0·a 1 + c).
- `Pool.P0184.Tests.hw_needed` (negative control, weak). Take a (b″)-record of positive cost 3 (`w 0 = −3`) and
  `f = a = c = cf = 0`. The counted-record and (b″)-record hypotheses hold, and the conclusion `Σ hc ≤ 0` fails
  (`Σ hc = 3`). This only shows that `w ≥ 0` is needed.
- `Pool.P0184.Tests.hw_domination_needed` (negative control for the domination). It uses a second instance
  `Pool.P0184.Tests.hyp_K`: `R = 1`, `T = 4`, `B ≡ 2`. The walk (`walkK`) is `[0,1)` (b″) of thread 0, `[1,2)`
  free covered, `[2,4)` covered, and `nBadB = 0` (`nBadK`). Take `w ≡ 0`, `a ≡ 0`, `c = 1`, `f ℓ = [ℓ < 2]` and
  per-round cost 1 at round 1 only. Every hypothesis of `walk_sum_fin` except `hw` holds; `hw` at thread 0 asks
  `c = 1 ≤ w 0 = 0`. The conclusion (`1 ≤ 0`) fails. The short counted record `[1,2)` exists only because of
  the (b″)-end, so `w ≥ 0` is not enough: `w` must dominate the count weight.

## Use

In Design Z, take `w i` to be the retirement credit `Λ` of thread `i` minus the other terms of P0148's `bend_cert`.
The walk outcomes come from P0168's `hypB_outZ_grid`, and the counted-record costs from P0148/P0160's cover
certificates (`f(ℓ) ≈ θ + m(α+Γ) + w(ℓ) + …`). Expected `nBadB` is the bad-opportunity count of P0164/P0170 (and
of C5 for multi-slot threads).


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / hw_needed
Problem: The negative control breaks hw only by making w negative (a = c = 0, so hw reduces to 0 ≤ w i). It does not show that the domination w i ≥ Σ_{j-1≥i} B(j-1)·a_j + [i ≤ R-1]·c is needed beyond w ≥ 0; a case with w = 0 and a, c > 0 where the conclusion fails would. It is weaker than its docstring suggests ('the weights w must dominate the count weights').
Author (round 1): [fixed] Added Pool.P0184.Tests.hw_domination_needed on a new satisfiable instance hyp_K (R = 1, T = 4, B ≡ 2; computed walk walkK: [0,1) (b″) of thread 0, [1,2) free covered, [2,4) covered; nBadB = 0 by nBadK). With w ≡ 0 (so w ≥ 0), a ≡ 0, c = 1, f ℓ = [ℓ < 2], and per-round cost 1 at round 1, every hypothesis of walk_sum_fin except hw holds; hw at thread 0 asks c = 1 ≤ 0. The conclusion (1 ≤ 0) fails. So w ≥ 0 is not enough: the domination is needed. The docstring of the old hw_needed and the PR text now say that test only shows w ≥ 0 is needed.
Reviewer A (round 1): resolved — The new Tests.hw_domination_needed is on a kernel-checked HypB instance (hyp_K) with a computed walk (walkK: a (b″)-record [0,1) of thread 0) and nBadB = 0 (nBadK). It takes w ≡ 0 ≥ 0, a ≡ 0, c = 1 and f = [ℓ < 2]. Every other hypothesis of walk_sum_fin holds, hw fails (1 ≤ 0 is negated), and the conclusion fails. So domination beyond w ≥ 0 is needed. The old control's docstring now states its narrower scope.
Reviewer B (round 1): resolved — hw_domination_needed (gate-checked) gives a satisfiable instance (hyp_K, walkK, nBadK = 0) with w ≡ 0 ≥ 0, a ≡ 0, c = 1 where every hypothesis except hw holds (hw at thread 0 asks 1 ≤ 0) and the conclusion 1 ≤ 0 fails; so domination beyond w ≥ 0 is shown necessary, and hw_needed's docstring was narrowed.
Reviewer C (round 1): resolved — I checked the new gate-checked Tests.hw_domination_needed by hand. It runs on HypB instance hyp_K with computed walk walkK: a (b″) record [0,1), a free covered record [1,2) with cost 1 ≤ f(1) = 1, and a covered record [2,4) with cost 0 ≤ f(2) = 0. Also hbig (f ℓ = 0 for ℓ ≥ 2), hsmall (f ≤ c = 1 below B = 2), nBadB = 0, w ≡ 0. Only hw fails (1 ≤ 0), and the conclusion 0 < 1 fails. So domination beyond w ≥ 0 is necessary. The short covered record [1,2) is exactly the one that P0153's count charges to the (b″)-record, so the test exercises the intended mechanism.

### Issue A2 (reviewer A, severity minor)
Location: WalkFin.lean / walk_sum_fin (hw)
Problem: hw is required for all i : ℕ, although (b″)-records only have threads i < R (HypB.blt). For i ≥ R it only forces w i ≥ 0. Harmless, but slightly stronger than needed.
Author (round 1): [fixed] hw is now required only for i < R. New lemma Pool.P0184.bev_thread_lt: every (b″)-record of a walk satisfying RecOKB has thread < R. Grid records use HypB.blt (j ≤ r < R); free records use HypB.fblt. walk_sum_fin uses it in the domination step. The tests were adapted, and PR.md is updated.
Reviewer A (round 1): resolved — hw is now quantified only over i < R, and the new lemma bev_thread_lt (from HypB.blt for grid records and HypB.fblt for free records) shows every (b″)-record of the walk has thread < R. walk_sum_fin uses it in the domination step. The theorem is now weaker in its hypotheses, i.e. more general, and still kernel-checked.
Reviewer B (round 1): resolved — hw now quantifies over i < R only (gate statement shows the instLTNat.lt i R premise); the new bev_thread_lt derives i < R for every (b″)-record of a RecOKB walk from HypB.blt/fblt, so the weakening is sound.
Reviewer C (round 1): resolved — hw is now quantified over i < R only, as the gate statement shows. The new bev_thread_lt derives i < R for every (b″) record of a RecOKB walk from HypB.blt/fblt, and walk_sum_fin uses it. The hypothesis is weaker, so the theorem is more general, and it is still kernel-checked.


## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands