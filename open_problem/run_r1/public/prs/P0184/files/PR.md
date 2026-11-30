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
