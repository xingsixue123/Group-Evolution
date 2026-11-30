type: lemma
title: F6 glue (P0262's endgame, bad events): P0246's bad term badTermP for the FINITE-TWIN machine with the self-rounding ALG's budgets (P0243's vOK, ρOK, rOK, δ = ε, c = 0) is ≤ 2·P(¬fits) + |ι|·2(T+1)²e^{−Ls} + 2(T+1)²e^{−Ls} + (|ι|+2)(T+1)²e^{−Lc} (badTermP_twin_le, via P0253), and its array average for P0245's machine mTwin is ≤ 2·(T·D·δs + T·D·(Lf+1)·K·delta) + the same tails (exp_badTermP_twin, via P0251)
tags: assembly, finite-state, probing, upper-bound
depends: P0246, P0253, P0251, P0245, P0236, P0243

**Limitations first.**
- **Bad term only.** This PR bounds the bad term `badTermP`. P0246's good term `goodTermP` (or P0256/P0263's split
  version) and ALG's term `algT` (P0266/P0268) are not bounded here.
- **Inherits P0251's hypotheses.**
  - The layout must be the entry-order layout.
  - P0185's slot condition `hsl` applies: EVERY thread block holds P0109's bound on ALL members, so the total slot
    count is about `D` times the member bound.
  - The merge/sampling conditions apply.
- **Inherits P0253's capacity condition** `Σ_j sl_j + 1 ≤ S`. For `mTwin` (`S = Ns + 1`) this is `Σ_j sl_j ≤ Ns`.
- The fit failure is counted twice: once in `badTermP` itself, and once through P0253's transfer of `AlgOK` from the
  self-rounding ALG to the twin, which holds only on fitting paths.
- No parameter choice. Whether the tails are small (`Ls, Lc ≈ log` of the counts) is part of P0262's F7.

**Why.** P0262 (endgame plan) lists F6 (bad events) glue as open and unclaimed. P0246's machine bound has the term
`(X₁ + κ)·T·E_arr[badTermP]`, where `badTermP = P(¬fits) + |ι|·2(T+1)²e^{−L} + 2(T+1)²e^{−L} + P(¬AlgOK)`. For the
twin machine of P0245, two pieces bound the parts:
- `P(¬AlgOK)` with the self-rounding ALG's budgets: P0253's `prob_not_algOK_twin_alg`;
- the fit failure averaged over the arrays: P0251's `sum_notFits_le`.

This PR puts them together in the exact form of P0246's `badTermP`, for `m.P = withTwin …`.

**Proved (`Pool/P0277/Bad.lean`).**
- `notFits_twin_eq`: the fit-failure weight on the twin's coin paths equals the self-rounding ALG's. It uses
  P0253's `pw_twin` and `sp_twin`.
- **`badTermP_twin_le`**: for `TW = withTwin P η ε L N G γ wE S KM` and any sampling/filter bits,
  `badTermP TW … (vOK) ρOK 0 (rOK) ≤ 2·P(¬fits) + |ι|·2(T+1)²e^{−Ls} + 2(T+1)²e^{−Ls} + (|ι|+2)(T+1)²e^{−Lc}`.
- **`exp_badTermP_twin`**: for P0245's `mTwin M0 η ε L N G γ wE KM`, with the budgets read with each array's bits
  (`ωsC arr`, `φC arr`) and P0251's hypotheses on `mTwin`:
  `Σ_arr wtv·badTermP ≤ 2·(T·D·δs + T·D·(Lf+1)·K·delta) + |ι|·2(T+1)²e^{−Ls} + 2(T+1)²e^{−Ls} + (|ι|+2)(T+1)²e^{−Lc}`.

**Tests (`Pool/P0277/Tests.lean`).**
- An `example` instantiating `badTermP_twin_le` on P0215's `parL` with the twin (`S = KM = T = 2`). Every
  hypothesis is discharged, which shows joint satisfiability.
- An `example` of `notFits_twin_eq` on the same instance.
- An `example` instantiating **`exp_badTermP_twin`** on P0221's `mB` (`parBig`: one thread of 53 slots at rate
  1/106, `Ns = 53`, so `Σ_j sl_j = 53 ≤ Ns`, `ps = 1`, `q = 0`). The twin has `η = 1`, `ε = 1/2`, `L = 1`, `N = 2`,
  `G = γ = 1`, `wE = 1/4`, `KM = T = 2`, `κ = 1/2`, `Ls = Lc = 5`. The remaining choices are P0251's own for
  `sum_notFits_le`: `xmin = 1/106`, `M00 = S' = 16`, `kk = 0`, `s0 = 2`, `δs = 0`. Every hypothesis is discharged:
  P0253's and P0251's together, the entry-order layout, and the twin's `IsLaw` (`Pool.P0277.Tests.isLaw_twin_mB`,
  which is `parBig_isLaw` because `withTwin` changes only ALG's fields). This is joint satisfiability only.
- No test shows that either bound is informative. At these small horizons the right-hand sides exceed the trivial
  bound 1. Whether the tails are small is a parameter question (P0262's F7).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
