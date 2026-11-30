type: lemma
title: ALG's interval guarantees (P0228's AlgOK) and their budget carried to P0236's FINITE twin (the ALG of P0245's machine mTwin): on paths where every thread fits and Σ_j sl_j + 1 ≤ S, AlgOK of the twin ⇔ AlgOK of the self-rounding ALG (any budgets), so P(¬AlgOK_twin) ≤ P(¬AlgOK_selfround) + P(¬fits), and with P0243's budgets ≤ (|ι|+2)(T+1)²e^{−Lc} + P(¬fits); for every event GE ⊆ {every thread fits before T} and a ≤ b ≤ T (ALG's parameter G ≥ 1, κ ≥ 0), the budget's expectation E[[GE]·Σ_{[a,b)} vOK] ≤ (b−a)·Cb(Σ_j sl_j) read on the twin's coin paths
tags: finite-state, learner, probing, assembly, upper-bound
depends: P0236, P0243, P0228, P0223, P0245

**Limitations first.**
- Fixed sampling/filter bits, P0194's round coins (prefixes of length `T`), as in P0243. `T ≤ 2^L`, `T ≤ KM`,
  P0215's `0 < D`, `0 < Lv`, `lev + 1 < Lv`, and `Σ_j sl_j + 1 ≤ S`. For P0245's `mTwin` (`S = Ns + 1`) this is
  `Σ_j sl_j ≤ Ns`, P0217's capacity condition.
- The fit term `P(¬fits)` is left as a term. P0251 (in review) bounds the version inside P0246's `badTermP`.
- Not plugged into P0246's machine-level bound here. This PR gives the two inputs that bound needs for the twin:
  the `AlgOK` failure term and the budget expectation (which enters through P0247's `good_restD_win`).
- The informative regime needs `ε ≲ η/T` in `ρOK`'s `αT`, as in P0243.

**Why.** P0245 puts P0236's finite twin `withTwin` into P0201's machine and transfers the ALG term `algT` to the
self-rounding ALG `PG = withAlgG … ρ⋆`. The probing term's bound (P0228 → P0246) also needs ALG's interval guarantees
`AlgOK`, and P0243 proved those only for `PG`. They transfer to the twin on fitting paths:
- BASE's state, the pool, the active sets and the copies' losses do not depend on the ALG (P0236's `swapA` lemmas);
- ALG's policy losses agree before `T` when `|active| + 1 ≤ S` (P0236's `aPol_twin`), and `Fits` gives
  `|active| ≤ Σ_j sl_j` (P0223's `card_active_le`);
- the round-coin weights are the same (`wR_twin`).

**Proved (`Pool/P0253/Twin.lean`).** `TW = withTwin P η ε L N G γ wE S KM`, `QG = P0236.PG P η ε L N G γ wE`.
- `bPol_twin`, `wR_twin`, `pw_twin`, `active_twin`, `sp_twin`: BASE's policy loss, path weights, active sets and
  start pools coincide.
- `hfit_of_fits`: every thread fits and `Σ_j sl_j + 1 ≤ S` give P0236's `|active| + 1 ≤ S`.
- **`algOK_twin_iff`**: under P0236's fit hypothesis, `AlgOK TW … ω ↔ AlgOK QG … ω` for ANY budgets `v`, `ρ₀`, `c`,
  `r`.
- **`prob_not_algOK_twin`**: `Σ_ω pw · [¬AlgOK TW]` is at most the same sum for `QG` plus `Σ_ω pw · [¬fits]`. The
  budgets may be path-dependent; the statement is in `TW`'s types, as in P0246's `badTermP`.
- **`prob_not_algOK_twin_alg`**: with P0243's `vOK`, `ρOK`, `rOK` (`ρG = ρ⋆`, `δ = ε`), the bound is
  `(|ι|+2)(T+1)²e^{−Lc} + P(¬fits)`.
- **`budget_twin`**: for any event `GE` implying that every thread fits before `T` (`hGE`), `a ≤ b ≤ T`, ALG's
  parameter `1 ≤ G` and `κ ≥ 0`, `E_T[[G]·Σ_{[a,b)} vOK] ≤ (b−a)·Cb(Σ_j sl_j)`, summed with
  the twin's path weights (P0243's `budget_sum`).

**Tests (`Pool/P0253/Tests.lean`).**
- An `example` of `algOK_twin_iff` on P0215's `parL` with the twin at `T = 3` (`L = 2`, `S = 2`, `KM = 3`).
  Every hypothesis is discharged, including the fit, for every path and every budget.
- `hS_parL` (the capacity condition holds with `S = 2`) and `hS_fails_parL` (negative control: it fails with
  `S = 1`).
- Joint-satisfiability instances on `parL` (`η = 1`, `ε = 1/2`, `L = 1`, `N = 2`, `G = γ = 1`, `wE = 1/4`,
  `S = KM = T = 2`), with `Pool.P0253.Tests.isLaw_PG` (`IsLaw` of the self-rounding ALG, from P0203's
  `isLaw_parL`). Every hypothesis is discharged:
  - `prob_not_algOK_twin` (any budgets);
  - `prob_not_algOK_twin_alg` (P0243's budgets, `κ = 1/2`, `Lc = 5`), including `0 < N` and `P.wE = wE`;
  - `budget_twin`, with `GE` = "every thread fits before `T`" (the largest event `hGE` allows) on `[0, 2)`;
  - `hfit_of_fits` with `S = 2`.

  These are instantiation checks only; they do not compute the probabilities.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
