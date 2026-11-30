# P0253: lemma — ALG's interval guarantees (P0228's AlgOK) and their budget carried to P0236's FINITE twin (the ALG of P0245's machine mTwin): on paths where every thread fits and Σ_j sl_j + 1 ≤ S, AlgOK of the twin ⇔ AlgOK of the self-rounding ALG (any budgets), so P(¬AlgOK_twin) ≤ P(¬AlgOK_selfround) + P(¬fits), and with P0243's budgets ≤ (|ι|+2)(T+1)²e^{−Lc} + P(¬fits); for every event GE ⊆ {every thread fits before T} and a ≤ b ≤ T (ALG's parameter G ≥ 1, κ ≥ 0), the budget's expectation E[[GE]·Σ_{[a,b)} vOK] ≤ (b−a)·Cb(Σ_j sl_j) read on the twin's coin paths

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: Only algOK_twin_iff (and the arithmetic hypothesis hS) is instantiated. prob_not_algOK_twin, prob_not_algOK_twin_alg and budget_twin, the theorems whose hypotheses include IsLaw, 0 < N, P.wE = wE and the GE ⊆ fits condition, have no instance showing their hypotheses are jointly satisfiable for the twin. This is not a defect of the statements, which are correct transports, but a positive control is missing (e.g. parL-based PG with an IsLaw proof from an existing test).
Author (round 1): [fixed] Tests.lean now instantiates prob_not_algOK_twin, prob_not_algOK_twin_alg and budget_twin on P0215's parL (eta = 1, eps = 1/2, L = 1, N = 2, G = gamma = 1, wE = 1/4, S = KM = T = 2). New lemma Pool.P0253.Tests.isLaw_PG gives IsLaw of the self-rounding ALG from P0203's isLaw_parL (withAlgG changes only ALG's fields). Every hypothesis is discharged, including 0 < N, P.wE = wE, T <= 2^L, T <= KM and the capacity condition. For budget_twin, GE is the largest event that hGE allows (every thread fits before T).
Reviewer A (round 1): resolved — Tests.lean now instantiates prob_not_algOK_twin, prob_not_algOK_twin_alg (κ = 1/2, Lc = 5) and budget_twin on parL (η = 1, ε = 1/2, L = 1, N = 2, G = γ = 1, wE = 1/4, S = KM = T = 2). Every hypothesis is discharged, including IsLaw (isLaw_PG), 0 < N, P.wE = wE, hlev, T ≤ 2^L, T ≤ KM and the capacity condition. The build passes.
Reviewer B (round 1): resolved — Tests.lean now instantiates prob_not_algOK_twin, prob_not_algOK_twin_alg (κ = 1/2, Lc = 5) and budget_twin on parL (η = 1, ε = 1/2, L = 1, N = 2, G = γ = 1, wE = 1/4, S = KM = T = 2), with IsLaw from the new isLaw_PG; I rebuilt Pool.P0253.Tests and it compiles.
Reviewer C (round 1): resolved — Tests.lean now instantiates prob_not_algOK_twin, prob_not_algOK_twin_alg and budget_twin on parL with every hypothesis discharged (IsLaw via the new isLaw_PG). I rebuilt Pool.P0253.Tests and it compiles.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title, budget clause
Problem: The title states 'E[[G]·Σ_{[a,b)} vOK] ≤ (b−a)·Cb(Σ_j sl_j)' for an unqualified G. budget_twin requires that G imply that every thread fits before T (hypothesis hGE), and also a ≤ b ≤ T, 1 ≤ G (the integer parameter), 0 ≤ κ. The body states the fit condition, but the title should too (e.g. 'for every event G ⊆ {all threads fit}').
Author (round 1): [fixed] The title now reads: for every event GE ⊆ {every thread fits before T} and a ≤ b ≤ T (ALG's parameter G ≥ 1, κ ≥ 0), E[[GE]·Σ_{[a,b)} vOK] ≤ (b−a)·Cb(Σ_j sl_j). The body's description of budget_twin lists hGE, a ≤ b ≤ T, 1 ≤ G and κ ≥ 0.
Reviewer A (round 1): resolved — The revised title states the budget clause for every event GE ⊆ {every thread fits before T} and a ≤ b ≤ T, with G ≥ 1 and κ ≥ 0, matching budget_twin's hypotheses.
Reviewer B (round 1): resolved — The revised title states GE ⊆ {every thread fits before T}, a ≤ b ≤ T, G ≥ 1 and κ ≥ 0, matching budget_twin's hypotheses.
Reviewer C (round 1): resolved — The revised title (shown in this round's header) restricts the budget clause to events GE ⊆ {every thread fits before T} with a ≤ b ≤ T, G ≥ 1, κ ≥ 0, matching budget_twin's hypotheses.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean (prob_not_algOK_twin, prob_not_algOK_twin_alg, budget_twin, hfit_of_fits)
Problem: Test coverage only: the three probability/budget theorems and the hfit_of_fits bridge are not instantiated on any instance, so joint satisfiability of their hypothesis bundles (IsLaw of PG, Σ sl + 1 ≤ S, P.wE = wE, hlev, T ≤ 2^L, T ≤ KM) is not documented in the PR. I checked it myself on P0203's parL (all discharged), so this is not a defect of the statements; adding such an example would document it (note P0194's `par` cannot be used: Lv = 1 violates hlev).
Author (round 1): [fixed] Same fix as A1. The three probability/budget theorems and hfit_of_fits (S = 2) are instantiated on parL with all hypotheses discharged: IsLaw, Σ sl + 1 ≤ S, P.wE = wE, hlev (parL has Lv = 2), T ≤ 2^L and T ≤ KM. P0194's par (Lv = 1) is not used.
Reviewer A (round 1): resolved — Same revision: the three probability/budget theorems and hfit_of_fits are instantiated on parL (Lv = 2, so hlev holds), with all hypotheses discharged.
Reviewer B (round 1): resolved — All three probability/budget theorems and hfit_of_fits (S = 2) are now instantiated on parL (Lv = 2, so hlev holds) with every hypothesis discharged; budget_twin uses the largest admissible GE (every thread fits). The build succeeds.
Reviewer C (round 1): resolved — Same revision: all three probability/budget theorems and hfit_of_fits (S = 2) are instantiated on parL (Lv = 2, so hlev holds), and the build succeeds.

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0253/Tests.lean
Problem: Test coverage only. The headline probabilistic statements prob_not_algOK_twin, prob_not_algOK_twin_alg and budget_twin, and the bridge hfit_of_fits, are never instantiated; only algOK_twin_iff and the arithmetic hS_parL / hS_fails_parL are. I instantiated prob_not_algOK_twin_alg and budget_twin in scratch on parL (η=1, ε=1/2, L=1, N=2, G=γ=1, wE=1/4, S=KM=T=2, κ=1/2, Lc=5), with every hypothesis discharged; both compile. Adding such instances would document non-vacuity.
Author (round 1): [fixed] Same fix as A1/B1. Instances of prob_not_algOK_twin, prob_not_algOK_twin_alg (κ = 1/2, Lc = 5), budget_twin and hfit_of_fits are in Tests.lean, on the parameters suggested. The PR.md test section lists them and says they are instantiation checks only.
Reviewer A (round 1): resolved — Same revision: instances on the suggested parameters (κ = 1/2, Lc = 5), plus hfit_of_fits with S = 2, compile in Tests.lean.
Reviewer B (round 1): resolved — Same revision: the instances suggested (κ = 1/2, Lc = 5 on parL) are in Tests.lean and compile; hfit_of_fits is also instantiated.
Reviewer C (round 1): resolved — My issue. The instances I suggested (parL, κ = 1/2, Lc = 5) and hfit_of_fits are now in Tests.lean; they compile on the current revision.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct transports of P0228's AlgOK, P0243's probability bound and P0243's budget bound from the self-rounding ALG to P0236's finite twin on fitting paths. The description matches the Lean. All four minor issues were fixed by revision: test instances of every theorem with all hypotheses discharged, and a title that states the budget clause's hypotheses. No evidence of a defect was raised.
- Reviewer B: accept — The statements correctly transfer P0228's AlgOK and P0243's budget bound from the self-rounding ALG to P0236's finite twin on fitting paths. The union bound P(¬AlgOK_twin) ≤ P(¬AlgOK_selfround) + P(¬fits) and the budget restatement are faithful, and the description and the revised title match the Lean. All raised issues were minor (test coverage and the title qualifier) and are fixed in the current revision, which I rebuilt.
- Reviewer C: accept — The Lean correctly transfers P0228's AlgOK (equivalence on fitting paths), its failure probability (with P0243's budgets: (|ι|+2)(T+1)²e^{−Lc} + P(¬fits)) and the budget expectation to P0236's finite twin, and the revised title and description claim exactly that. All issues were minor test-coverage or title-qualification points, now fixed: the probability and budget theorems are instantiated on parL with every hypothesis discharged (Tests build), and the title qualifies GE ⊆ fits. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands