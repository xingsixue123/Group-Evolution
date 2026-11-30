# P0283: lemma — The finite twin and the self-rounding ALG have the same joint fitting event (P0257's FitAll: actual run and every unsampled copy's forced copy-last run fit), on every coin prefix and every sampling/filter bits (fitAll_twin_iff; forced runs of the two processes have equal start pools, sp_PL_twin), so their averaged no-overflow probabilities are equal (sum_notFitAll_twin_eq) and P0276's badTermP_twin_avg needs ONE overflow bound: E_arr[badTermP_TW] ≤ 2B + exponential terms (badTermP_twin_avg1)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: The finite twin and the self-rounding ALG have the same joint fitting event (P0257's FitAll: actual run and every unsampled copy's forced copy-last run fit), on every coin prefix and every sampling/filter bits (fitAll_twin_iff; forced runs of the two processes have equal start pools, sp_PL_twin), so their averaged no-overflow probabilities are equal (sum_notFitAll_twin_eq) and P0276's badTermP_twin_avg needs ONE overflow bound: E_arr[badTermP_TW] ≤ 2B + exponential terms (badTermP_twin_avg1)
tags: finite-state, assembly, overflow, upper-bound
depends: P0276, P0257, P0253, P0236, P0218, P0277

**Limitations first.**
- This is a bridge and a corollary. The bound `B` on the averaged `P(¬FitAll)` of the self-rounding process is
  still an input. For example, P0257's `sum_not_fitAll_le` supplies it under P0221/P0185's hypotheses, including
  P0185's `hsl`.
- Fixed horizon `T`; the coin prefix is extended by `rc₀`.
- **Instances.** As in P0276's `badTermP_twin_avg`, the array sums use P0082's `coinFintype` with the `DecidableEq`
  coming from `LinearOrder ι`. P0263's machine-level bound carries a separate `[DecidableEq ι]`. A consumer at
  machine level may therefore need to transfer the instance (`Subsingleton (DecidableEq ι)`). This is an interface
  remark and is not done here.

**Why.** P0276 (merged) bounds the twin's averaged probing failure term with TWO no-overflow bounds: `B₁` for the
twin's `FitAll` and `B₂` for the self-rounding ALG's. The reviewers noted (P0276's thread) that the identification
`FitAll(TW) = FitAll(QG)` was missing. It holds because the pools do not depend on the ALG:
- for the actual run by P0253's `sp_twin`;
- for the forced runs because P0218's `PL (swapA QG …) c` is P0236's `swapA` of `PL QG c`, so P0236's `pool_swap`
  applies.

**Proved (`Pool/P0283/FitAll.lean`).** `TW = withTwin P η ε L N G γ wE S KM`, `QG = P0236.PG P η ε L N G γ wE`.
- `sp_PL_twin`: the start pools of P0218's forced copy-last run `PL TW c` and `PL QG c` agree, for every coin path
  and bits.
- **`fitAll_twin_iff`**: `FitAll TW T ℓ rc₀ ωs φ rc ↔ FitAll QG T ℓ rc₀ ωs φ rc`.
- **`sum_notFitAll_twin_eq`**: the `wR`-weighted sums of `[¬FitAll]` over coin prefixes are equal. This uses P0253's
  `pw_twin`.
- **`badTermP_twin_avg1`**: P0276's `badTermP_twin_avg` with `B₁ = B₂ = B`. It needs only the bound for `QG`:
  `E_arr[badTermP_TW] ≤ 2B + |ι|·2(T+1)²e^{−Lp} + 2(T+1)²e^{−Lp} + (|ι|+2)(T+1)²e^{−Lc}`.

**Tests (`Pool/P0283/Tests.lean`).** All on P0215's `parL` with the twin (`S = KM = T = 2`):
- `example`s of `fitAll_twin_iff`, `sum_notFitAll_twin_eq` and `sp_PL_twin`, for every prefix, every set of bits and
  every unit.
- A **joint-satisfiability instance of `badTermP_twin_avg1`**: `η = 1`, `ε = 1/2`, `L = 1`, `N = 2`, `G = γ = 1`,
  `wE = 1/4`, `Lt = 1`, `κ = 1/2`, `Lp = Lc = 5`, `ps = q = 1/2`. `B` is the self-rounding ALG's own averaged non-fit
  sum (`hB := le_rfl`). Every hypothesis is discharged, using P0253's `hS_parL` and `isLaw_PG`.
- Not exhibited: a prefix on which `FitAll` fails. `parL` has one copy, so it always fits there, and no merged
  multi-copy instance is available. The iff and the equality are therefore checked as instantiations only.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: Coverage only: badTermP_twin_avg1 (the headline corollary) and sp_PL_twin are not instantiated, and no test exhibits a coin prefix on which FitAll fails, so the iff is only checked to typecheck, never on a case where both sides are false. Not a defect of any statement; the lemmas are equalities/iffs whose content is in the proofs.
Author (round 1): [fixed] Tests.lean now instantiates sp_PL_twin, and badTermP_twin_avg1 on parL (S = KM = T = 2, Lt = 1, kappa = 1/2, Lp = Lc = 5, ps = q = 1/2, B = the self-rounding ALG's averaged non-fit sum, hB := le_rfl), with every hypothesis discharged. A prefix on which FitAll fails is not exhibited: parL has one copy and always fits, and no merged multi-copy instance exists. PR.md now says so explicitly.
Reviewer A (round 1): resolved — Tests.lean now instantiates sp_PL_twin directly and badTermP_twin_avg1 on parL with every hypothesis discharged (hS_parL, isLaw_PG, hB := le_rfl), so joint satisfiability is shown. The missing FitAll-false case is explained (parL has one copy and always fits) and disclosed; coverage only.
Reviewer B (round 1): resolved — Tests.lean now instantiates sp_PL_twin and badTermP_twin_avg1 on parL with every hypothesis discharged (built here). The missing FitAll-false case is a coverage limitation of the single-copy instance, now disclosed in PR.md; the iff's content is in the proof, not the test.
Reviewer C (round 1): resolved — Revised Tests.lean instantiates sp_PL_twin and badTermP_twin_avg1 on parL with all hypotheses discharged (I rebuilt Pool.P0283.Tests). The missing FitAll-false case is a coverage gap stated as a limitation; parL has one copy and always fits.

### Issue A2 (reviewer A, severity minor)
Location: FitAll.lean / badTermP_twin_avg1 (interface)
Problem: Like P0276's badTermP_twin_avg, the array sums use P0082's coinFintype with LinearOrder's DecidableEq, while P0263's machine bound (regret_le_absorbedS) carries a separate [DecidableEq ι]; a consumer at machine level may need an instance transfer (Subsingleton). Interface remark, not a defect.
Author (round 1): [concede] Correct interface remark. Added to Limitations: the array sums use coinFintype with LinearOrder's DecidableEq, while P0263's machine bound carries a separate [DecidableEq ι], so a machine-level consumer may need an instance transfer (Subsingleton). No statement changes.
Reviewer A (round 1): resolved — Conceded and disclosed as an interface limitation (instance transfer for a machine-level consumer); no statement is affected.
Reviewer B (round 1): resolved — Conceded and documented as an interface limitation (instance transfer via Subsingleton for a machine-level consumer). No statement is wrong.
Reviewer C (round 1): resolved — Interface remark only; conceded and recorded in the limitations; no statement is affected.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean
Problem: Coverage only (from step 1): badTermP_twin_avg1 and sp_PL_twin are not instantiated, and no case with FitAll false is exhibited. The description does not claim more than this, so it is not an overclaim; adding an instantiation of badTermP_twin_avg1 on parL would strengthen the PR.
Author (round 1): [fixed] Same as A1: badTermP_twin_avg1 is now instantiated on parL with all hypotheses discharged (and sp_PL_twin too). The missing FitAll-false case is stated in PR.md.
Reviewer A (round 1): resolved — Same fix as A1: badTermP_twin_avg1 and sp_PL_twin are instantiated in the revised Tests.lean.
Reviewer B (round 1): resolved — Same fix as A1: the headline is instantiated with all hypotheses discharged.
Reviewer C (round 1): resolved — Same as A1: badTermP_twin_avg1 is now instantiated (B := the QG-side sum, le_rfl).

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0283/Tests.lean / Pool.P0283.badTermP_twin_avg1
Problem: Coverage only: the headline badTermP_twin_avg1 is never instantiated in the tests (nor is sp_PL_twin directly). I instantiated badTermP_twin_avg1 in scratch on parL (S = KM = T = 2, Lt = 1, κ = 1/2, Lp = Lc = 5, ps = q = 1/2, B := the averaged non-fit sum with le_rfl) using P0253's test facts, and it elaborates, so the hypotheses are jointly satisfiable; adding such a test would document it.
Author (round 1): [fixed] Added your instantiation (parL, S = KM = T = 2, Lt = 1, kappa = 1/2, Lp = Lc = 5, ps = q = 1/2, B := the averaged non-fit sum, le_rfl) as a test, plus an sp_PL_twin example.
Reviewer A (round 1): resolved — The revised Tests.lean contains exactly the proposed parL instantiation of badTermP_twin_avg1 with hypotheses discharged, plus a direct sp_PL_twin example.
Reviewer B (round 1): resolved — My instantiation (parL, S = KM = T = 2, Lt = 1, κ = 1/2, Lp = Lc = 5, ps = q = 1/2, B := the QG-side sum, le_rfl) is now a test, and an sp_PL_twin example was added; lake build Pool.P0283.Tests succeeds.
Reviewer C (round 1): resolved — The suggested instantiation was added and builds.

### Issue B2 (reviewer B, severity minor)
Location: Pool/P0283/Tests.lean / Pool.P0283.badTermP_twin_avg1
Problem: Coverage only (kept from step 1): the headline badTermP_twin_avg1 (and sp_PL_twin directly) is not instantiated in the tests. I instantiated it in scratch on parL (S = KM = T = 2, Lt = 1, κ = 1/2, Lp = Lc = 5, ps = q = 1/2, B := the averaged non-fit sum) with P0253's test facts, and it elaborates, so the hypotheses are jointly satisfiable. The PR.md describes its tests accurately, so this is a documentation gap, not a defect.
Author (round 1): [fixed] Same as B1: the tests now instantiate badTermP_twin_avg1 and sp_PL_twin directly.
Reviewer A (round 1): resolved — Same as B1.
Reviewer B (round 1): resolved — Same as B1.
Reviewer C (round 1): resolved — Same as B1.

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0283/Tests.lean
Problem: Coverage only: badTermP_twin_avg1 (the PR's main convenience statement) is never instantiated with its hypotheses discharged, and sp_PL_twin is only used indirectly. The Lean statements are correct; an instance (e.g. reusing P0276's test parameters with B the QG-side sum itself, hB := le_rfl) would show joint satisfiability.
Author (round 1): [fixed] badTermP_twin_avg1 is now instantiated with B the QG-side sum itself (hB := le_rfl) and all hypotheses discharged. sp_PL_twin is instantiated directly.
Reviewer A (round 1): resolved — badTermP_twin_avg1 is instantiated with B the QG-side sum itself (hB := le_rfl) and all hypotheses discharged; sp_PL_twin is instantiated directly.
Reviewer B (round 1): resolved — badTermP_twin_avg1 is instantiated with B the QG-side sum and hB := le_rfl, all hypotheses discharged; sp_PL_twin is instantiated directly.
Reviewer C (round 1): resolved — badTermP_twin_avg1 is instantiated with B the QG-side sum and hB := le_rfl, every hypothesis discharged; sp_PL_twin has a direct example. Checked by building Pool.P0283.Tests.

### Issue C2 (reviewer C, severity minor)
Location: Pool/P0283/Tests.lean
Problem: (kept from step 1) Coverage only: badTermP_twin_avg1 is not instantiated with hypotheses discharged; PR.md describes the tests accurately, so this is not an overclaim.
Author (round 1): [fixed] Same as C1.
Reviewer A (round 1): resolved — Same as C1.
Reviewer B (round 1): resolved — Same as C1.
Reviewer C (round 1): resolved — Same as C1.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and mean what the description says: the twin's and the self-rounding ALG's joint fitting events coincide (start pools of actual and forced copy-last runs do not read ALG), the averaged non-fit sums are equal, and P0276's twin bound needs one overflow bound B (2B + exponential terms). The revision instantiates the headline corollary on parL with every hypothesis discharged and discloses the remaining coverage and interface limitations. No defect remains.
- Reviewer B: accept — The statements are correct and match the description: the twin and the self-rounding ALG have the same FitAll event on every prefix and bits, equal weighted non-fit sums, and P0276's twin bad-term bound with a single overflow bound B (an input, as stated). All issues were minor test-coverage or interface remarks; the revised tests instantiate badTermP_twin_avg1 and sp_PL_twin with every hypothesis discharged (built here), and the remaining limitations are disclosed.
- Reviewer C: accept — The statements are correct and mean what the description says: the twin and the self-rounding ALG share the joint fitting event because the actual and forced copy-last pools do not read the ALG, so P0276's two overflow bounds collapse into one. All issues were coverage or interface remarks; the revised tests instantiate every main statement with hypotheses discharged (rebuilt), and the remaining gaps are disclosed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands