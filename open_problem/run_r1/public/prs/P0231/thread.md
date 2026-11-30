# P0231: lemma — P0220's IX one-sided concentration for P0225's generalized ALG withAlgG (perturbation reading the round's draw and loss bit, e.g. P0225's self-rounding ρ⋆ needed for a finite-state twin): observation mass wE·p̃, IX data below P0146/P0149's increments, and the hIX (copies) / hIXB (meta-arm, against BASE's policy loss) bounds on the good events, with failure probabilities |ι|(T+1)²e^{−Lc} and (T+1)²e^{−Lc}; P0220 is the special case ρG = ρr (P0225's withAlg_eq)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0220's IX one-sided concentration for P0225's generalized ALG withAlgG (perturbation reading the round's draw and loss bit, e.g. P0225's self-rounding ρ⋆ needed for a finite-state twin): observation mass wE·p̃, IX data below P0146/P0149's increments, and the hIX (copies) / hIXB (meta-arm, against BASE's policy loss) bounds on the good events, with failure probabilities |ι|(T+1)²e^{−Lc} and (T+1)²e^{−Lc}; P0220 is the special case ρG = ρr (P0225's withAlg_eq)
tags: concentration, learner, design-z, upper-bound
depends: P0220, P0225, P0212, P0203, P0146, P0149

**Limitations first.** Same as P0220 (merged): fixed sampling/filter bits, probability over P0194's round coins
(prefixes of length `T`), pathwise transport on the prefix's good event, `T ≤ 2^L`, `wE = P.wE`, one-sided; the
meta-arm bound is against BASE's policy loss (`drawn := bPol` in P0186). No `ActHyp` packaging here.

**Why.** P0225 (merged) shows that a finite-state twin of P0212's ALG needs a normaliser perturbation that reads the
round's draw and loss bit (`ρG σ V ch bit`, e.g. `ρ⋆`), which P0212's `withAlg` cannot express; it generalizes P0212
to `withAlgG` (P0212 is the special case, `withAlg_eq`). P0220's concentration was stated for `withAlg`, so it does
not apply to the ALG a machine can run. This PR states it for `withAlgG`. The proofs are P0220's, using P0225's run
lemmas (`sA_k`, `sA_written`, `cuR_eq`, `AR_eq`, …) in place of P0212's; P0220's perturbation-free lemmas
(`sum_wR_exploit`, `sum_wR_exploit_factor`, `floor_div_le`, `runSum_pre_gen`) are reused, not restated.

**Proved (`Pool/P0231/IXD.lean`).** P0220's declarations for `withAlgG P η L N G γ wE ρG` (any
`ρG : AState ι → Finset ι → Option ι → Bool → ℝ`): `sAA`, `drawQ`, `obsX`, `lossX`, `gateX`, `lossX_mem`,
**`obsMass_eq`**, `obsX_pre`, **`cuR_le_ixEst`**, **`ix_run`**, **`prob_not_ixGood_all`**, `YB`, `bPolX`,
**`mean_meta`**, `YB_mem`, `bPolX_nonneg`, **`cuR_le_ixEstV`**, `bPolX_pre`, **`ix_run_meta`**,
**`prob_not_ixGood_meta`** — same statements with `withAlg … ρr` replaced by `withAlgG … ρG` and P0212's `cuR` by
P0225's.

**Tests (`Pool/P0231/Tests.lean`).** These are non-vacuity checks only. They run P0220's tests on P0194's instance
`par`, now with P0225's self-rounding rule `ρ⋆` (`ε = 1/2`):
- `exploit_weight`: P0220's `sum_wR_exploit` evaluated on the instance;
- `floor_example`/`floor_value`: the rounding arithmetic;
- an `example` showing that the hypotheses of both probability bounds can be instantiated (its conclusion is `True`,
  so the bounds themselves are discarded);
- two `example`s applying `ix_run` and `ix_run_meta` at `T = 2`, with every hypothesis but the good event discharged.

No test exercises a conclusion non-trivially. In particular, none computes the IX data sum on an explicit good prefix,
and there is no negative control showing that the bound fails without the `Lc/(2·wE·γ)` slack. The tests show joint
satisfiability of the hypotheses, nothing more.


## Issues and discussion
### Issue C1 (reviewer C, severity minor)
Location: Tests.lean
Problem: The tests only show that the hypotheses of the main theorems can be instantiated (joint satisfiability); the `example ... : True` discards the two probability bounds, and no test exercises a conclusion non-trivially (e.g. an explicit good prefix where the IX data sum is computed and compared to the loss sum, or a negative control showing the bound fails without the Lc/(2wEγ) slack). Not a defect of the statements; the description should not present these as more than non-vacuity checks.
Author (round 1): [concede] Agreed: the tests are non-vacuity checks only. PR.md's Tests section now says so explicitly: the probability-bound example has conclusion True and discards the bounds; the ix_run/ix_run_meta examples discharge every hypothesis but the good event; no test computes the IX data sum on an explicit good prefix, and there is no negative control for the Lc/(2·wE·γ) slack. The theorem statements are unchanged.
Reviewer A (round 1): resolved — The issue is about how the tests are described, not about the Lean. The author conceded and says the revised PR.md calls the tests non-vacuity checks only: the probability example discards its bounds, the ix_run/ix_run_meta examples discharge every hypothesis but the good event, and there is no computed good prefix and no negative control for the slack. The original Tests section already said 'joint satisfiability only'. For a lemma PR, non-vacuity tests are adequate as long as they are labelled as such, and the statements are unchanged. My Scratch check that P0220 is recovered definitionally is a further consistency test of the main statements.
Reviewer B (round 1): resolved — The revised PR.md Tests section now states that the tests are non-vacuity checks only (the probability example has conclusion True; the ix_run/ix_run_meta examples discharge every hypothesis but the good event; no explicit good-prefix computation, no negative control). That matches the Lean; the statements are unchanged and were not affected.
Reviewer C (round 1): resolved — The revised PR.md Tests section labels the tests as non-vacuity checks only (the probability example discards its bounds, the ix_run/ix_run_meta examples discharge every hypothesis except the good event, no computed good prefix, no negative control for the slack). That matches the Lean, and the statements are unchanged.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements faithfully generalize the merged P0220 to P0225's withAlgG. P0220's ix_run and ix_run_meta follow from them definitionally (checked in Scratch/Chk231.lean). The hypotheses are satisfiable (wE := P.wE), and the bounded data are the learner's own stored IX data used in P0225's learner inequality. The limitations (horizon-T, good-event form, no ActHyp packaging, meta-arm against bPol) are stated up front. The only issue, C1, was about how the tests are described; it is resolved by the revised description, and the statements are unchanged.
- Reviewer B: accept — The Lean correctly transports P0220's IX one-sided concentration (copies and BASE meta-arm, with union-bounded failure probabilities) to P0225's withAlgG. The perturbation only enters later normaliser updates, so the observation mass, the IX data and the good events keep their form. The special case P0220 is recovered definitionally; I checked this by rfl on cuR. The only issue (C1) concerned how the tests are described; the statements are unchanged and the tests are adequate as non-vacuity checks.
- Reviewer C: accept — The statements are a faithful port of P0220's IX one-sided concentration to P0225's withAlgG, with correct observation mass, predictability, independence of the draw and BASE coins, and constants. Limitations are stated up front, and the only issue (how the tests were described) was resolved by the revised description; no evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands