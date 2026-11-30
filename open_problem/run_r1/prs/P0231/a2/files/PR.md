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
