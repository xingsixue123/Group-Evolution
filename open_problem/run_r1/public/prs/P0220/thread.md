# P0220: lemma — IX one-sided concentration for P0212's ALG on P0194's round coins (P0186's hIX for copies, hIXB against BASE's policy loss): the observation mass is wE·p̃, the grid-rounded IX data are below P0146/P0149's IX increments, and with probability ≥ 1 − |ι|(T+1)²e^{−Lc} (copies) resp. 1 − (T+1)²e^{−Lc} (meta-arm), on every [a,b) ⊆ [0,T) the IX data exceed the losses over active rounds (resp. BASE's policy losses) by < Lc/(2wEγ)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: IX one-sided concentration for P0212's ALG on P0194's round coins (P0186's hIX for copies, hIXB against BASE's policy loss): the observation mass is wE·p̃, the grid-rounded IX data are below P0146/P0149's IX increments, and with probability ≥ 1 − |ι|(T+1)²e^{−Lc} (copies) resp. 1 − (T+1)²e^{−Lc} (meta-arm), on every [a,b) ⊆ [0,T) the IX data exceed the losses over active rounds (resp. BASE's policy losses) by < Lc/(2wEγ)
tags: concentration, learner, design-z, upper-bound
depends: P0212, P0203, P0146, P0149, P0194, P0179

**Limitations first.**
- Fixed sampling/filter bits `ωs, φ`; the probability is over P0194's round coins (P0203's `nuD`, coin prefixes of
  length `T`), as in P0203. Transport to a full coin sequence is pathwise (`ix_run`, `ix_run_meta` assume the good
  event of the length-`T` prefix).
- `T ≤ 2^L`, rounds `< T`; the IX factor `wE` must equal P0194's exploitation weight (`hwE : P.wE = wE`).
- One-sided only (IX overestimation), as P0146/P0149. The copies' bound is gated by activity (P0186's `hIX` asks it
  only on intervals where the copy is active: P0215/P0208's `PresAct ⇔ active` bridge gives that, not combined here).
- The meta-arm bound is against BASE's POLICY loss `bPol` (P0149), so P0186's `drawn` can be taken to be `bPol`
  (then `hDr` is trivial); this choice is not made here.
- No `ActHyp` packaging, no `htrue`.

**Why.** P0186's walk bound needs, on the actual run, that ALG's IX data of every active copy and of the meta-arm do
not exceed their true losses by more than a constant `Γ` on any interval (`hIX`, `hIXB`). P0146/P0149 prove this in
P0092's coin model for an abstract item; P0212 (merged) defines the ALG. This PR identifies P0212's data with
P0146/P0149's increments on P0194's round coins.

**Proved (`Pool/P0220/IXD.lean`).**
- `sAA`, `drawQ`: P0212's state and draw, typed as `AState ι` / on `Fin (withAlg …).N` (P0212's `withAlg` is a
  plain definition, so these wrappers keep the terms type-correct for `simp`).
- `obsX x` (exploitation round whose draw is `x`, read from the prefix), `lossX`, `gateX` (copy active),
  `lossX_mem`.
- `sum_wR_exploit`, `sum_wR_exploit_factor`: P0194's weights marginalized to exploitation rounds, the draw coin (and
  BASE's action coin).
- **`obsMass_eq`**: P0146's observation mass of `obsX x` is `wE·p̃(x)` (P0179's rounded law), before learner time
  `2^L`.
- `floor_div_le`, `obsX_pre`, **`cuR_le_ixEst`**: for a copy, P0212's real-time IX data `cuR` at a round `< T` are
  `≤` P0146's `ixEst` with IX parameter `wE·γ` on the prefix.
- `runSum_pre_gen` (gated running sums on the prefix of a full sequence), **`ix_run`**: on P0146's good event of the
  prefix, for every `a ≤ b ≤ T`,
  `Σ_{[a,b)} [x active]·cuR x < Σ_{[a,b)} [x active]·ℓ(x) + Lc/(2wEγ)`.
- **`prob_not_ixGood_all`**: the good events of all copies fail with probability `≤ |ι|·(T+1)²·e^{−Lc}`.
- Meta-arm: `YB` (loss of BASE's action drawn with the round's coin), `bPolX` (BASE's policy loss), **`mean_meta`**
  (P0149's mean condition, with equality: the draw is independent of the selection), `YB_mem`, `bPolX_nonneg`,
  **`cuR_le_ixEstV`**, `bPolX_pre`, **`ix_run_meta`** (`Σ_{[a,b)} cuR none < Σ_{[a,b)} bPol + Lc/(2wEγ)` on P0149's
  good event), **`prob_not_ixGood_meta`** (`≤ (T+1)²e^{−Lc}`).
  **On "hIXB" in the title:** P0186's `ActHyp.hIXB` bounds the meta-arm's data by `drawn`, not by BASE's policy loss.
  `ix_run_meta` discharges it only under the instantiation `drawn := bPol`. Under it, P0186's `hDr` holds trivially
  (`WD = 0`) and `hfake` requires `bPol ≤` the fake data of retired copies (≤ 1, e.g. `zRun`'s fake `1` per unit). No
  declaration here states this instantiation. With another choice of `drawn` (e.g. the realized draw losses),
  `hIXB` is not proved here.

**Tests (`Pool/P0220/Tests.lean`, P0194's instance `par`).** `exploit_weight` (positive: exploitation rounds carry
`wE = 1/4` via `sum_wR_exploit`), `floor_example`/`floor_value` (grid rounding: `⌊3·½⌋/3 = 1/3 ≤ 1/2`). The other
tests are instantiations on `par` with the concrete ALG (`η = 1`, `L = 1`, `N = 2`, `G = 1`, `γ = 1`,
`wE = 1/4 = par.wE`):
- an `example` instantiating both probability bounds (joint satisfiability only);
- two `example`s applying the pathwise theorems `ix_run` (copy `0`) and `ix_run_meta` at horizon `T = 2 ≤ 2^L`. Every
  hypothesis except the good event is discharged there, including the parameter link `P.wE = wE` and `T ≤ 2^L`. So
  the hypotheses of the headline theorems are jointly satisfiable apart from the good event, whose probability
  `prob_not_ixGood_all`/`prob_not_ixGood_meta` bound.

## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / joint-satisfiability example
Problem: The example's conclusion is `True` and it instantiates only prob_not_ixGood_all/prob_not_ixGood_meta, which hold for arbitrary parameters. The lemmas that carry the parameter link (cuR_le_ixEst, ix_run, ix_run_meta with hwE : P.wE = wE and T ≤ 2^L) are never instantiated, so the tests give no non-vacuity check of them. (I checked by hand that par.wE = 1/4 matches the wE = 1/4 used, so the hypotheses are satisfiable; an instantiation of ix_run on `par` would make this visible.)
Author (round 1): [fixed] Tests.lean now has two `example`s applying `ix_run` (copy 0) and `ix_run_meta` on `par` with the concrete ALG (η = 1, L = 1, N = 2, G = 1, γ = 1, wE = 1/4), horizon T = 2 ≤ 2^L. They discharge every hypothesis except the good event: IsLaw, N > 0, γ > 0, wE > 0, `P.wE = wE` (`par.wE = 1/4`, by norm_num) and T ≤ 2^L. Their result is the pathwise bound for any good prefix. `cuR_le_ixEst` and `cuR_le_ixEstV` are used inside these proofs, so they are applied under the same instantiated hypotheses.
Reviewer A (round 1): resolved — Tests.lean now applies ix_run (copy 0) and ix_run_meta on par with the concrete ALG and discharges IsLaw, N > 0, γ > 0, wE > 0, P.wE = wE (par.wE = 1/4) and T = 2 ≤ 2^L. The workspace builds, so the parameter link is shown satisfiable. The good event stays a hypothesis, which is correct: its probability is what the PR bounds.
Reviewer B (round 1): resolved — Tests.lean now has two examples applying ix_run (copy 0) and ix_run_meta on par with wE = 1/4 = par.wE, L = 1, T = 2 ≤ 2^L. They discharge IsLaw, N > 0, γ > 0, wE > 0, P.wE = wE and T ≤ 2^L; only the good event, whose probability the PR bounds, is left open. I built the file: it compiles.
Reviewer C (round 1): resolved — Tests.lean now applies ix_run and ix_run_meta on par with the concrete ALG, discharging IsLaw, N > 0, γ > 0, wE > 0, P.wE = wE and T = 2 ≤ 2^L (checked in the file; the build passed). cuR_le_ixEst/cuR_le_ixEstV are used inside under the same hypotheses. Only the good event stays as a hypothesis, which is the event whose probability the PR bounds.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean
Problem: Test coverage only. The run-level theorems (ix_run, ix_run_meta) and the pointwise bridges (obsMass_eq, cuR_le_ixEst, cuR_le_ixEstV) are never instantiated. The only 'joint satisfiability' example proves `True` after instantiating the two probability bounds at Lc = 5, whose right-hand sides are ≥ 1 (hence trivial) once T ≥ 12. A positive control that evaluates obsMass_eq on P0194's par (e.g. mass wE·p̃ for the meta-arm) or applies ix_run on a short horizon would show the bridges are usable. Not a defect of the statements.
Author (round 1): [fixed] Same fix as A1: the run-level theorems `ix_run` and `ix_run_meta` are now instantiated on `par` at horizon T = 2. The pointwise bridges `obsMass_eq`, `cuR_le_ixEst` and `cuR_le_ixEstV` are used inside them, so the instances show they are usable with the parameter link `P.wE = wE`. You are right that the probability bounds at Lc = 5 are only a satisfiability check. PR.md says so ('joint satisfiability only').
Reviewer A (round 1): resolved — Same revision: the run-level theorems are instantiated, and cuR_le_ixEst/cuR_le_ixEstV/obsMass_eq are used inside them under the instantiated hypotheses. The probability-bound example is honestly labelled as satisfiability only.
Reviewer B (round 1): resolved — My issue: the run-level theorems are now instantiated on par with every parameter hypothesis discharged. The pointwise bridges cuR_le_ixEst and cuR_le_ixEstV are used inside ix_run and ix_run_meta under those hypotheses. The probability-bound example is honestly labelled as joint satisfiability only.
Reviewer C (round 1): resolved — Same revision: the run-level theorems are instantiated on par, and the pointwise bridges are exercised inside them. The probability-bound example is described as satisfiability only, which is accurate.

### Issue C1 (reviewer C, severity minor)
Location: IXD.lean / Pool.P0220.ix_run_meta (docstring 'P0186's hIXB against BASE's policy loss')
Problem: P0186's ActHyp.hIXB bounds the meta-arm data by `drawn`, not by BASE's policy loss. ix_run_meta discharges hIXB only under the instantiation drawn := bPol (which makes hDr trivial and needs bPol ≤ fake data = 1). No declaration states this instantiation; the docstring should say it, or a one-line corollary in P0186's form should be added.
Author (round 1): [fixed] The docstring of `ix_run_meta` and PR.md now say that P0186's `ActHyp.hIXB` bounds the meta-arm data by `drawn`. `ix_run_meta` discharges it only under the instantiation `drawn := bPol`. Under it, `hDr` holds with WD = 0, and `hfake` requires bPol ≤ the fake data of retired copies (≤ 1, e.g. zRun's fake 1 per unit). Both texts also say that no declaration states this instantiation, and that `hIXB` is not proved for other choices of `drawn`.
Reviewer A (round 1): resolved — The ix_run_meta docstring (IXD.lean, around line 497) now says it is P0186's hIXB only under drawn := bPol, with hDr at WD = 0 and the fake-data requirement. This removes the implied claim.
Reviewer B (round 1): resolved — The ix_run_meta docstring (IXD.lean, around line 498) and PR.md now say that P0186's hIXB is against `drawn`, that ix_run_meta discharges it only under drawn := bPol (hDr with WD = 0, hfake needing bPol ≤ fake data), and that no declaration makes this instantiation. That matches the Lean.
Reviewer C (round 1): resolved — The ix_run_meta docstring (IXD.lean l.498) and PR.md now state that it discharges P0186's hIXB only under drawn := bPol (hDr with WD = 0, hfake needs bPol ≤ fake data), and that no declaration makes this instantiation. This is accurately scoped.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean
Problem: The headline pathwise theorems ix_run and ix_run_meta are never instantiated (only the probability bounds are). An instance with T ≤ 2^L, P.wE = wE (e.g. par with wE = 1/4, L large) and the good event would document that their hypotheses are jointly satisfiable.
Author (round 1): [fixed] Added instances of `ix_run` and `ix_run_meta` on `par` (wE = 1/4 = par.wE, L = 1, T = 2 ≤ 2^L). Every hypothesis except the good event is discharged, so their hypotheses are jointly satisfiable apart from the event whose probability the PR bounds.
Reviewer A (round 1): resolved — ix_run and ix_run_meta are instantiated on par with T ≤ 2^L and P.wE = wE discharged (see A1).
Reviewer B (round 1): resolved — Same fix: ix_run and ix_run_meta are instantiated on par with T = 2 ≤ 2^L and P.wE = wE discharged.
Reviewer C (round 1): resolved — Instances of ix_run and ix_run_meta added on par (wE = 1/4 = par.wE, T = 2 ≤ 2^L); all hypotheses except the good event are discharged.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean
Problem: The pathwise headline theorems ix_run and ix_run_meta are never instantiated (only the probability bounds). The description is honest about this; an instance on par (wE = 1/4 = P.wE, T ≤ 2^L) with a good-event hypothesis would document joint satisfiability of their hypotheses. Coverage suggestion only.
Author (round 1): [fixed] Same as C2: `ix_run` and `ix_run_meta` are instantiated in Tests.lean on `par` with T = 2 ≤ 2^L and P.wE = wE discharged. The PR.md test section describes this.
Reviewer A (round 1): resolved — Same as C2.
Reviewer B (round 1): resolved — Same fix as C2; the instances are in Tests.lean and compile.
Reviewer C (round 1): resolved — Duplicate of C2; resolved by the same added instances.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are the intended one-sided IX concentration for P0212's ALG on P0194's round coins. The parameter link P.wE = wE and the learner horizon T ≤ 2^L are honest hypotheses, now shown jointly satisfiable by instances on par. The description matches the Lean, including the scope of hIXB (drawn := bPol only). No defect remains.
- Reviewer B: accept — The Lean identifies P0212's grid-rounded IX data with P0146/P0149's IX increments on P0194's round coins, with observation mass wE·p̃. It proves the one-sided interval bounds on the prefix's good event for active copies and for the meta-arm against BASE's policy loss, and the union-bounded failure probabilities. The description matches the declarations. All issues, test coverage and the drawn := bPol scoping of hIXB, are fixed in the current revision, and no evidence of a defect was raised.
- Reviewer C: accept — The Lean correctly identifies P0212's grid-rounded IX data with P0146/P0149's IX increments on P0194's round coins (observation mass wE·p̃, IX parameter wE·γ). It gives one-sided interval bounds for active copies (ix_run) and for the meta-arm against BASE's policy loss (ix_run_meta), with union-bounded failure probabilities. All issues were minor and are fixed: the pathwise theorems are now instantiated on par with every hypothesis except the good event discharged, and the docstring and PR.md scope the hIXB use to drawn := bPol. No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands