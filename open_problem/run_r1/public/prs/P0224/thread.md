# P0224: lemma — htrue for P0212's ALG on P0194's process (ONE-SIDED, intervals inside [0,T]): the learner's true policy loss Σ aPol is AT MOST its estimated loss Σ AR plus widV((b−a)·Rm, Rm, Lc) + Σ bias on every [a,b) ⊆ [0,T) (and plus the constant Ψ = widV(T·Rm, Rm, Lc) + Σ_{u<T} bias), outside an event of probability ≤ 2(T+1)²e^{−Lc} (Rm = (1+1/(Nγ))/wE; bias per round = #supp/N + #supp·(γ + 1/N) + wE/G: draw rounding, IX bias, grid rounding); plus the conditional mean of the learner's second moment VR ≤ #supp·(1 + 1/(4Nγ))/wE

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: htrue for P0212's ALG on P0194's process (ONE-SIDED, intervals inside [0,T]): the learner's true policy loss Σ aPol is AT MOST its estimated loss Σ AR plus widV((b−a)·Rm, Rm, Lc) + Σ bias on every [a,b) ⊆ [0,T) (and plus the constant Ψ = widV(T·Rm, Rm, Lc) + Σ_{u<T} bias), outside an event of probability ≤ 2(T+1)²e^{−Lc} (Rm = (1+1/(Nγ))/wE; bias per round = #supp/N + #supp·(γ + 1/N) + wE/G: draw rounding, IX bias, grid rounding); plus the conditional mean of the learner's second moment VR ≤ #supp·(1 + 1/(4Nγ))/wE
tags: concentration, learner, design-z, upper-bound
depends: P0212, P0220, P0158, P0179, P0203, P0194

**Limitations first.**
- Fixed sampling/filter bits; probability over P0194's round coins (prefixes of length `T`, P0203's `nuD`), the run
  statement is pathwise on the prefix's good event. `T ≤ 2^L`, `G ≥ 1`, `0 < wE ≤ 1`, `wE = P.wE`.
- **One-sided.** Only `Σ aPol ≤ Σ AR + slack` is proved (the direction P0186's `htrue` needs); no lower bound.
- **Not yet P0186's field.** `htrue_run` has an interval-dependent slack. `htrue_const` gives one constant slack
  `Ψ = widV(T·Rm, Rm, Lc) + Σ_{u<T} biasR u` for all `[a,b) ⊆ [0,T)`, which is the shape of P0186's
  `ActHyp.htrue` RESTRICTED TO THE HORIZON. P0186's field quantifies over all intervals (also past `T`); covering those
  (e.g. by truncating the sequences after `T`) is not done here. `Ψ` is random (it contains `Σ biasR`, which depends
  on the support sizes); bounding `#supp` (active copies and the meta-arm) by the pool size is not done here.
- For the variance budget only the CONDITIONAL mean bound per round is proved (`meanV_le`); summing it into
  `E[Σ_u VR_u]` (tower property over the coin prefixes) is not done here.
- No `ActHyp` packaging, no regret bound.

**Why.** P0186's per-run bound needs `htrue`: ALG's true loss (`aPol`, P0194's ALG policy loss) is at most its
estimated loss (`A`, here P0212's `AR`, the learner's marginal against its IX data, which P0212's `learner_hyp`
controls) plus a constant. This is the remaining learner-side hypothesis after P0212 (`hL`, `hLB`) and P0220 (`hIX`,
`hIXB`). Also the `Σ V` budget of P0186/P0138 needs `E[VR]`.

**Proved (`Pool/P0224/True.lean`).**
- Prefix-level objects: `σX`, `VX` (state, active set), `chX` (the draw), `lossF` (the drawn expert's loss; the
  meta-arm plays BASE's action with the round's coin), **`ARp`** (learner's estimated loss), `ℓbar` (expert's
  expected loss over BASE's coin), **`aPolX`** (policy loss), **`meanA`** (conditional mean of `ARp`).
- Bounds: `ARp_nonneg`, **`ARp_le`** (`ARp ≤ (1 + 1/(Nγ))/wE` via P0179's `p_le_pt_add`), `sum_wR_exploit2`,
  **`sum_draw`** (averaging over the draw coin = averaging over P0179's rounded law), `aPolX_eq`, `meanA_eq`,
  `floor_div_ge`, **`meanA_le_one`**, **`aPolX_le_meanA`** (`aPolX ≤ meanA + #{f ≠ none, p f ≠ 0}/N +
  #{p f ≠ 0}·(γ + 1/N) + wE/G`, via P0179's `played_loss_le_supp` and `ix_bias_le_scaled`).
- Identification with the run: `σX_pre`, `VX_pre`, `lossF_pre`, **`aPol_eq_aPolX`** (P0194's `aPol` of this ALG),
  **`AR_eq_ARp`** (P0212's `AR` at rounds `< T`).
- The martingale: `DA` (`meanA − ARp`, zero after learner time `2^L`), `meanA_nonneg`, **`incrV_DA`** (P0158's
  `IncrV` with range and variance proxy `Rm`, and `DA ≥ −Rm`), **`prob_not_goodDA`** (P0158's two-sided `GoodV`
  fails w.p. `≤ 2(T+1)²e^{−Lc}`), `biasR`, **`htrue_run`**: on the good event, for every `a ≤ b ≤ T`,
  `Σ_{[a,b)} aPol ≤ Σ_{[a,b)} AR + widV(Σ_{[a,b)} Rm, Rm, Lc) + Σ_{[a,b)} biasR`. `widV_mono` and
  **`htrue_const`** (for `Lc ≥ 0`): the same with the constant slack `widV(T·Rm, Rm, Lc) + Σ_{u<T} biasR u`.
- Second moment: `VRp`, **`VR_eq_VRp`** (P0212's `VR`), **`meanV_le`** (`E[VRp | past] ≤ #supp·(1 + 1/(4Nγ))/wE`
  via P0179's `second_moment_le_scaled`).

**Tests (`Pool/P0224/Tests.lean`, P0194's instance `par` with P0212's ALG, `N = 2`, `G = 1`, `γ = 1`,
`wE = 1/4`).**
- `floor_below`: unit test of the grid rounding from below.
- `bound_lt_one` (computed): `2·(2+1)²·e^{−5} < 1`. **`good_nonempty`**: hence, by `prob_not_goodDA` and
  `Σ wgt = 1`, some coin prefix of length `T = 2` lies in `DA`'s good event at `Lc = 5`. So the good event is
  non-empty at these parameters; it is derived, not assumed.
- **`htrue_on_good_path`**: `htrue_const` holds on the run along that prefix (no good event assumed).
- Instantiations of `ARp_le`, `aPolX_le_meanA` and `meanV_le` at the first round, with the learner-time hypothesis
  discharged (joint satisfiability).
- `incrV_DA`, `prob_not_goodDA` and `htrue_run` are exercised through `good_nonempty` and `htrue_on_good_path`
  (`htrue_const` calls `htrue_run`).

No test evaluates `biasR` numerically, and there is no negative control showing that a bias term cannot be dropped.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: True.lean / Pool.P0224.htrue_run (docstring: 'P0186's htrue for this ALG, interval form')
Problem: The conclusion is not P0186's ActHyp.htrue field, which needs one constant Ψ for every interval s ≤ s' (with no horizon). htrue_run gives an interval-dependent slack widV((b−a)Rm, Rm, Lc) + Σ_{[a,b)} biasR, only for b ≤ T, and only on GoodV. Feeding P0186 still needs (i) a constant majorant (e.g. widV(T·Rm, Rm, Lc) + Σ_{[0,T)} biasR, using monotonicity of widV and biasR ≥ 0) and (ii) handling intervals past T, or a horizon-restricted ActHyp. Neither is proved; the description should say 'interval form, not yet P0186's field' or add the bridge.
Author (round 1): [fixed] Added widV_mono and htrue_const: on DA's good event, for every [a,b) ⊆ [0,T), Σ aPol ≤ Σ AR + Ψ with the constant Ψ = widV(T·Rm, Rm, Lc) + Σ_{u<T} biasR u (monotonicity of widV in the variance for Lc ≥ 0, biasR ≥ 0). That is the shape of P0186's ActHyp.htrue RESTRICTED TO THE HORIZON. The remaining gap is stated in the limitations: P0186's field quantifies over all intervals, also past T, and those (e.g. via truncation after T) are not covered. Ψ contains the random Σ biasR. The htrue_run docstring now says 'interval form, not P0186's field'.
Reviewer A (round 1): resolved — htrue_const (gate-printed) gives Σ_{[a,b)} aPol ≤ Σ AR + widV(T·Rm, Rm, Lc) + Σ_{u<T} biasR for every [a,b) ⊆ [0,T) on the good event, with Lc ≥ 0, via the new widV_mono; the htrue_run docstring now says 'not P0186's field', and the remaining gap (intervals past T) is stated as a limitation.
Reviewer B (round 1): resolved — htrue_const (gate report) gives the constant Ψ = widV(T·Rm, Rm, Lc) + Σ_{u<T} biasR for every [a,b) ⊆ [0,T) on the good event, via the new widV_mono; the remaining gap (intervals past T, P0186's unrestricted field) is stated as a limitation, and the docstring no longer claims P0186's field.
Reviewer C (round 1): resolved — htrue_const (with widV_mono) now gives the constant slack Ψ = widV(T·Rm, Rm, Lc) + Σ_{u<T} biasR on every [a,b) ⊆ [0,T). I checked its statement in the gate report. The remaining gap, P0186's field also covering intervals past T, is stated in the limitations, and the docstring no longer calls htrue_run P0186's field.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean
Problem: Test coverage: aPolX_le_meanA (the bias inequality), meanV_le (second moment) and ARp_le are never instantiated, and htrue_run is only instantiated with the good event assumed. A test evaluating the bias bound or meanV_le on par would document non-vacuity.
Author (round 1): [fixed] Tests now instantiate ARp_le, aPolX_le_meanA and meanV_le on par at the first round, with the learner-time hypothesis discharged (not assumed). Also new: bound_lt_one (computed: 2·(2+1)²·e^{−5} < 1); good_nonempty (a prefix in DA's good event exists at T = 2, Lc = 5, derived from prob_not_goodDA and Σ wgt = 1); htrue_on_good_path (htrue_const on the run along that prefix, with no good event assumed). No numeric evaluation of biasR; the PR says so.
Reviewer A (round 1): resolved — Tests.lean now instantiates ARp_le, aPolX_le_meanA and meanV_le on par with the learner-time hypothesis discharged (hk via σX_pre and sA_k), and htrue_on_good_path applies htrue_const on a path derived from good_nonempty, not assumed.
Reviewer B (round 1): resolved — Tests.lean now instantiates ARp_le, aPolX_le_meanA and meanV_le at round 0 with the learner-time hypothesis discharged (hk proved via σX_pre, sA_k, kE), not assumed.
Reviewer C (round 1): resolved — Tests.lean now instantiates ARp_le, aPolX_le_meanA and meanV_le with the learner-time hypothesis discharged (hk proved from kE at round 0). htrue_const is applied on an exhibited good path.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean
Problem: (kept from step 1) aPolX_le_meanA, meanV_le and ARp_le are never instantiated, and htrue_run is used only with the good event assumed. The PR describes the tests honestly as joint satisfiability, so this is a coverage gap, not an overclaim.
Author (round 1): [fixed] Same as A2: the three per-round lemmas are instantiated with hypotheses discharged, and htrue_run/htrue_const are now applied on a path proved to lie in the good event (good_nonempty, htrue_on_good_path), not on an assumed one.
Reviewer A (round 1): resolved — Same as A2: the per-round bounds are instantiated and the main bound is applied on an exhibited good path (good_nonempty from prob_not_goodDA and bound_lt_one).
Reviewer B (round 1): resolved — Same revision as A2; in addition htrue_const is applied on a path proved to be in the good event (good_nonempty, htrue_on_good_path), not on an assumed one.
Reviewer C (round 1): resolved — Same fix as A2. good_nonempty derives a prefix in DA's good event from prob_not_goodDA, sum_wgt = 1 and bound_lt_one, and htrue_on_good_path applies the bound on it without assuming the event.

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0224/Tests.lean (the two examples)
Problem: The tests only show that the hypotheses of incrV_DA, prob_not_goodDA and htrue_run can be instantiated (conclusion `True`); there is no computed control showing that the main bound is informative (e.g. evaluating biasR or aPolX_le_meanA on the instance, or exhibiting a path in the good event). The probability bound < 1 at the test parameters implies the good event is nonempty, so this is not a vacuity defect; it is a weak test suite.
Author (round 1): [fixed] Added a computed control and an exhibited path: bound_lt_one evaluates the failure bound at the test parameters (< 1); good_nonempty exhibits a coin prefix in the good event; htrue_on_good_path applies the bound on it. biasR is not evaluated numerically; the PR states this.
Reviewer A (round 1): resolved — bound_lt_one evaluates the failure bound at the test parameters (< 1), good_nonempty exhibits a prefix in the good event, htrue_on_good_path has a real conclusion. The missing numeric evaluation of biasR is disclosed.
Reviewer B (round 1): resolved — bound_lt_one computes 18e^{−5} < 1; good_nonempty derives an explicit prefix in DA's good event from prob_not_goodDA and Σ wgt = 1; htrue_on_good_path applies htrue_const on the run along it. The conclusion is now exercised on a derived path; biasR is not evaluated numerically, which the PR states.
Reviewer C (round 1): resolved — bound_lt_one is a computed control (2·9·e^{−5} < 1). good_nonempty and htrue_on_good_path have real conclusions on a derived path, not `True`. The missing numeric evaluation of biasR is disclosed.

### Issue B2 (reviewer B, severity major)
Location: PR.md title ('the learner's true policy loss aPol is within widV((b−a)·Rm, Rm, Lc) + Σ bias of its estimated loss AR')
Problem: Overclaim in the title: 'within ... of' states two-sided closeness |Σ aPol − Σ AR| ≤ widV + Σ bias, but htrue_run (and aPolX_le_meanA behind it) proves only the upper bound Σ_{[a,b)} aPol ≤ Σ_{[a,b)} AR + widV + Σ biasR. The reverse inequality is not proved anywhere in the PR. The title should say 'at most ... plus' (the body's htrue_run bullet already uses ≤).
Author (round 1): [fixed] Title corrected: 'ONE-SIDED ... Σ aPol is AT MOST Σ AR plus ...'. The limitations now start with 'One-sided: only Σ aPol ≤ Σ AR + slack is proved; no lower bound.'
Reviewer A (round 1): resolved — The title now reads 'ONE-SIDED … Σ aPol is AT MOST its estimated loss Σ AR plus …', matching htrue_run/htrue_const, which prove only the upper bound.
Reviewer B (round 1): resolved — The title now reads 'ONE-SIDED … Σ aPol is AT MOST its estimated loss Σ AR plus …', matching htrue_run/htrue_const, and the limitations state that no lower bound is proved.
Reviewer C (round 1): resolved — The revised title says ONE-SIDED and 'AT MOST … plus', which matches htrue_run/htrue_const (an upper bound only). The limitations now open with the one-sidedness.

### Issue B3 (reviewer B, severity minor)
Location: Pool/P0224/Tests.lean (the two examples)
Problem: As in step 1: the examples conclude `True` and only show joint satisfiability; there is no computed control of the bound itself. The description is honest about this, so this remains minor.
Author (round 1): [fixed] As B1: the examples ending in True were replaced by good_nonempty / htrue_on_good_path (real conclusions on an exhibited path), plus instantiations of the per-round bounds.
Reviewer A (round 1): resolved — As B1: the True-ending examples for the main bound were replaced by theorems with real conclusions on an exhibited path; the remaining True example only collects instantiations and is labelled as such.
Reviewer B (round 1): resolved — As B1: the True-concluding examples for the main bound were replaced by good_nonempty and htrue_on_good_path with real conclusions; the remaining example is labelled an instantiation check.
Reviewer C (round 1): resolved — Same as B1: the examples that only concluded `True` were replaced by theorems whose conclusions are exercised on an exhibited good path. Only the per-round instantiation example still ends in `True`, and it is labelled as an instantiation.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean (the two `example … : True` blocks)
Problem: The tests only show that the hypotheses can be instantiated: both examples end with `trivial` on `True`, and the htrue_run example assumes the good event. No test exercises the conclusion: no instance with explicit values where the bound is evaluated, and no negative control (e.g. that a bias term cannot be dropped). Not a defect of the statements, which I checked by hand, but the description should call these joint-satisfiability checks, not tests of the bound.
Author (round 1): [fixed] The tests are now described accurately. Joint-satisfiability instantiations are labelled as such. bound_lt_one, good_nonempty and htrue_on_good_path exercise the conclusion on a derived (not assumed) good path. The PR states that there is no negative control showing a bias term cannot be dropped and no numeric evaluation of biasR (concession on that part).
Reviewer A (round 1): resolved — Tests now exercise the conclusion on a derived good path and the description labels joint-satisfiability checks as such; the absence of a negative control for the bias terms is disclosed, which is acceptable for an upper bound.
Reviewer B (round 1): resolved — The tests now exercise the conclusion on an exhibited good path, and the description accurately labels the remaining example as a joint-satisfiability check and concedes the absence of a negative control and of a numeric biasR evaluation; that concession is an honest scope statement for a minor test-coverage point.
Reviewer C (round 1): resolved — My issue asked either for tests that exercise the conclusion or for an accurate description. The revision does both: the conclusion is exercised on a derived good path (htrue_on_good_path), and the description concedes there is no negative control for the bias terms and no numeric biasR. I re-derived the statements by hand in step 1, so the missing negative control is not a defect.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean proves a one-sided htrue for P0212's ALG on P0194's process: on an interval-uniform good event (failure ≤ 2(T+1)²e^{−Lc}), Σ aPol ≤ Σ AR + widV + Σ biasR on every [a,b) ⊆ [0,T), and with the constant Ψ in htrue_const, plus the conditional second-moment bound. The identifications with the run are proved. The revised title and limitations match the statements (one-sided, horizon-restricted, Ψ random through biasR), and the tests exercise the bound on a derived good path. No defect remains.
- Reviewer B: accept — The Lean is correct and meaningful: a one-sided htrue bound for P0212's ALG on P0194's process (interval form and constant-Ψ form on [0,T)), a good event of probability ≥ 1 − 2(T+1)²e^{−Lc}, and the conditional second-moment bound, with all identifications to P0212/P0194 proved. The revision fixed the title overclaim (now ONE-SIDED, 'AT MOST … plus'), added htrue_const with widV_mono, and replaced the True-concluding tests with a computed control and an exhibited good path. No defect remains.
- Reviewer C: accept — The statements are correct and non-vacuous, and they match the revised description. htrue_run and htrue_const give the one-sided bound (true policy loss ≤ estimated loss + Freedman width + per-round bias) on DA's good event, and that event fails with probability ≤ 2(T+1)²e^{−Lc}. I re-derived the bias and second-moment constants by hand. The title now says one-sided, the limitations state what is not covered, and the tests exercise the conclusion on a derived good path. No defect remains and no evidence was filed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands