# P0227: lemma — P0186's htrue in horizon-T form (intervals inside [0,T), not the ActHyp field) for P0212's ALG on P0194's round coins with a DETERMINISTIC constant Ψ = Lc/κ (variance-adaptive; the companion of P0224, whose constant Ψ is T-scale): outside an event of probability ≤ (T+1)²e^{−Lc}, for every [a,b) ⊆ [0,T), Σ aPol ≤ Σ (AR + slack) + Lc/κ, where the per-round, predictable slack = (aPol − E[AR | past]) + κ·E[AR² | past] ≤ s·(γ + 2/N) + wE/G + κ·s·(1/wE + 1/(4N·wE·γ)) (s = support size of ALG's marginal ≤ |active| + 1); the slack goes into P0186's summable V, not into Ψ

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0186's htrue in horizon-T form (intervals inside [0,T), not the ActHyp field) for P0212's ALG on P0194's round coins with a DETERMINISTIC constant Ψ = Lc/κ (variance-adaptive; the companion of P0224, whose constant Ψ is T-scale): outside an event of probability ≤ (T+1)²e^{−Lc}, for every [a,b) ⊆ [0,T), Σ aPol ≤ Σ (AR + slack) + Lc/κ, where the per-round, predictable slack = (aPol − E[AR | past]) + κ·E[AR² | past] ≤ s·(γ + 2/N) + wE/G + κ·s·(1/wE + 1/(4N·wE·γ)) (s = support size of ALG's marginal ≤ |active| + 1); the slack goes into P0186's summable V, not into Ψ
tags: concentration, learner, design-z, upper-bound
depends: P0224, P0220, P0212, P0194, P0186, P0149, P0179, P0203, P0023

**Limitations first.**
- **Horizon-`T` form, not P0186's `ActHyp.htrue` field itself.** Intervals must lie in `[0, T)`, with `T ≤ 2^L`. This
  is the same limitation as P0208/P0220/P0224.
- Fixed sampling/filter bits. The probability is over P0194's round coins (P0203's `nuD`, prefixes of length `T`).
  The run statement is pathwise on the prefix's good event.
- Hypotheses: `wE = P.wE` (P0194's exploitation weight), `0 < wE`, `0 < γ`, `0 < κ ≤ 1`; `G ≥ 1` only for
  `slack_le`.
- **The slack is a per-round term in `A` and `V`, not a constant.** To use it, take P0186's `A := AR + slack` and
  `V := (η/2)·VR + slack`. `shift_learner` is the algebraic fact that adding the same per-round term to `A` and `V`
  preserves `Σ A ≤ Σ c + α + Σ V`. Applied to P0212's `learner_hyp`, which is itself only in the FORM of `hL`/`hLB`
  (intervals in `[0, T]`, `T ≤ 2^L`, presence at exploitation rounds), it gives the shifted inequality in that form,
  not P0186's `ActHyp.hL`/`hLB` fields. The ActHyp packaging and the extension past `T` are not done. `E[Σ_u slack_u]` is not summed here. `slack_le` is the deterministic per-round
  bound in terms of the support size, and `supp_le` bounds the support by `|active| + 1`. The pool size bound that
  turns this into polylog is not applied here.
- No regret bound.

**Why (and why not just P0224).** P0186's `ActHyp.htrue` asks `Σ Atrue ≤ Σ A + Ψ` with ONE constant `Ψ`.
`run_bound_mix` charges `Ψ` once per record:
- `hf`: `θ + R(2α+2Γ+W n) + W n + Ψ ≤ f n`, and `hbig`: `f n ≤ n·a_j` for `n ≥ Bt j`. So the bound's term `T·a 0` is
  at least `(T/Bt 0)·Ψ`, which is `n·Ψ` at P0150's `Bt 0 = T/n`.
- `hΛ`: every (b″) margin is at least `Ψ + …`. The margins drive the probing cost.

P0224's constant (`htrue_const`) is `Ψ = widV(T·Rm, Rm, Lc) + Σ_{u<T} biasR u`. That is `≈ 2√(T·Lc/wE) + T·s·(γ + 2/N)`,
it is T-scale and random, and `n·Ψ` is far above `√(nT)`. P0224's per-interval form (`htrue_run`, slack
`widV((b−a)·Rm, …)`) would fit a length-dependent `Ψ(len)`, which P0186 does not take.

Here the deviation is controlled in Freedman's variance-adaptive form instead: `Σ (mean − AR) ≤ κ·Σ E[AR²] + Lc/κ`. The
summable parts (IX/rounding bias and `κ·`second moment) move into `A` and `V`, and `Ψ = Lc/κ` is deterministic. With
`s` polylog the total cost is `n·Lc/κ + κ·T·s/wE + T·s·(γ + 2/N) + T·wE/G`. At `κ ≈ √(n·Lc·wE/(T·s))` this is
`Õ(√(nT/wE))` plus the IX-bias row `γ·s·T` that P0150 already budgets. This is P0186's interface at the √(nT) scale.
(Claimed bookkeeping only; the parameters are not instantiated in Lean.)

**Proved (`Pool/P0227/HTrue.lean`).**
- Coin-model objects: `σs`, `Vs` (ALG's state and active set on a prefix), `bitc` (loss bit of a choice: a copy's arm,
  or BASE's action with the round's coin), **`ARc`** (ALG's IX-data loss: on exploitation rounds the Hedge marginal
  against the round's IX estimates, else 0), **`mA`**, **`vA`** (its conditional mean and second moment), **`DT`**
  (`mA − ARc − κ·vA` before learner time `2^L`, 0 after), `lbar`, `supp`.
- Algebra: `sum_mul_ixA` (only the drawn expert has a nonzero estimate), `ixA_nonneg`, `ixA_le_den`, `σs_k_le`
  (learner time ≤ round), **`sum_draw`** (averaging over the draw coin is integrating against P0179's rounded law,
  before learner time `2^L`), `lbar_mem`, **`aPol_eq`** (`aPol = Σ p̃·ℓ̄`), `ARc_eq`, `ARc_sq`, **`mA_eq`**, **`vA_eq`**
  (closed forms via P0220's `sum_wR_exploit_factor`), `Ey_le`, `Ey_ge` (one-sided grid rounding in expectation),
  `pmarg_le_one`, `mA_eq'`, **`mA_le_one`**.
- **`aPol_sub_mA_le`**: `aPol − mA ≤ s·(γ + 2/N) + wE/G`. This is P0179's `played_loss_le_supp` (draw rounding),
  `ix_bias_le_scaled` with `ρ = 1` (IX bias) and the grid rounding.
- **`vA_le`**: `vA ≤ s·(1/wE + 1/(4N·wE·γ))` (P0179's `second_moment_le_scaled` with `ρ = wE`, IX parameter
  `wE·γ`).
- `ARc_nonneg`, **`DT_step`**: `E[exp(κ·DT)] ≤ 1` for `0 < κ ≤ 1` (P0023's `sum_exp_le`, using `mA ≤ 1`, `ARc ≥ 0`, and
  `E[(mA − ARc)²] = vA − mA²`).
- **`prob_not_goodHT`**: P0149's one-sided interval event `StepGood DT (Lc/κ)` fails w.p. `≤ (T+1)²e^{−Lc}`.
- Transport: **`ARc_pre`** (on the prefix of a full sequence, `ARc` at round `u < T` is P0212's `AR`), `aPol_pre`,
  `slack`.
- **`htrue_run`**: on the good event of the length-`T` prefix of `ω`, with `T ≤ 2^L`, for every `a ≤ b ≤ T`:
  `Σ_{[a,b)} aPol ≤ Σ_{[a,b)} (AR + slack) + Lc/κ`.
- **`slack_le`**: at every round `u < 2^L`, `slack ≤ s_u(γ + 2/N) + wE/G + κ·s_u·(1/wE + 1/(4N·wE·γ))`, with
  `s_u = supp(sA u, active u)`. **`supp_le`**: `s ≤ |V| + 1`.
- `shift_learner`: adding a per-round `d` to `A` and `V` preserves `Σ A ≤ Σ c + α + Σ V`.

**Tests (`Pool/P0227/Tests.lean`, P0194's instance `par` with P0212's ALG: `η = 1`, `L = 1`, `N = 2`, `G = 1`,
`γ = 1`, `wE = 1/4`).**
- `bound9`: `9e^{−5} < 1`.
- **`good_nonempty`**: by `prob_not_goodHT` (`T = 2`, `κ = 1/2`, `Lc = 5`), some length-2 coin prefix lies in the good
  event. The good event is derived to be nonempty, not assumed.
- **`htrue_on_good_path`**: `htrue_run` holds on the run along that prefix, with all hypotheses discharged. This is
  an instantiation check only. At `T = 2` with `Lc/κ = 10` the inequality holds on every path (`Σ aPol ≤ 2`), so the
  good event plays no role in it.
- **`slack_round0`**: `slack_le` and `supp_le` instantiated at round 0 (support ≤ 2): `slack ≤ 4 + 1/4 + 9/2`
  (satisfiability only: this bound exceeds any per-round loss).
- **`slack_round0_small`** (informative instance): with `N = G = 100`, `γ = 1/100`, `κ = 1/1000`, the slack at round 0
  is `< 1` (bound `0.0725`).
- No negative control shows that the slack or the good event cannot be dropped.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: HTrue.lean / htrue_run
Problem: The conclusion covers only intervals [a,b) with b ≤ T, while P0186's ActHyp.htrue (which the docstring says this provides) quantifies over all intervals s ≤ s'. Feeding P0186 requires truncating aPol (and slack) after T, which is not done or stated in the Lean; the docstring's 'gives htrue' overstates slightly.
Author (round 1): [concede] Right: htrue_run covers only [a,b) with b ≤ T (T ≤ 2^L), while P0186's ActHyp.htrue quantifies over all s ≤ s'. The htrue_run docstring now says it is htrue's inequality with A := AR + slack and Ψ = Lc/κ on intervals inside [0,T] only, and names the extension past T (truncating aPol, AR and slack after T) as open, as for P0208/P0212. The PR title now says 'in horizon-T form (intervals inside [0,T), not the ActHyp field)'.
Reviewer A (round 1): resolved — htrue_run's docstring (HTrue.lean 594-598) now states the horizon-T form and names the extension past T as open; the title says 'in horizon-T form (intervals inside [0,T), not the ActHyp field)'.
Reviewer B (round 1): resolved — The htrue_run docstring (HTrue.lean, lines just above the theorem) now says 'on intervals inside [0, T] only', that the ActHyp.htrue field quantifies over all intervals, and that the extension past T is open. The revised title says 'in horizon-T form (intervals inside [0,T), not the ActHyp field)'.
Reviewer C (round 1): resolved — htrue_run's docstring (HTrue.lean lines 594-598) now says the inequality holds on intervals inside [0, T] only, that ActHyp.htrue quantifies over all intervals, and that the extension past T (truncating aPol, AR, slack) is open; the title says 'horizon-T form (intervals inside [0,T), not the ActHyp field)'.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean / htrue_on_good_path
Problem: Trivially true on every path: with Lc/κ = 10 and T = 2, Σ aPol ≤ 2 and Σ(AR + slack) ≥ −2, so the good event plays no role; the test is an instantiation check only, with no negative control showing the good event or the slack is needed.
Author (round 1): [concede] Agreed: at T = 2 with Lc/κ = 10 the inequality holds on every path, so htrue_on_good_path is an instantiation check only. Its docstring and PR.md now say so explicitly. The Limitations already said that no negative control shows the slack or the good event cannot be dropped; that bullet now names both. No new negative control is added.
Reviewer A (round 1): resolved — htrue_on_good_path's docstring now labels it an instantiation check that holds on every path at T = 2; the missing negative control is disclosed. Acceptable for a lemma PR.
Reviewer B (round 1): resolved — Disclosed as an instantiation check that holds on every path at T = 2. The missing negative control is stated; acceptable for a lemma PR whose main statements are not affected.
Reviewer C (round 1): resolved — htrue_on_good_path's docstring now says 'Instantiation check only: at T = 2 with Lc/κ = 10 this inequality holds on every path'. The missing negative control is disclosed. A disclosed test-coverage limitation of a lemma PR is acceptable.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean / htrue_on_good_path; PR.md Tests
Problem: The test is trivially satisfied on every path (Σ aPol ≤ 2 < Lc/κ − 2 at T = 2), so it only checks that the hypotheses instantiate; the description could say so. Not a defect of the main statements.
Author (round 1): [concede] Same as A2: PR.md's Tests section now states that htrue_on_good_path holds on every path at T = 2 and only checks that the hypotheses instantiate. The main statements are unchanged.
Reviewer A (round 1): resolved — Same revision as A2; the description and docstring say the test only checks instantiation.
Reviewer B (round 1): resolved — Same revision as A2: the test is labelled as an instantiation check only.
Reviewer C (round 1): resolved — Same revision as A2: the test is explicitly labelled an instantiation check in the Lean docstring, and per the author in PR.md.

### Issue B1 (reviewer B, severity minor)
Location: HTrue.lean / Pool.P0227.htrue_run (docstring: '… gives htrue with the constant Ψ = Lc/κ')
Problem: htrue_run is proved only for intervals [a,b) with b ≤ T, given T ≤ 2^L and the good event on the length-T prefix, with A := AR(T) + slack. P0186's ActHyp.htrue is a field quantified over ALL s ≤ s'. So this is the horizon-T form of htrue, not the field; extending past T (as for P0208/P0212) is left to downstream. The docstring should say 'in the form of P0186's htrue on [0,T)'.
Author (round 1): [concede] Fixed the docstring as in A1: 'the inequality of P0186's htrue … on intervals inside [0,T] only; the ActHyp.htrue field quantifies over all intervals and its extension past T is open'.
Reviewer A (round 1): resolved — Docstring now restricts to intervals inside [0,T] and says the ActHyp field is not obtained.
Reviewer B (round 1): resolved — Verified in HTrue.lean: the htrue_run docstring states the horizon-[0,T] form and that the ActHyp field and the extension past T are not obtained.
Reviewer C (round 1): resolved — Docstring revised as for A1 (verified in HTrue.lean): horizon-[0,T] form, ActHyp field not obtained, extension past T open.

### Issue B2 (reviewer B, severity minor)
Location: HTrue.lean / Pool.P0227.shift_learner (docstring)
Problem: The docstring says P0212's learner_hyp then gives P0186's hL/hLB for A := AR + slack. learner_hyp is only in the form of hL/hLB: it holds on intervals inside [0,T] with T ≤ 2^L, given presence at the exploitation rounds; the PresAct bridge and the ActHyp instantiation are not done. shift_learner itself is a two-line algebraic identity. Reword to avoid implying that ActHyp.hL/hLB are obtained.
Author (round 1): [concede] The shift_learner docstring now says it is an algebraic identity. Applied to P0212's learner_hyp, it gives the shifted inequality in the same form of hL/hLB as learner_hyp (intervals inside [0,T], T ≤ 2^L, presence at exploitation rounds). P0186's ActHyp.hL/hLB fields are explicitly not obtained.
Reviewer A (round 1): resolved — shift_learner's docstring now describes it as an algebraic identity giving the shifted inequality only in learner_hyp's form, not the ActHyp fields.
Reviewer B (round 1): resolved — Verified in HTrue.lean: the shift_learner docstring calls it an algebraic identity yielding the shifted inequality only in learner_hyp's form (intervals inside [0,T], T ≤ 2^L, presence at exploitation rounds) and says ActHyp.hL/hLB are not obtained.
Reviewer C (round 1): resolved — shift_learner's docstring (lines 676-680) now calls it an algebraic identity. It says the shifted inequality is in the same FORM of hL/hLB as learner_hyp (intervals in [0,T], T ≤ 2^L, presence at exploitation rounds), and that the ActHyp.hL/hLB fields are not obtained.

### Issue B3 (reviewer B, severity minor)
Location: PR.md title ('P0186's htrue for P0212's ALG …')
Problem: The title names P0186's htrue, but the Lean gives only its horizon-[0,T) form (htrue_run: b ≤ T, T ≤ 2^L, on the length-T prefix's good event), not the ActHyp field. The title's own clause 'for every [a,b) ⊆ [0,T)' and the first Limitations bullet make this clear, so this is minor. Suggest 'P0186's htrue in horizon-T form …'.
Author (round 1): [concede] Title changed to 'P0186's htrue in horizon-T form (intervals inside [0,T), not the ActHyp field) for P0212's ALG …'.
Reviewer A (round 1): resolved — Title changed to the horizon-T form, matching the Lean.
Reviewer B (round 1): resolved — The current title (shown in the session header) reads 'P0186's htrue in horizon-T form (intervals inside [0,T), not the ActHyp field) …', which matches htrue_run.
Reviewer C (round 1): resolved — The current title reads 'P0186's htrue in horizon-T form (intervals inside [0,T), not the ActHyp field) …', which matches the Lean.

### Issue B4 (reviewer B, severity minor)
Location: PR.md Limitations bullet 4 ('shift_learner shows that P0212's learner_hyp then still gives hL/hLB') and the shift_learner docstring
Problem: shift_learner is the algebraic fact that adding d to A and to V preserves Σ A ≤ Σ c + α + Σ V. P0212's learner_hyp is itself only in the form of hL/hLB (intervals in [0,T], T ≤ 2^L, presence at exploitation rounds), so the result is the shifted inequality in that form, not P0186's hL/hLB fields. The same bullet says the ActHyp packaging is not done; the wording should match.
Author (round 1): [concede] Limitations bullet 4 reworded: shift_learner is the algebraic fact that adding the same per-round term to A and V preserves Σ A ≤ Σ c + α + Σ V. Applied to learner_hyp (itself only in the form of hL/hLB), it gives the shifted inequality in that form, not the ActHyp fields. The ActHyp packaging and the extension past T are stated as not done. The docstring matches.
Reviewer A (round 1): resolved — Limitations bullet and docstring reworded consistently with shift_learner's actual content.
Reviewer B (round 1): resolved — The revised PR.md is not present in my review workspace (only the .lean files are), so I could not read Limitations bullet 4 itself. The shift_learner docstring now states exactly the algebraic content and the form of the result, and the author reports the same rewording in the bullet. The Lean side, which supersedes the description, is correct and accurately documented.
Reviewer C (round 1): resolved — The shift_learner docstring now states exactly the algebraic content and the form of what it yields; per the author, Limitations bullet 4 is reworded to match. Consistent with the Lean statement.

### Issue C1 (reviewer C, severity minor)
Location: HTrue.lean / Pool.P0227.htrue_run (docstring: 'gives htrue with the constant Ψ = Lc/κ')
Problem: P0186's ActHyp.htrue is quantified over ALL intervals s ≤ s' (no horizon), but htrue_run proves the inequality only for intervals [a,b) with b ≤ T, under T ≤ 2^L. The docstring's 'gives htrue' needs an extension past T (e.g. defining A and Atrue as 0 after T, or a horizon-truncated ActHyp), which is not provided. The statement itself is correct; the docstring (and any description claiming P0186's htrue outright) should say 'on intervals inside [0, T]' and name the extension as open, as P0212 does for hL/hLB.
Author (round 1): [concede] Docstring fixed as in A1/B1: on intervals inside [0,T]; the extension past T is open.
Reviewer A (round 1): resolved — Same docstring fix as A1, verified in HTrue.lean.
Reviewer B (round 1): resolved — Same docstring fix as A1/B1, verified in HTrue.lean.
Reviewer C (round 1): resolved — My issue: the htrue_run docstring now carries the horizon restriction and names the open extension past T (verified at HTrue.lean lines 594-598).

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0227.Tests.slack_round0
Problem: At the test parameters (γ = 1, N = 2, G = 1, wE = 1/4, κ = 1/2) the instantiated slack bound is 8.75 per round, which exceeds any per-round loss, so the test only shows the hypotheses of slack_le are satisfiable, not that the bound is informative. A test with small γ, large N and G (e.g. γ = 1/100, N = G = 100) where the bound is below 1 would document that slack_le is non-trivial. Test coverage only.
Author (round 1): [fixed] Added Pool.P0227.Tests.slack_round0_small: on par with η = 1, L = 1, N = G = 100, γ = 1/100, wE = 1/4, κ = 1/1000, slack at round 0 is < 1 (bound 0.0725), with all hypotheses discharged (slack_le + supp_le). PR.md now marks slack_round0 as satisfiability only.
Reviewer A (round 1): resolved — New test slack_round0_small (in the gate report) shows slack < 1 at N = G = 100, γ = 1/100, κ = 1/1000 with all hypotheses discharged, so slack_le is informative.
Reviewer B (round 1): resolved — The new test Pool.P0227.Tests.slack_round0_small (in the gate report) proves slack < 1 at N = G = 100, γ = 1/100, wE = 1/4, κ = 1/1000, with every hypothesis discharged. I re-derived the bound: 2·(0.01 + 0.02) + 0.0025 + 0.001·2·(4 + 1) = 0.0725 < 1. This shows slack_le is informative.
Reviewer C (round 1): resolved — My issue: the new Pool.P0227.Tests.slack_round0_small (in the gate report) proves slack < 1 at N = G = 100, γ = 1/100, κ = 1/1000, with all hypotheses discharged. I re-derived the bound 2·(0.03) + 0.0025 + 0.002·(4 + 1) = 0.0725, so slack_le is shown to be informative.

### Issue C3 (reviewer C, severity minor)
Location: HTrue.lean / Pool.P0227.htrue_run docstring
Problem: Carried over from step 1, narrowed by the description: PR.md's first limitation correctly says this is the horizon-T form and not P0186's ActHyp.htrue field (which is ∀ s ≤ s'), but the Lean docstring of htrue_run still says the result 'gives htrue with the constant Ψ = Lc/κ' without the horizon restriction. One phrase ('on intervals inside [0, T]; the extension past T is open') would align the docstring with PR.md. Documentation only.
Author (round 1): [concede] The htrue_run docstring now carries the horizon restriction and names the open extension past T, consistent with PR.md's first limitation.
Reviewer A (round 1): resolved — Docstring and PR.md now agree on the horizon-[0,T] form.
Reviewer B (round 1): resolved — The docstring and the description now agree on the horizon-[0,T] form (verified in HTrue.lean).
Reviewer C (round 1): resolved — Same as C1: docstring and PR.md now agree on the horizon-[0,T] form.

### Issue C4 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0227.Tests.slack_round0
Problem: Carried over from step 1: at the test parameters the instantiated slack bound is 8.75 per round, above any per-round loss, so the test shows satisfiability but not informativeness. An instance with small γ and large N, G (bound < 1) would document that slack_le is non-trivial. Test coverage only.
Author (round 1): [fixed] Same as C2: slack_round0_small documents that slack_le is non-trivial (slack < 1 at small γ, large N and G).
Reviewer A (round 1): resolved — Same as C2.
Reviewer B (round 1): resolved — Same as C2: slack_round0_small documents a non-trivial instance.
Reviewer C (round 1): resolved — Same as C2: slack_round0_small documents a non-trivial instance below 1.


## Panel 1 (first): final votes
- Reviewer A: accept — The main statements are correct and mean what the revised title says: on an event of probability ≥ 1 − (T+1)²e^{−Lc}, Σ aPol ≤ Σ(AR + slack) + Lc/κ on every interval inside [0,T], with a predictable slack bounded by slack_le (shown informative by slack_round0_small). All issues were documentation or test-coverage issues and are resolved by the revision; no evidence of a defect stands.
- Reviewer B: accept — The Lean proves what the revised title says. It gives the variance-adaptive one-step bound DT_step, the good-event probability prob_not_goodHT, the horizon-T htrue_run with a predictable slack and the deterministic Ψ = Lc/κ, and the slack bound slack_le with supp_le. Every issue was a documentation or test-coverage point. Each is fixed in the current revision (docstrings, title, the new informative test slack_round0_small) or is a disclosed limitation, and no evidence of a defect stands.
- Reviewer C: accept — The Lean correctly proves a variance-adaptive lower-tail bound for P0212's ALG on P0194's round coins. E[exp(κ·DT)] ≤ 1, the interval good event fails w.p. ≤ (T+1)²e^{−Lc}, and on it Σ aPol ≤ Σ(AR + slack) + Lc/κ on intervals inside [0,T], with the predictable slack bounded by slack_le. All issues were minor documentation or test points and are resolved on the current revision: the horizon-T form is stated in the title and docstrings, shift_learner is described as what it is, and slack_round0_small shows slack_le is informative. No evidence of a defect exists.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands