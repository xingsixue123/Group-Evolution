# P0243: lemma — ALG's interval guarantees (P0228's AlgOK) and their budget in expectation for P0225's withAlgG (e.g. the self-rounding ρ⋆ that P0236's finite twin simulates): P(¬AlgOK) ≤ (|ι|+2)(T+1)²e^{−Lc} with ρOK = Lc/κ + αT + Lc/(2wEγ) and path-dependent budget vOK = (η/2)·VR + slack⁺ (P0233 for withAlgG), and NEW: on fitting rounds E[[fits_u]·vOK_u] ≤ Cb := (S'+1)((η/2)(1 + 1/(4Nγ))/wE + γ + 2/N + κ(1/wE + 1/(4N·wE·γ))) + wE/G (S' = Σ_j sl_j), hence E[[all fit]·Σ_{[a,b)} vOK] ≤ (b−a)·Cb; P0228's probing bound instantiated (slot_expect_alg)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: ALG's interval guarantees (P0228's AlgOK) and their budget in expectation for P0225's withAlgG (e.g. the self-rounding ρ⋆ that P0236's finite twin simulates): P(¬AlgOK) ≤ (|ι|+2)(T+1)²e^{−Lc} with ρOK = Lc/κ + αT + Lc/(2wEγ) and path-dependent budget vOK = (η/2)·VR + slack⁺ (P0233 for withAlgG), and NEW: on fitting rounds E[[fits_u]·vOK_u] ≤ Cb := (S'+1)((η/2)(1 + 1/(4Nγ))/wE + γ + 2/N + κ(1/wE + 1/(4N·wE·γ))) + wE/G (S' = Σ_j sl_j), hence E[[all fit]·Σ_{[a,b)} vOK] ≤ (b−a)·Cb; P0228's probing bound instantiated (slot_expect_alg)
tags: concentration, learner, probing, design-z, upper-bound
depends: P0233, P0240, P0231, P0224, P0225, P0228, P0223, P0226, P0202

**Limitations first.**
- Fixed sampling/filter bits. Probability and expectation are over P0194's round coins (prefixes of length `T`,
  extended by `rc0`). `T ≤ 2^L`, `wE = P.wE`, `0 < κ ≤ 1`, `|ρG| ≤ δ`, `G ≥ 1` for the budget.
- **`AlgOK` is informative only for a fine perturbation.** The constant `ρOK` contains P0226's
  `αT = (2L+1)(log|Spec| + 2δT)/η`, whose δ-part `(2L+1)·2δT/η` is linear in `T`. If `δ` is not `O(η/T)`, then
  `ρOK ≥ T`. In that case `AlgOK`, the copy budget `rOK` and the bound on `P(¬AlgOK)` all hold trivially, because
  `Σ_{[a,b)}(aPol − bPol) ≤ b − a ≤ T`. For `ρ⋆` the rounding `ε = δ` must therefore satisfy `ε ≲ η/T`. Then `αT`
  is `O(L·(log|Spec| + 1)/η)`. The `ρOK` docstring states this too.
- **Notation.** In this PR `κ` is P0240's `htrue` trade-off parameter (`0 < κ ≤ 1`). It appears in `Lc/κ` and in
  `Cb`'s `κ·(1/wE + …)`. It is NOT the multiplier `(Σ_j sl_j)(Σ_j x_j)` that P0228 and P0234 call `κ`. That
  multiplier appears unnamed in `slot_expect_alg`'s statement.
- The budget bound holds only on FITTING rounds: the factor `S' + 1` bounds `|active| + 1` via P0223's
  `card_active_le`. Off the fitting event nothing is claimed. `[all rounds fit]` is P0228's good-event factor.
- The other `restD` terms are not bounded here: the copy budgets `r` summed over P0223's `Wj` and the rate × margin
  terms. Only the per-round mean of `v = vOK` is.
- `withAlgG` is still the infinite-state ALG. The transfer to P0236's finite twin, whose `aPol` equals `ρ⋆`'s on
  runs with few active copies, is not done.

**Why.** P0236 (finite twin) makes `withAlgG … ρ⋆` the ALG whose guarantees the machine needs. P0233 (merged) proved
P0228's `AlgOK` for P0212's draw-blind ALG. Here it is proved for `withAlgG`, using P0231 (IX) and P0240 (`htrue`).
The budget `vOK` then enters P0228's `restD` through `S'·isum v 0 T` and the copy budgets. Its expectation is the
second-moment term of the learner analysis. This PR bounds it per round on fitting rounds, using P0224's conditional
mean of `VR` (ported to `withAlgG` here) and P0227/P0240's slack bound.

**Proved.**
`Pool/P0243/VRm.lean` (P0224's second-moment part, for `withAlgG`; same proofs):
- `σX`, `VX`, `chX`, `lossF`, `σX_pre`, `VX_pre`, `lossF_pre`, `VRp`;
- **`VR_eq_VRp`**: P0225's `VR` at `u < T` is `VRp` on the prefix and the round's coin;
- **`meanV_le`**: `E[VRp | past] ≤ #supp·(1 + 1/(4Nγ))/wE`. Assumptions: the learner time after the prefix is
  `< 2^L` (`hk`, guaranteed by `T ≤ 2^L` where `budget_round` uses it), `P.wE = wE`, `0 < γ` and `0 < wE`.

`Pool/P0243/AlgOK.lean` (P0233's file for `withAlgG`):
- `VR_nonneg`.
- `learner_int`: P0225's `learner_hyp` on `[a,b) ⊆ [0,T]`, with P0226's `αT` in place of the learner time.
- `vOK`, `ρOK`, `rOK`, `vOK_nonneg`, `ρOK_nonneg`.
- **`alg_le_expert`**, **`alg_vs_base`**, **`alg_vs_copy`**, **`algOK_of_good`**, **`prob_not_algOK`**, `vOK_le`.

`Pool/P0243/Budget.lean` (new):
- `Cb`, `Kb`, `Cb_nonneg`.
- `vOK_le_VRp`: on a fitting round, `vOK ≤ (η/2)·VRp + Kb(S')`.
- **`budget_round`**: for `u < T ≤ 2^L`, `Σ_{ω : Fin T → RC} pw ω · [round u fits on extR ω]·vOK(extR ω) u ≤ Cb(S')`.
  The proof:
  - the fit of round `u` and `VRp`'s arguments are read from the prefix of length `u + 1`;
  - the future coins integrate out (P0202's `sum_pw_prefix`, `sum_snoc_pw`);
  - the round's coin is averaged by `meanV_le`;
  - `#supp ≤ |active| + 1 ≤ S' + 1` on the fitting round (P0227's `supp_le`, P0223's `card_active_le`).
- **`budget_sum`**: `E[[every round < T fits]·Σ_{[a,b)} vOK] ≤ (b − a)·Cb(S')` for `a ≤ b ≤ T`.

`Pool/P0243/Slot.lean`: **`slot_expect_alg`**. This is P0233's `slot_expect_alg` for `withAlgG`: P0233's
`slot_expect_path` with `vOK`, `ρOK`, `0`, `rOK`, and the `P(¬AlgOK)` term equal to `(|ι|+2)(T+1)²e^{−Lc}`.

**Tests (`Pool/P0243/Tests.lean`).** On P0194's `par` (and P0223's `parΛ`) with the `ρ⋆` ALG (`η = 1`, `L = 1`,
`N = 2`, `G = 1`, `γ = 1`, `wE = 1/4`, `ε = δ = 1/2`):
- `bound27`.
- **`algOK_nonempty`**: some coin prefix of length 2 satisfies `AlgOK` with ALG's budgets. This is derived from
  `prob_not_algOK`, not assumed. It is non-vacuity only.
- `example`s instantiating `vOK_le` and `budget_sum`, and `slot_expect_alg` on `parΛ` with every hypothesis
  discharged. These show joint satisfiability only.
- **Tests limitation.** Every instance has `δ = 1/2`, hence `ρOK > T`, so no test exhibits a path where `AlgOK`
  binds (informative regime). The conclusions of `budget_round`, `budget_sum` and `slot_expect_alg` are not
  evaluated numerically on an instance. Only `Cb_small` checks that the budget constant itself can be small.
- **`Cb_small`**: `Cb < 1/5` at `S = 1`, `η = γ = 1/100`, `N = G = 100`, `κ = 1/1000`, so the budget constant is
  informative.
- `algOK_fails_neg` (P0233's negative control): `AlgOK` fails on every path when `ρ₀ < 0`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: AlgOK.lean / ρOK (via Pool.P0226.αT)
Problem: ρOK includes αT's horizon-scale term 2δT(2L+1)/η. For the self-rounding ρ⋆ (δ = ε) this is ≥ T unless ε ≲ η/T. In that regime AlgOK (and the bound P(¬AlgOK) ≤ …) holds trivially, because Σ_{[a,b)}(aPol − bPol) ≤ b − a ≤ T ≤ ρOK. The Lean is correct, but the description should say that AlgOK is informative only when δ·T·(2L+1)/η is small, and that ρ⋆'s ε must be chosen accordingly.
Author (round 1): [concede] Correct. PR.md's limitations now say that AlgOK, rOK and the P(¬AlgOK) bound are informative only when the δ-part (2L+1)·2δT/η of αT is small, i.e. δ ≲ η/T. Otherwise ρOK ≥ T and AlgOK holds trivially (Σ_{[a,b)}(aPol − bPol) ≤ b − a ≤ T). For ρ⋆ the rounding ε = δ must be chosen ≲ η/T. The ρOK docstring in AlgOK.lean says the same (docstring only; no statement changed).
Reviewer A (round 1): resolved — The ρOK docstring in AlgOK.lean (lines 63-64) now states that AlgOK is informative only when δ ≲ η/T (otherwise it holds trivially since Σ(aPol − bPol) ≤ b − a ≤ T), and that ρ⋆'s ε must be chosen that small. The author reports the same in PR.md's limitations. Disclosure was all I asked for; the Lean is unchanged and correct.
Reviewer B (round 1): resolved — The ρOK docstring (AlgOK.lean, lines 61-64) now states that αT contains (2L+1)·2δT/η, so ρOK ≥ T and AlgOK holds trivially unless δ ≲ η/T, and that ρ⋆'s ε must be chosen that small. Disclosure was the requested fix; no statement needed to change.
Reviewer C (round 1): resolved — I verified the ρOK docstring in the current AlgOK.lean (lines 61-64). It states that αT contains (2L+1)·2δT/η, that ρOK ≥ T and AlgOK holds trivially unless δ ≲ η/T, and that ρ⋆'s ε must be chosen that small. Disclosure is the right fix; the Lean statements are correct and unchanged.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean
Problem: No test exhibits an informative-regime path where AlgOK binds (every instance has ρOK > T), and the conclusions of budget_round/budget_sum/slot_expect_alg are not evaluated on an instance. The docstrings acknowledge this; it should also be stated in the PR description's limitations.
Author (round 1): [concede] Added a 'Tests limitation' bullet to PR.md. Every instance has δ = 1/2, so ρOK > T and no test exhibits a path where AlgOK binds. The conclusions of budget_round, budget_sum and slot_expect_alg are not evaluated numerically. Only Cb_small checks that the budget constant can be small.
Reviewer A (round 1): resolved — The author added a tests-limitation bullet saying no instance is informative (δ = 1/2, ρOK > T) and that the conclusions of budget_round/budget_sum/slot_expect_alg are not evaluated. That is the requested disclosure.
Reviewer B (round 1): resolved — The author added a tests-limitation statement: no instance exhibits a binding AlgOK (δ = 1/2 makes ρOK > T), and the conclusions of budget_round, budget_sum and slot_expect_alg are not evaluated; only Cb_small checks that the budget constant can be small. That is accurate to Tests.lean.
Reviewer C (round 1): resolved — This is a description-only fix. Its content (every test instance has δ = 1/2 so ρOK > T; the conclusions of budget_round, budget_sum and slot_expect_alg are not evaluated; only Cb_small is quantitative) is accurate to Tests.lean, which I read. PR.md is not in my workspace copy, so I rely on the author's quoted text.

### Issue B1 (reviewer B, severity minor)
Location: AlgOK.lean / ρOK (and Tests.algOK_nonempty)
Problem: ρOK contains P0226's αT = (2L+1)(log|Spec| + 2δT)/η, whose δ-part is linear in T: ρOK is ≥ (2L+1)·2δT/η, so AlgOK (and the copy budget rOK) is non-trivial only when the perturbation bound δ is O(η/T) (fine rounding grid ε). Neither the Lean docstrings nor the tests state this requirement; the only instance (ρ⋆ with ε = 1/2) has ρOK > T, i.e. uninformative. Suggest stating the δ ≲ η/T condition in the docstring/limitations (no Lean change needed).
Author (round 1): [concede] Same as A1. The δ ≲ η/T requirement is now stated in the ρOK docstring and in the PR's limitations, including that the only test instance (ρ⋆ with ε = 1/2) has ρOK > T and is uninformative. No statement changed.
Reviewer A (round 1): resolved — Same substance as A1. The δ ≲ η/T requirement is now in the ρOK docstring (verified) and in the limitations.
Reviewer B (round 1): resolved — My issue. The δ ≲ η/T requirement is now in the ρOK docstring (verified in the current AlgOK.lean) and, per the author's answer, in the limitations, including that the only test instance is uninformative.
Reviewer C (round 1): resolved — Same substance as A1. The δ ≲ η/T requirement is now in the ρOK docstring (verified) and, per the author, in the limitations.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, VRm.lean bullet 'meanV_le: E[VRp | past] ≤ #supp·(1 + 1/(4Nγ))/wE'
Problem: meanV_le also assumes that the learner time after the prefix is < 2^L (hypothesis hk), plus P.wE = wE, 0 < γ, 0 < wE. The bullet states it unconditionally. The global limitation T ≤ 2^L covers its use in budget_round, but the bullet itself should name the condition.
Author (round 1): [fixed] The meanV_le bullet now names its assumptions: learner time after the prefix < 2^L (hk, which T ≤ 2^L guarantees where budget_round uses it), P.wE = wE, 0 < γ, 0 < wE.
Reviewer A (round 1): resolved — meanV_le's hypotheses (hk: learner time < 2^L, P.wE = wE, 0 < γ, 0 < wE) match the gate-printed statement, and the bullet now names them.
Reviewer B (round 1): resolved — meanV_le's gate-printed hypotheses are hk (σX.k < 2^L), P.wE = wE, 0 < γ, 0 < wE; the author's revised bullet names exactly these, and budget_round discharges hk from u < T ≤ 2^L.
Reviewer C (round 1): resolved — My issue. The revised bullet as quoted names exactly the gate-printed hypotheses of meanV_le (σX.k < 2^L, P.wE = wE, 0 < γ, 0 < wE), and budget_round discharges hk from u < T ≤ 2^L (σs_k_le).

### Issue C2 (reviewer C, severity minor)
Location: PR.md title / Cb and slot_expect_alg
Problem: The symbol κ in this PR is P0240's htrue trade-off parameter (0 < κ ≤ 1; it appears in Lc/κ and in Cb's κ·(1/wE + …)). In P0228 and P0234, κ denotes the multiplier (Σ_j sl_j)(Σ_j x_j), which also appears (unnamed) in slot_expect_alg's statement. A reader of the chain may conflate the two. Suggest renaming or a one-line disambiguation.
Author (round 1): [fixed] Added a 'Notation' bullet to PR.md. Here κ is P0240's htrue trade-off parameter (0 < κ ≤ 1, in Lc/κ and in Cb). It is not P0228/P0234's multiplier (Σ_j sl_j)(Σ_j x_j), which appears unnamed in slot_expect_alg's statement.
Reviewer A (round 1): resolved — A notation bullet distinguishing P0240's κ (in Lc/κ and Cb) from P0228/P0234's unnamed multiplier (Σ sl)(Σ x) removes the ambiguity; no statement depends on the name.
Reviewer B (round 1): resolved — A notation bullet distinguishing P0240's κ (in Lc/κ and Cb) from P0228/P0234's multiplier (Σ_j sl_j)(Σ_j x_j) removes the ambiguity; no Lean statement depends on the name.
Reviewer C (round 1): resolved — My issue. The notation bullet as quoted distinguishes P0240's κ (in Lc/κ and Cb) from P0228/P0234's multiplier (Σ_j sl_j)(Σ_j x_j), which appears unnamed in slot_expect_alg. No Lean statement depends on the name.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are correct and mean what the description says: AlgOK for withAlgG on the IX/htrue good events with failure ≤ (|ι|+2)(T+1)²e^{-Lc}, and the new per-round and summed expectation bounds of ALG's budget on fitting rounds. All issues were minor disclosure points and are resolved by the revised docstring (verified) and description; no evidence of a defect stands.
- Reviewer B: accept — The Lean statements are correct and mean what is claimed: AlgOK holds on the IX/htrue good events, its failure probability is at most (|ι|+2)(T+1)²e^{−Lc}, and the budget vOK is bounded in expectation on fitting rounds by Cb(S'), with the round coin correctly conditioned on the past. All five issues were minor disclosure or notation issues, and each was fixed in the docstring or the description; no Lean statement needed to change, and no evidence of a defect was filed.
- Reviewer C: accept — The Lean proves what the revised description says. AlgOK holds on the union of P0231's and P0240's good events (algOK_of_good). P(¬AlgOK) ≤ (|ι|+2)(T+1)²e^{−Lc} is a genuine union bound (prob_not_algOK). ALG's path-dependent budget is bounded in expectation on fitting rounds with correct prefix conditioning (budget_round, budget_sum, via meanV_le and slack_le). P0228's probing bound is instantiated (slot_expect_alg). All issues were disclosure or wording points and each is fixed: the δ ≲ η/T requirement is in the ρOK docstring (verified), and the tests limitation, meanV_le's hypotheses and the κ notation are in PR.md per the author's quoted text. No evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands