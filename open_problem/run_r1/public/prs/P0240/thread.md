# P0240: lemma — P0227's htrue (constant Ψ = Lc/κ, horizon-T form) PORTED to P0225's generalized ALG withAlgG (perturbation ρG reading the round's draw and loss bit, e.g. P0225's self-rounding ρ⋆ that P0236's finite-state twin simulates): outside an event of probability ≤ (T+1)²e^{−Lc} over P0194's round coins, for every [a,b) ⊆ [0,T), Σ aPol ≤ Σ (AR + slack) + Lc/κ, with the same predictable slack bound s·(γ + 2/N) + wE/G + κ·s·(1/wE + 1/(4N·wE·γ)); P0227 is the draw-blind special case

Status: merged; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: P0227's htrue (constant Ψ = Lc/κ, horizon-T form) PORTED to P0225's generalized ALG withAlgG (perturbation ρG reading the round's draw and loss bit, e.g. P0225's self-rounding ρ⋆ that P0236's finite-state twin simulates): outside an event of probability ≤ (T+1)²e^{−Lc} over P0194's round coins, for every [a,b) ⊆ [0,T), Σ aPol ≤ Σ (AR + slack) + Lc/κ, with the same predictable slack bound s·(γ + 2/N) + wE/G + κ·s·(1/wE + 1/(4N·wE·γ)); P0227 is the draw-blind special case
tags: concentration, learner, design-z, finite-state, upper-bound
depends: P0227, P0225, P0231, P0220, P0194, P0203, P0149, P0179, P0023

**Limitations first.**
- **This is a port, not new mathematics.** The statements and proofs are P0227's, with P0212's `withAlg` replaced
  by P0225's `withAlgG`, P0212's run objects (`kE`, `gE`, `cuR`, `AR`, `VR`, `sA_k`, `cuR_eq`, `AR_eq`) by P0225's,
  and P0220's `sAA`/`drawQ` by P0231's. Generic lemmas that do not mention the ALG are NOT duplicated; they are
  imported from P0227 (`sum_mul_ixA`, `ixA_nonneg`, `ixA_le_den`, `supp`, `pmarg_le_one`, `supp_le`,
  `shift_learner`).
- The same limitations as P0227. It is the horizon-`T` form, with intervals inside `[0,T)` and `T ≤ 2^L`, not
  P0186's `ActHyp.htrue` field. The sampling/filter bits are fixed. Hypotheses are `wE = P.wE`, `0 < wE`, `0 < γ`,
  `0 < κ ≤ 1`, and `G ≥ 1` (for `slack_le` only).
- No `ActHyp` and no walk bound here. Porting P0226/P0235's `ActHyp` and walk bound to `withAlgG` is the follow-up and
  needs this file.

**Why.** P0236 (in review) gives a finite-state twin whose plays and policy losses equal those of P0225's `withAlgG …
ρStar` on fitting runs. The machine of the final step therefore runs `withAlgG`, not P0212's `withAlg`. P0231 ported
P0220's IX events (P0186's `hIX`, `hIXB`) to `withAlgG`. The `htrue` input with a deterministic, √(T/n)-scale constant
(P0227, needed so that P0186's walk does not charge a horizon-scale Ψ per record, see P0227/P0235) existed only for
`withAlg`. Within a round, `withAlgG`'s draw distribution is still a function of the state before the round, so P0227's
moment computation goes through unchanged. Only the state's update reads the draw and the bit.

**Proved (`Pool/P0240/HTrue.lean`, namespace `Pool.P0240`, ALG = `Pool.P0225.withAlgG P η L N G γ wE ρG`).**
- Definitions as in P0227: `σs`, `Vs` (state and active set on a coin prefix), `bitc`, `ARc` (ALG's IX-data loss in a
  round with coin `z`), `mA`, `vA` (its conditional mean and second moment), `DT` (the increment
  `mA − ARc − κ·vA` before learner time `2^L`), `lbar`, `slack`.
- `σs_k_le`, `sum_draw`, `lbar_mem`, `aPol_eq`, `ARc_eq`, `ARc_sq`, `mA_eq`, `vA_eq`, `Ey_le`, `Ey_ge`, `mA_eq'`,
  `mA_le_one`, `aPol_sub_mA_le`, `vA_le`, `ARc_nonneg`, `ARc_pre`, `aPol_pre`: as in P0227.
- **`Pool.P0240.DT_step`**: for `0 < κ ≤ 1`, `Σ_z ν(z)·exp(κ·DT(ω'·z)) ≤ 1` under `ParD.IsLaw`, `0 < N`, `wE = P.wE`,
  `0 < wE`, `0 < γ`.
- **`Pool.P0240.prob_not_goodHT`**: the weight of length-`T` prefixes outside P0149's `StepGood (DT …) … (Lc/κ) T` is
  `≤ (T+1)²·e^{−Lc}`.
- **`Pool.P0240.htrue_run`**: on that event (prefix of `ω`), with `T ≤ 2^L`, for every `a ≤ b ≤ T`:
  `Σ_{[a,b)} aPol ≤ Σ_{[a,b)} (Pool.P0225.AR + slack) + Lc/κ`.
- **`Pool.P0240.slack_le`**: for `u < 2^L`, `G ≥ 1`, `κ ≥ 0`:
  `slack ≤ s·(γ + 2/N) + wE/G + κ·s·(1/wE + 1/(4N·wE·γ))`, where `s = supp(σ_u, active_u) ≤ |active_u| + 1`
  (P0227's `supp_le`).

**Tests (`Pool/P0240/Tests.lean`).** These are P0227's tests, run on P0194's instance `par` with the SELF-ROUNDING ALG
`withAlgG par 1 1 2 1 1 (1/4) (ρStar 1 1 2 1 1 (1/4) (1/2))`, i.e. with a draw-reading perturbation.
- `good_nonempty`: the good event at `T = 2`, `κ = 1/2`, `Lc = 5` has a member (failure weight `≤ 9e^{−5} < 1`, `bound9`).
- `htrue_on_good_path`: `htrue_run` on an actual path of that event. This is an instantiation check only: at `T = 2`
  with `Lc/κ = 10` the inequality holds on every path.
- `slack_round0`: `slack_le` with all hypotheses discharged at round 0. `slack_round0_small`: an informative instance
  (`N = G = 100`, `γ = 1/100`, `κ = 1/1000`, ρ⋆ with `ε = 1/2`), with slack `< 1`.
- Bridge (positive control): for a draw-blind rule `fun σ V _ _ => ρr σ V`, this file's `DT` equals P0227's `DT`
  for `withAlg … ρr`, by `rfl`.


## Issues and discussion
(no issues)

## Panel 1 (first): final votes
- Reviewer A: accept — All three reviews independently confirmed that htrue_run rewrites P0149's good event, with the content in prob_not_goodHT (from DT_step) and slack_le. They also confirmed that the bounded quantity is P0225's learner data AR (ARc_pre), that ρG enters only through the pre-round state, and that the draw-blind case reduces to P0227 by rfl. Reviewer B diffed the file against P0227 and found it mechanical. Everyone checked the bullets against the gate statements. Neither I nor the others had attacked the empty interval a = b: on the good event StepGood is strict, so 0 < Lc/κ, and htrue_run gives 0 ≤ Lc/κ. Consistent. I found no defect.
- Reviewer B: accept — All three reviews independently checked the same core points: the statements are a faithful port of P0227; htrue_run is the good event rewritten, and the content lies in prob_not_goodHT and slack_le; the bounded quantity is P0225's learner AR; the good event is non-empty and slack_le is informative with the draw-reading ρ⋆; the rfl bridge recovers P0227; the description matches the Lean and states its limitations. Reviewer A also checked that the probability is taken under nuD = the law of wR, and that the StepGood event in prob_not_goodHT is the same as in htrue_run. I found nothing unattacked that could hide a defect, and no defect was found.
- Reviewer C: accept — All three reviews check the same essentials independently: the statements match P0227's, ρG enters only through the pre-round state, the bounded quantity is P0225's AR via ARc_pre, the tests are non-vacuous and informative with the draw-reading ρ⋆, and there is a rfl bridge to P0227. One point nobody stated explicitly: whether mA is really the conditional mean under nuD. That does not affect the meaning. htrue_run's slack contains aPol − mA, and slack_le bounds that difference through aPol_eq/mA_eq'. DT_step is kernel-checked for this DT. So the end-to-end claim (good event of probability ≥ 1 − (T+1)²e^{−Lc}, interval inequality, bounded predictable slack) holds as stated. No defect found.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands