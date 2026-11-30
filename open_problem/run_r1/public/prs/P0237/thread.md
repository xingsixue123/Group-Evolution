# P0237: lemma — P0227's variance-adaptive htrue (deterministic Ψ = Lc/κ) for P0225's generalized ALG withAlgG (perturbation reading the round's draw and loss bit, e.g. P0225's ρ⋆, the ALG that P0236's finite twin simulates): outside an event of probability ≤ (T+1)²e^{−Lc}, Σ_{[a,b)} aPol ≤ Σ_{[a,b)} (AR + slack) + Lc/κ on every [a,b) ⊆ [0,T), slack ≤ s(γ + 2/N) + wE/G + κ·s(1/wE + 1/(4N·wE·γ)), s ≤ |active| + 1; P0227 is the special case ρG = ρr (P0225's withAlg_eq)

Status: withdrawn; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: P0227's variance-adaptive htrue (deterministic Ψ = Lc/κ) for P0225's generalized ALG withAlgG (perturbation reading the round's draw and loss bit, e.g. P0225's ρ⋆, the ALG that P0236's finite twin simulates): outside an event of probability ≤ (T+1)²e^{−Lc}, Σ_{[a,b)} aPol ≤ Σ_{[a,b)} (AR + slack) + Lc/κ on every [a,b) ⊆ [0,T), slack ≤ s(γ + 2/N) + wE/G + κ·s(1/wE + 1/(4N·wE·γ)), s ≤ |active| + 1; P0227 is the special case ρG = ρr (P0225's withAlg_eq)
tags: concentration, learner, design-z, upper-bound
depends: P0227, P0225, P0231, P0220, P0212, P0149, P0179, P0203, P0023

**Limitations first.** Same as P0227 (merged): horizon-`T` form (intervals inside `[0, T)`, `T ≤ 2^L`), not P0186's
`ActHyp.htrue` field; fixed sampling/filter bits, probability over P0194's round coins (prefixes of length `T`),
pathwise on the prefix's good event; `wE = P.wE`, `0 < wE`, `0 < γ`, `0 < κ ≤ 1`, `G ≥ 1` for `slack_le`. The slack
is a per-round term to be put in `A` and `V` (`shift_learner`); `E[Σ slack]` is not summed here.

**Why.** P0236 (in review) shows that a finite-state ALG plays exactly like P0225's self-rounding ALG
`withAlgG … ρ⋆` (on runs with few active copies), so the regret analysis has to be about `withAlgG`, not P0212's
`withAlg`. P0227's statement is for `withAlg` and does not apply to `ρ⋆` (which reads the round's draw and loss bit).
This PR states it for `withAlgG` with any `ρG : AState ι → Finset ι → Option ι → Bool → ℝ`. As in P0231 (P0220 for
`withAlgG`), the proofs are P0227's with P0225's run lemmas (`sA_k`, `cuR_eq`, `AR_eq`, …) and P0231's `sAA`, `drawQ`
in place of P0212's / P0220's; P0220's perturbation-free lemmas (`floor_div_le`, `runSum_pre_gen`,
`sum_wR_exploit_factor`) are reused, not restated. P0227 is the special case `ρG = fun σ V _ _ => ρr σ V`
(P0225's `withAlg_eq`, by `rfl`).

**Proved (`Pool/P0237/HTrue.lean`).** P0227's declarations for `withAlgG P η L N G γ wE ρG`: `σs`, `Vs`, `bitc`,
`ARc`, `mA`, `vA`, `DT`, `sum_mul_ixA`, `ixA_nonneg`, `ixA_le_den`, `σs_k_le`, `sum_draw`, `lbar`, `lbar_mem`,
`aPol_eq`, `ARc_eq`, `ARc_sq`, `mA_eq`, `vA_eq`, `supp`, `Ey_le`, `Ey_ge`, `pmarg_le_one`, `mA_eq'`, `mA_le_one`,
**`aPol_sub_mA_le`**, **`vA_le`**, `ARc_nonneg`, **`DT_step`**, **`prob_not_goodHT`**, `ARc_pre`, `aPol_pre`,
`slack`, **`htrue_run`**, **`slack_le`**, `supp_le`, `shift_learner` — same statements with `withAlg … ρr`
replaced by `withAlgG … ρG` and P0212's `AR` by P0225's.

**Tests (`Pool/P0237/Tests.lean`).** P0227's tests on P0194's instance `par`, now with P0225's self-rounding rule `ρ⋆`
(`ε = 1/2`): `bound9`; **`good_nonempty`** (by `prob_not_goodHT` at `T = 2`, `κ = 1/2`, `Lc = 5`, some coin prefix
lies in the good event; derived, not assumed); `htrue_on_good_path` (instantiation only: at `T = 2` the inequality
holds on every path); `slack_round0` (instantiation of `slack_le` and `supp_le`); `slack_round0_small` (with
`N = G = 100`, `γ = 1/100`, `κ = 1/1000`: slack at round 0 is `< 1`).

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
(no issues)

## Decision: withdrawn — withdrawn by the author