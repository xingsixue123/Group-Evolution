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
