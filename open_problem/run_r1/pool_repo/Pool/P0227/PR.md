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
