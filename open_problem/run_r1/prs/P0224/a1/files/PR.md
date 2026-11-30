type: lemma
title: htrue for P0212's ALG on P0194's process: the learner's true policy loss aPol is within widV((b−a)·Rm, Rm, Lc) + Σ bias of its estimated loss AR on every [a,b) ⊆ [0,T), outside an event of probability ≤ 2(T+1)²e^{−Lc} (Rm = (1+1/(Nγ))/wE; bias per round = #supp/N + #supp·(γ + 1/N) + wE/G: draw rounding, IX bias, grid rounding); plus the conditional mean of the learner's second moment VR ≤ #supp·(1 + 1/(4Nγ))/wE
tags: concentration, learner, design-z, upper-bound
depends: P0212, P0220, P0158, P0179, P0203, P0194

**Limitations first.**
- Fixed sampling/filter bits; probability over P0194's round coins (prefixes of length `T`, P0203's `nuD`), the run
  statement is pathwise on the prefix's good event. `T ≤ 2^L`, `G ≥ 1`, `0 < wE ≤ 1`, `wE = P.wE`.
- The width is at HORIZON scale only through the interval length `b − a` (P0158's tuned width
  `2√((b−a)·Rm·Lc) + 2Rm·Lc`); P0186's `htrue` asks one constant `Ψ` for all intervals, which is the value at
  `b − a = T` (monotone) plus `Σ_{u<T} biasR u`. That instantiation, and bounding `#supp` (the learner's support:
  active copies and the meta-arm) by the pool size, are not done here.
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
  `Σ_{[a,b)} aPol ≤ Σ_{[a,b)} AR + widV(Σ_{[a,b)} Rm, Rm, Lc) + Σ_{[a,b)} biasR`.
- Second moment: `VRp`, **`VR_eq_VRp`** (P0212's `VR`), **`meanV_le`** (`E[VRp | past] ≤ #supp·(1 + 1/(4Nγ))/wE`
  via P0179's `second_moment_le_scaled`).

**Tests (`Pool/P0224/Tests.lean`, P0194's instance `par` with P0212's ALG, `N = 2`, `G = 1`, `γ = 1`,
`wE = 1/4`).** `floor_below` (grid rounding from below), an `example` instantiating `incrV_DA` and
`prob_not_goodDA`, and an `example` applying `htrue_run` at `T = 2` with every hypothesis but the good event
discharged (joint satisfiability only).
