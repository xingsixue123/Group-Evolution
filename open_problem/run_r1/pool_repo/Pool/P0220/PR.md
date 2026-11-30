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