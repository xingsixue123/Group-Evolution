type: lemma
title: A concrete ALG for P0194's round-level process (P0166's C8 instance): P0089's dyadic sleeping Hedge over the active copies and BASE's meta-arm, run in LEARNER time (exploitation rounds), drawing from P0179's 1/N-rounding, fed grid-rounded IX estimates; pathwise, the learner inequality in the FORM of P0186's hL (copies) and hLB (meta-arm), in real time, in P0138's variance form, on intervals inside [0, T] with T ≤ 2^L, given presence at the exploitation rounds (instantiating ActHyp, the PresAct ⇒ presence bridge and the extension past T are NOT done); infinite-state learner, no probability
tags: learner, design-z, hedge, upper-bound
depends: P0194, P0089, P0138, P0179, P0134, P0186

**Limitations first.**
- The learner state `AState ι` stores real-valued sequences (losses, presence flags, perturbations by learner
  time): it is NOT finite. P0201's machine needs a finite `σA`; a finite-state twin with the same draws (P0102-style:
  integer grid losses, floor-rounded normaliser, whose perturbation is exactly what the rule `ρr` provides here) is
  not done.
- Deterministic and pathwise. No IX concentration (`hIX`, `hIXB`), no `htrue` (true policy loss vs the learner's
  estimated loss), no bound on `Σ VR`.
- **Parameters are not tied to the process.** `withAlg` takes the IX factor `wE`, the grid `G` and the draw grid `N`
  as free arguments. They are intended to be `wE = P.wE` (P0194's exploitation weight; the unrounded estimate is
  unbiased only then), `G ≥ 1` and `N` P0194's draw grid. Nothing enforces this. With `G = 0` every IX estimate is
  `0`, and `learner_hyp` then holds about all-zero data. For `G ≥ 1`, `Pool.P0212.ixA_grid` shows that the drawn
  expert's estimate is below its unrounded IX value by less than `1/G` per exploitation round. This is a downward
  bias that a downstream `htrue`/IX bound must pay. It is not bounded here.
- **Not P0186's `ActHyp` fields.** `learner_hyp` holds only on intervals with `s' ≤ T ≤ 2^L` (`AR`, `VR`, `cuR` are
  horizon-`T` objects read from the learner state at `T`). Its presence hypothesis is membership in P0194's
  `active` set at the exploitation rounds of the interval, not P0186's `PresAct` on the pool run. Three steps are
  left downstream: the bridge `PresAct ⇒` this presence, the instantiation `A := AR`, `cI := cuR`, `V := (η/2)·VR`,
  and the extension to intervals beyond `T`. `hLB` (meta-arm, `f = none`, always present) needs only the last two.
- `AR`/`VR` use the Hedge marginal BEFORE P0179's rounding, while ALG plays the rounded law `ptA`. The played-loss
  rounding term (P0179) is not bounded here.

**Why.** P0194 (merged) leaves ALG abstract (`σA`, `draw`, `updA`, updated only on exploitation rounds). P0186's
per-run walk bound consumes, for the actual run, the learner hypotheses `hL` (ALG within `α + Σ V` of the IX data of
every copy on every interval where it is active) and `hLB` (same against BASE's meta-arm). P0089/P0138 prove them
for a sleeping Hedge in its own time; P0194's ALG cannot see the round index (it is not updated on BASE or slot
rounds), so the learner runs in learner time, and sums are reindexed.

**Definitions (`Pool/P0212/Alg.lean`, `Pool/P0212/Proc.lean`).**
- `Pool.P0212.AState` (learner time `k`, losses `c`, presence `pr`, perturbations `ρ` of learner times `< k`),
  `presOf V` (meta-arm `none` always present, copy `some x` iff `x ∈ V`), `prAt`, `pmarg` (marginal over experts of
  P0089's `pprob` with uniform prior, dyadic specialists `Spec (Option ι) L`, at the current learner time),
  `ptA` (P0179's rounding, missing mass on `none`), `drawA` (P0179's coin realization), `ixA` (IX estimate of the
  drawn expert, `⌊G·bit/(wE·(p̃+γ))⌋₊/G`, zero for the others), `updA`, `s0A`.
- `Pool.P0212.withAlg P η L N G γ wE ρr : ParD n ι`: P0194's parameters with this ALG.
- `kE` (number of exploitation rounds before `u`), `gE` (exploitation flag), `SF` (learner state at the horizon),
  `prF`, `Ap`, `Vp` (P0089's `palgLoss`/`palgVar` on the horizon data, learner time), `cuR`, `AR`, `VR` (the same in
  real time, zero off exploitation rounds).

**Proved.**
- `pmarg_eq_zero`, **`drawA_mem`** (only active copies or the meta-arm are drawn: P0194's `draw_mem`),
  `pmarg_nonneg`, `pmarg_sum` (a distribution before learner time `2^L`), `drawA_eq` (then the draw is P0179's
  `draw`, so under a uniform coin it has law `ptA`, by P0179's `prob_draw`).
- `kE_succ`, `sA_k` (ALG's learner time is `kE`), `sA_frozen` (written data never change), `sA_c_nonneg`,
  `sA_ρ_bound`, `sA_written` (what an exploitation round writes).
- `Pool/P0212/Reindex.lean`: `cntF`, `cntF_succ`, `cntF_mono`, `cntF_lt_of_flag`, **`sum_flag_reindex`**
  (`Σ_{u∈[s,s')} [g u]·F(cnt u) = Σ_{t∈[cnt s, cnt s')} F t`), `exists_flag`.
- **`Pool.P0212.learner_hyp`**: for every expert `f` present at every exploitation round of `[s, s')`, `s' ≤ T ≤ 2^L`,
  `Σ_{[s,s')} AR ≤ Σ_{[s,s')} cuR f + (2L+1)(log|Spec| + 2δ·k_T)/η + (η/2)·Σ_{[s,s')} VR`. This is P0138's
  `hedge_interval_hyp_var` in learner time on `[kE s, kE s')`, reindexed. With `f = some x` it has the form of
  P0186's `hL`, with presence = activity at the exploitation rounds. With `f = none` it has the form of `hLB`.
  Neither `ActHyp` field is instantiated here (see Limitations).
- **`pprob_round`** (at an exploitation round `u < T`, P0089's distribution on the horizon data at learner time `kE u`
  IS the learner's actual play distribution at `u`), **`cuR_eq`** (the data are that round's IX estimates of the
  actual draw), **`AR_eq`**, **`VR_eq`** (the learner's loss and second moment are its Hedge marginal, before P0179's rounding,
  against the round's IX data), `sum_spec_marg`.
- **`Pool.P0212.ixA_grid`**: for `G ≥ 1`, the drawn expert's grid-rounded estimate lies in `(e − 1/G, e]`, where `e` is
  its unrounded IX value.

**Tests (`Pool/P0212/Tests.lean`).** `pmarg_meta_only` (positive: with no active copy all mass is on the meta-arm),
`draw_inactive` (negative: an inactive copy is never drawn), `ix_not_drawn` (negative: an undrawn expert's IX
estimate is 0), `reindex_unit` (flags at rounds 1, 3 occupy learner times 0, 1), an `example` instantiating
`learner_hyp` for the meta-arm on P0194's test instance `par` (`L = 0`, one round). Copy-expert tests on
`Pool.P0212.Tests.parA` (`par` with this ALG, `L = 1`, `wE = 1/4 = par.wE`, `G = 1`):
- `active0`: sampled copy 0 is active at round 0.
- An `example` applying `learner_hyp` to the COPY expert `some 0` on `[0, 2)`, horizon `T = 2 = 2^L`. Round 0 is
  an exploitation round (presence discharged by `active0`) and round 1 a BASE round (skipped by the reindexing).
- An `example` of `cuR_eq` at the exploitation round 0 for the copy.
- `AR_base_round`: the real-time learner data vanish on the BASE round.
