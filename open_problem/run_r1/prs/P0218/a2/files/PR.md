type: lemma
title: P0186's record upper tail hup (on recD/recAux; widV width, and P0186's exact length-only form under a rate floor) for P0194's per-thread process, for sampled copies (actual run) AND unsampled copies (their forced runs, P0197's lastLay update with forced bits, identified as P0194 processes with layout lastLay c): given P0203's good event and no overflow in the record's run, Σ_{[E c,e)} incrOf(recD c) ≤ Σ ℓ + widV(Σ 1/x_{curT c}, max(1, max 1/x), L) for every e ≤ T with the copy not retired in its record's run; all these good events hold at once with probability ≥ 1 − 2|ι|·2(T+1)²e^{−L}
tags: concentration, certificate, threads, upper-bound
depends: P0203, P0208, P0186, P0207, P0197, P0168, P0194, P0191, P0176, P0156, P0065, P0158

**Why.** P0186's covered-record and (b″)-record certificates (`cov_cert_mix`, `bev_cert_mix`) take the record copy's
upper tail `hup` on the RECORD data `recD` while the copy is not retired in its record's run (`recAux`). For a sampled
copy this is the actual run. For an unsampled copy it is its forced run (P0168's `fRun`). P0208 (merged, mine)
covers only the actual run, for active rounds, and lists the forced-run union and the `recD` bridge as open. Here both
are done for P0194's process, with P0197's choice of forced-run update (`U c` = P0176's `dzUpd` with the copy-last
layout `lastLay c`, `A0 = ∅`; P0197's `coup_dz` couples it with the `sortLay` run).

**Proved (kernel-checked), `Pool/P0218/RecUp.lean`.**
- `Pool.P0218.withLay`, `Pool.P0218.lastLay_mem`, `Pool.P0218.PL` (abbrev): P0194's parameters with the layout
  `lastLay c`.
- `Pool.P0218.sB_PL`, `Pool.P0218.Bh_PL`, `Pool.P0218.rhD_PL`: BASE's state and estimate, hence rule (b″), do not
  depend on the layout.
- **`Pool.P0218.fRun_eq`**: P0168's forced run of `c` (update `dzUpd … (lastLay c)`, forced bits `forceS ωs c`,
  `forceF φ c`) is the pool of P0194's process with parameters `PL c` and the forced bits. So P0203 applies to it.
- `Pool.P0218.datOf` (abbrev): the pool data of a P0194 process.
- **`Pool.P0218.incr_zero`**: a copy that is neither retired nor a start-pool member gains nothing in a round. The
  layout places only members, so no slot shows it (via P0203's `slotEst_eq_inc`).
- **`Pool.P0218.up_tail`**: on P0203's good event for `c` (horizon `T`) and if every round `< T` fits, for every
  `[a, e) ⊆ [0, T)` on which `c` is not retired, `Σ incrOf ≤ Σ ℓ + widV(Σ_{[a,e)} rS c, rmax1 (rS c) a e, L)`.
  Active rounds are bounded by P0203's `goodV_run`. Rounds where `c` is not a member contribute `0 − ℓ ≤ 0`
  (`incr_zero`).
- `Pool.P0218.not_aux_entry`: a copy is never retired at its entry round (P0207's `dz_E_lt_of_mem_aux`).
- **`Pool.P0218.hup_rec`**: P0186's `hup` for P0194's process, in P0186's shape (`recD`, `recAux` with P0197's `U`
  and `A0 = ∅`) EXCEPT the width. Here the width is P0158's `widV(Σ_{[E c, e)} 1/x_{curT c}, rmax1, L)`, which depends
  on the copy's thread path. It is not a single length-only `W (e − E c)` as in P0186.
  Hypotheses: P0203's good event and no overflow in the actual run if `ωs c = true`, or in the forced
  run of `c` if `ωs c = false`. The width is `widV(Σ_{[E c, e)} 1/x_{curT c}, rmax1, L)`.
- **`Pool.P0218.hup_len`**: P0186's `hup` in its EXACT form. The width is one length-only function
  `W(m) = 2√(L·m/xmin) + 2L/xmin`, uniform over copies, under a rate floor `x_j ≥ xmin ∈ (0, 1]`. It majorizes
  `hup_rec`'s width by P0208's `widV_le_len`. `Pool.P0218.Wlen_mono_nonneg`: this `W` is monotone and nonnegative
  (P0186's `hWm`, `hW0`). It uses the smallest rate, so it is large for records in the finest threads. A thread-aware
  length-only majorant (P0208's `widV_le_sqrt_occ` with P0171's occupancy bound) is not given here.
- `Pool.P0218.wR_PL`, `Pool.P0218.wgt_PL`: the forced run has the same coin law.
- **`Pool.P0218.prob_not_goodRec`**: over P0194's round coins, the good events of all copies in the actual run and of
  every copy in its own forced run fail together with probability `≤ 2|ι|·2(T+1)²e^{−L}` (P0203's
  `prob_not_goodDS_all` and `prob_not_goodDS`, plus a union bound). Uses `LayOK` for `P.lay` and P0191's
  `layOK_last` for the forced runs.

**Tests (`Pool/P0218/Tests.lean`).**
- `Pool.P0218.Tests.hup_rec_parL` (positive control, every hypothesis discharged): on P0203's instance `parL` with
  the copy sampled, horizon `T = 1`, `L = 2`, record `[0, 1)`. Uses P0208's deterministic good event `goodV_parL`
  and `fits_parL`.
- `Pool.P0218.Tests.hup_rec_forced` (positive control of the FORCED-RUN branch, copy unsampled, `ωs = false`): the
  forced run's good event (`Pool.P0218.Tests.goodV_PL`, deterministic when `L > T`, via
  `Pool.P0218.Tests.abs_DS_le_PL` and P0203's `incrV_DS` for `PL parL 0` with P0191's `layOK_last`) and P0208's
  `fits_parL` discharge `hgF`, `hfF`. `Pool.P0218.Tests.hup_len_forced`: `hup_len` instantiates on the same branch with
  `xmin = 1/2`. Both use horizon `T = 1`, where the conclusion is easy; they show joint satisfiability.
- `Pool.P0218.Tests.goodRec_parL`: `prob_not_goodRec` instantiates on `parL`.
- `Pool.P0218.Tests.retired_gains` (negative control for `incr_zero`'s not-retired hypothesis): on P0194's instance,
  after a slot round 0 the copy is retired at round 1 (P0194's `retire_fires`), and its data then grow by the fake
  `1` (P0207's `dz_incr_retired`), not `0`.

**Limitations (stated up front).**
- **No overflow is a hypothesis** for the actual and the forced runs (`Fits` at every round `< T`). Its probability
  is not bounded here.
- The thread-aware width needs care. `hup_rec` keeps the copy- and interval-dependent `widV` form. Only the rate-floor
  majorant (`hup_len`) gives P0186's exact length-only form, and it is not thread-aware. P0186's `W` must also cover
  `hlo` (P0208's `hlo_len` uses the same `W`).
- Sampling/filter bits are fixed. The bound is over the round coins only.
- Tests use only a one-copy instance at horizon `T = 1` (both branches). They show joint satisfiability, not a
  large-horizon behaviour.
- The good events are for horizon `T`. P0186's `ActHyp` quantifies over all intervals; the horizon restriction
  (P0208's narrowing) still applies to `hlo` there.
