type: lemma
title: From P0186's per-run walk bound to P0185's bad count (Design Z per-thread process, P0166's C9 glue): mixed bad epoch starts are unsampled never-evicted opportunities, P0186's coupling hypothesis holds for P0176's dzRun, and E[right-hand side of run_bound_mix] ≤ NE·a₀ + M·Kb for any bound Kb on P0185's expected count (e.g. its closed form), when every level weight Bt_{j−1}·a_j and c is ≤ M
tags: assembly, counting, walk, upper-bound
depends: P0186, P0185, P0176, P0168, P0164, P0135, P0065, P0048, P0097

**Limitations up front.**
- **Only the walk's right-hand side.** This PR bounds the EXPECTATION of the right-hand side of P0186's
  `run_bound_mix`. P0186's per-run bound holds only on paths where its concentration hypotheses (`ActHyp`, `hup`,
  `hrule`) hold. Bounding the probability of the other paths and combining the two are not done here.
- **Crude level weights.** The level weights are bounded by one constant `M`, so the expected bad count is
  multiplied by the largest weight. A level-by-level count would be sharper. P0185 counts all levels together.
- The coin law is P0082's array (any weights `p ∈ [0,1]`, e.g. P0091's `pC`) times independent unit coins (P0176's
  `wU`, summing to 1), as in P0185. The comparator copies `cstar` must satisfy `E (cstar j a) = a` on the grid.

## Why

P0186 (merged) bounds `Σ(Atrue − g − V)` per run by `T·a₀ + Σ_j Bt_{j−1}·nBadB_{j−1}·a_j + nBadB_{D−1}·c`. Here
`nBadB` counts epoch starts whose MIXED outcome (P0186's `outMix`) is bad. P0185 (merged) bounds the expected number
of unsampled opportunities that are never EVICTED in their forced copy-last `dzRun` (P0065's `evict … = none`).
This PR connects the two counts and instantiates P0186's coupling hypothesis for `dzRun`.

## Proved (`Pool/P0197/Bridge.lean`)

Generic (any P0156 `gRun`):
- `Pool.P0197.outA_ne_bad`: an actual-run outcome (P0186's `outA`) is never `bad`.
- **`Pool.P0197.outZ_bad_evict`**: a bad forced outcome (P0168's `outZ`) means the forced copy is never evicted
  before `T` (`evict … = none` on the forced run's own data). Proof: the removal time `remT` is `none`, and
  P0168's `fRun_pools` identifies the two notions of being in no pool.
- **`Pool.P0197.nBadB_le`**: the level-`j` mixed bad epoch starts are among
  `{a < T : Bt j ∣ a, cstar j a unsampled, evict … = none}`.
- `Pool.P0197.walkRHS_le`: suppose `Bt (j−1)·a j ≤ M` for `1 ≤ j < D`, `c ≤ M` and `M ≥ 0`. Then the right-hand side of
  `run_bound_mix` is `≤ T·a 0 + M·Σ_{j<D} nBadB j`.
- `Pool.P0197.sum_card_filter_eq`: level sums of filtered counts equal the count over `Fin D × Fin T`.

For P0176's per-thread process:
- **`Pool.P0197.coup_dz`**: P0186's `Coup` holds for `dzRun`. The actual run is the entry-order run (`sortLay`),
  and an unsampled copy's run is its forced copy-last run (`lastLay`). Proof: P0176's `dz_forced_erase` with
  `dz_free_eq`.
- **`Pool.P0197.exp_walkRHS_DZ`**: assume every level weight is `≤ M` and `Kb` bounds P0185's expected count. Then
  over P0082's coin array and independent unit coins,
  `E[right-hand side of run_bound_mix for dzRun's mixed outcomes] ≤ NE·a 0 + M·Kb`.

## Tests (`Pool/P0197/Tests.lean`)

- Composition (`example`): on P0185's second test instance (`ι = Fin 2`, `D = 1`, one thread of 53 slots at rate
  1/106, one round per unit, `ps = 1`, `q = 0`), `exp_walkRHS_DZ` applies with `Kb` = P0185's
  `count_bad_DZ_closed`. This is an instantiation check only.
- Multi-level controls for `walkRHS_le` (`D = 2`). The instance has `Bt 0 = 2`, `Bt 1 = 1`, `T = 4` and every
  epoch start bad, so the bad counts are nonzero at both levels: `Pool.P0197.Tests3.nBad0` (= 2) and
  `Pool.P0197.Tests3.nBad1` (= 4).
  - `Pool.P0197.Tests3.multi_level` (positive control): with `a ≡ 1`, `c = 1`, `M = 2`, the right-hand side is 12
    and the bound is 16.
  - `Pool.P0197.Tests3.weight_needed` (negative control): with `M = 1`, below the level weight `Bt 0·a 1 = 2`, the
    conclusion fails (12 > 10).
- `Pool.P0197.Tests.sampled_mixed_not_bad` (control). At horizon 0 the forced outcome (P0168) of a sampled copy is
  `bad`, while its mixed outcome is not. So only unsampled copies enter the count, as `nBadB_le` states.
