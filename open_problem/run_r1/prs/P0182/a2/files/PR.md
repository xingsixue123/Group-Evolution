type: lemma
title: Design Z's walk data satisfy P0135's walk hypotheses HypB (P0166's component C6): from per-opportunity forced runs with any cover data and any retirement rule, the outcome "retired first ⇒ (b″)-end at e with the copy's thread after the inheritance at e; removed first ⇒ covered at e; else bad" meets every HypB field (no free records); instance for P0156's zRun, where every bad walk point at an UNSAMPLED opportunity is one of P0164's counted events (bad walk points at sampled opportunities are not bounded here)
tags: walk, design-z, upper-bound, pool
depends: P0065, P0086, P0135, P0156, P0164, P0166

**Limitations up front.**
- Deterministic and combinatorial. It proves the walk hypotheses of P0135 for Design Z's walk data; no certificate,
  no probability, no regret bound.
- The instance is P0156's one-slot-per-unit `zRun`. The generic theorem `hypB_zOut` takes arbitrary per-opportunity
  cover data and retirement predicates, so it should also give the instance for P0176's per-thread `dzRun` (in review
  at the time of writing) once its pools are identified with P0065's `tpools` on its own data (as P0156's
  `gRun_pools_eq` does for `zRun`); that instance is NOT here.
- Bad walk points are bounded by P0164/P0170 only at **unsampled** opportunities. `zW` uses the forced copy-last run at
  every grid opportunity, also where the comparator's copy is sampled in the actual run; there a bad walk point is
  not one of P0164's counted events, and its count (e.g. by the expected number of sampled opportunities, or by
  following the actual run for sampled copies as P0086's `evW` does) is NOT done here. Also, "bad ⇒ P0164's event"
  is one direction only: a copy retired by (b″) but never removed is counted by P0164 and has walk outcome `bev`.
- Retirement and covers are evaluated at unit ends, with unit = finest epoch (`Bt (D-1) = 1`, P0166 §1.1). Under that
  convention P0135's walk never visits a free position (`next_grid`), so the free-copy outcome function is the
  constant `bad`.

**What is proved** (`ZWalk.lean`).
- `Pool.P0182.zOut`: walk data `t τ r` from per-opportunity runs of P0065's threaded process: run `(τ, r)` has cover
  data `C τ r`, sampling bits `ωs τ r`, filter bits `φ τ r` and a retirement predicate `ret τ r u x`. For the copy
  `c = cstar r τ`: if `c` retires at a first boundary `e ∈ (τ, T]` and is in some pool at every boundary of `(τ, e]`,
  the outcome is `bev e (curT c e)`; otherwise, if `c` is in no pool at some boundary of `(τ, T]`, it is `cov` of P0086's
  removal time `actEv`; otherwise `bad`. Off the grid it is `bad`.
- `Pool.P0182.hypB_zOut`: if `BtHyp D Bt`, `Bt 0 ∣ T`, `cstar` enters thread `j` at `a` (`E`, `thr0`) and is sampled in
  its own run (`ωs a j (cstar j a) = true`), then `HypB D T Bt zOut (fun _ => .bad)` holds. The cover fields come from
  P0086's `actEv_spec` (P0065's `removal_hyp`). For a (b″)-end `bev e j`: `τ < e ≤ T`, `j ≤ r`
  (`curT_le_thr0`), and no boundary `m ∈ (τ, e]` of a level `i < j` exists (`curT_le_canonT`, `canonT_le_of_dvd`).
- `Pool.P0182.zOut_bad`: a bad grid point's copy is in some pool at every boundary of `(τ, T]`.
  `Pool.P0182.zOut_bev`: a (b″)-end has the copy present on `(τ, e]`, retired at `e`, not retired before `e`, and
  `j = curT c e`. `Pool.P0182.zOut_cov`: a covered point has the copy absent at `e`, present on `(τ, e)`, and not retired
  on `(τ, e)` (so its cover data on the record are real, not P0156's fake retirement data).
- `Pool.P0182.zOut_eq_bev_of`, `Pool.P0182.zOut_eq_cov_of`: the converses (an outcome is `bev e (curT c e)` when the copy
  first retires at `e` and is present on `(τ, e]`; it is `cov e` when the copy is absent at `e`, present on `(τ, e)` and
  not retired on `(τ, e)`).
- `Pool.P0182.next_grid`: with `Bt (D-1) = 1`, `P0135.next D Bt e = .grid e (canon e)`.
  `Pool.P0182.zOut_ne_bev_of_noRet`, `Pool.P0182.zOut_offgrid`: small structural facts.
- Instance: `Pool.P0182.zW` uses, for opportunity `(τ, r)`, P0164's forced copy-last run `zForced` (`zRun` with
  `forceS ωs c`, `forceF K φ c`, `occLast s c`), its own data `zData` (P0156's `gChat`) and retirement = membership in
  the run's `aux`. `Pool.P0182.alive_iff_zForced` (P0065's `Alive` on that data = membership in the run's pools, by
  `gRun_pools_eq`); `Pool.P0182.hypB_zW`; `Pool.P0182.zW_bad_evict`: every bad walk point satisfies
  `evict … = none` for its forced run (one direction; the converse fails, see the limitations);
  `Pool.P0182.zW_bad_unsampled`: at an unsampled opportunity (`ωs (cstar r τ) = false`) a bad walk point satisfies the
  three conditions of P0164's counted set (grid point, unsampled, `evict … = none`), so there P0164/P0170's count
  bounds the bad walk points; `Pool.P0182.zW_bev`, `Pool.P0182.zW_cov` restate the meanings in terms of the
  run's pools and retired set.

**Tests** (`Tests.lean`): `hypB_zW` on P0065's two-thread example (four copies, horizon 2) for every retirement rule
and slot sequence (the hypotheses are satisfiable); `next_grid` on it; a negative control (with no retirement there
is no (b″) point); an off-grid point is `bad`. Positive controls on a concrete run (one copy, `D = 1`, `K = 0`
merge rounds, so merges never remove): a sampled copy retiring at boundary 1 gives `bev 1 _` (`alive_one` computes its
presence); an unsampled copy (degenerate: it never enters) gives `cov 1`. A cover with an actual removal by a filter
chain is not exhibited.
