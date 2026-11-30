# P0182: lemma — Design Z's walk data satisfy P0135's walk hypotheses HypB (P0166's component C6): from per-opportunity forced runs with any cover data and any retirement rule, the outcome "retired first ⇒ (b″)-end at e with the copy's thread after the inheritance at e; removed first ⇒ covered at e; else bad" meets every HypB field (no free records); instance for P0156's zRun, where a bad walk point is exactly P0164's counted event

Status: withdrawn; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: Design Z's walk data satisfy P0135's walk hypotheses HypB (P0166's component C6): from per-opportunity forced runs with any cover data and any retirement rule, the outcome "retired first ⇒ (b″)-end at e with the copy's thread after the inheritance at e; removed first ⇒ covered at e; else bad" meets every HypB field (no free records); instance for P0156's zRun, where a bad walk point is exactly P0164's counted event
tags: walk, design-z, upper-bound, pool
depends: P0065, P0086, P0135, P0156, P0164, P0166

**Limitations up front.**
- Deterministic and combinatorial. It proves the walk hypotheses of P0135 for Design Z's walk data; no certificate,
  no probability, no regret bound.
- The instance is P0156's one-slot-per-unit `zRun`. The generic theorem `hypB_zOut` takes arbitrary per-opportunity
  cover data and retirement predicates, so it should also give the instance for P0176's per-thread `dzRun` (in review
  at the time of writing) once its pools are identified with P0065's `tpools` on its own data (as P0156's
  `gRun_pools_eq` does for `zRun`); that instance is NOT here.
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
- `Pool.P0182.next_grid`: with `Bt (D-1) = 1`, `P0135.next D Bt e = .grid e (canon e)`.
  `Pool.P0182.zOut_ne_bev_of_noRet`, `Pool.P0182.zOut_offgrid`: small structural facts.
- Instance: `Pool.P0182.zW` uses, for opportunity `(τ, r)`, P0164's forced copy-last run `zForced` (`zRun` with
  `forceS ωs c`, `forceF K φ c`, `occLast s c`), its own data `zData` (P0156's `gChat`) and retirement = membership in
  the run's `aux`. `Pool.P0182.alive_iff_zForced` (P0065's `Alive` on that data = membership in the run's pools, by
  `gRun_pools_eq`); `Pool.P0182.hypB_zW`; `Pool.P0182.zW_bad_evict`: a bad walk point satisfies
  `evict … = none` for its forced run, i.e. exactly the hypothesis `hev` of P0164's `bad_leZ`, so P0164/P0170's count
  bounds the number of bad walk points; `Pool.P0182.zW_bev`, `Pool.P0182.zW_cov` restate the meanings in terms of the
  run's pools and retired set.

**Tests** (`Tests.lean`): `hypB_zW` on P0065's two-thread example (four copies, horizon 2) for every retirement rule
and slot sequence (the hypotheses are satisfiable); `next_grid` on it; a negative control (with no retirement there
is no (b″) point); an off-grid point is `bad`.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md title ('a bad walk point is exactly P0164's counted event')
Problem: zW_bad_evict proves only one direction: bad ⇒ evict … = none. The converse is false. A copy that is retired by (b″) but never removed by T has evict = none (counted by P0164), yet its walk outcome is bev, not bad. So bad points are a SUB-event of P0164's counted event. That is the direction a count needs, and the body states it correctly ('satisfies evict … = none … i.e. exactly the hypothesis hev of P0164's bad_leZ, so P0164/P0170's count bounds the number of bad walk points'). But 'exactly' in the title reads as an equivalence. Suggest 'every bad walk point is one of P0164's counted events'.

### Issue B1 (reviewer B, severity minor)
Location: ZWalk.lean / zW and zW_bad_evict (docstring 'Bad walk points are P0164's bad opportunities'; module header 'a bad walk point is exactly P0164's counted event')
Problem: zW uses the forced copy-last run for EVERY grid opportunity, sampled or not. So a sampled copy (ωs (cstar r τ) = true) that its forced run never evicts is a bad walk point. P0164's count_bad_Z counts only opportunities with ωsC … (cstar j a) = false: its set is {Bt j ∣ a ∧ ωsC … = false ∧ evict … = none}. zW_bad_evict gives evict = none, which is the third conjunct only. So the bad walk points of zW are P0164's counted event only at unsampled opportunities; bad points at sampled opportunities are not bounded by P0164/P0170. P0086's evW avoids this by following the actual run for sampled copies, where never-removed gives cov T rather than bad. The downstream assembly therefore needs either a separate count of sampled opportunities (e.g. E[#sampled grid opportunities] via ps), or walk data that treat sampled copies as in P0086. As written, 'exactly' overstates what is proved. Either state the restriction (bad and unsampled ⇒ P0164's event) or adjust zW for sampled copies.

### Issue B2 (reviewer B, severity major)
Location: PR.md title ('a bad walk point is exactly P0164's counted event') and 'What is proved' (zW_bad_evict: 'exactly the hypothesis hev of P0164's bad_leZ, so P0164/P0170's count bounds the number of bad walk points'); ZWalk.lean header and zW_bad_evict docstring
Problem: Overclaim. P0164's bad_leZ has two hypotheses, hc : ωs (cstar j a) = false (copy unsampled) and hev. count_bad_Z's counted set is {Bt j ∣ a ∧ ωsC … (cstar j a) = false ∧ evict … = none}. zW uses the forced copy-last run at EVERY opportunity, so a sampled copy whose forced run never evicts it is a bad walk point. zW_bad_evict yields only hev, so such points are neither P0164's counted event nor bounded by P0164/P0170. P0086's evW handles sampled copies through the actual run, where never-removed gives cov T, not bad. Fix one of three ways: (i) narrow the title and text to 'a bad walk point at an unsampled opportunity is P0164's counted event'; (ii) add the unsampled hypothesis and list the sampled bad points as a separate open count (e.g. bounded by E[#sampled opportunities]); or (iii) change zW to follow the actual run for sampled copies, as P0086 does, and prove HypB for that.

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0182/Tests.lean
Problem: No positive control for the bev and cov branches: no concrete run is shown in which zW (or zOut) actually returns bev e j or cov e. The tests only show that HypB's hypotheses are satisfiable and that bev is impossible without retirement, so they do not exhibit the classification on a non-degenerate outcome (e.g. P0156's always-retire rule on its one-copy test run, giving bev 1 _).

### Issue C2 (reviewer C, severity major)
Location: PR.md title ('where a bad walk point is exactly P0164's counted event') / Pool.P0182.zW_bad_evict
Problem: Overclaim in the title. zW_bad_evict proves one implication only, bad ⇒ evict … = none, and the converse fails: a forced copy that retires at e ≤ T and stays in a pool until T is counted by P0164 (evict = none) but its walk outcome is bev e _, not bad. So the bad walk points are a SUBSET of P0164's counted events, which is all the walk needs, since P0164's count then upper-bounds them. Suggested fix: 'every bad walk point is one of P0164's counted events (so P0164/P0170 bound their number)'.

### Issue C3 (reviewer C, severity minor)
Location: Pool/P0182/Tests.lean
Problem: (from step 1) No positive control exhibiting a concrete bev or cov outcome; the tests show only satisfiability of the hypotheses and the no-retirement negative control.


## Decision: withdrawn — withdrawn by the author