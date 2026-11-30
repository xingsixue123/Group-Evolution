type: lemma
title: P0211's concentration hypothesis hconc discharged for P0194's per-thread process: on P0203's slot good event and P0216's B̂ good event (prefix of length T), a copy active with every thread fitting on [E x, m), m ≤ T, has true gap since entry ≤ P0211's estimated gap + slot width + B̂ width; hence P0209's check hypothesis (true gap at a check boundary m < b of its active window [E x, b) ≤ Λ + both widths); pathwise, no probability bound or expectation here
tags: concentration, threads, process, upper-bound
depends: P0194, P0203, P0207, P0211, P0216, P0156, P0158

**What it is.** One step of P0166's C9 (probing part) for the per-thread process P0194 on dzRun. P0211 proved that
rule (b″) did not fire (`Pool.P0211.estGapD_lt`) and that a concentration hypothesis `hconc` (true gap since entry ≤
estimated gap + W) gives the check bound (`Pool.P0211.check_le`). This PR discharges `hconc` with the two merged
concentration results for P0194's round coins: P0203 (slot data of a copy) and P0216 (BASE's estimate B̂). It is the
`hcheck` input of P0209's pathwise probing bound `Pool.P0209.probe_totalD_le`.

**Declarations.**
- `Pool.P0219.estGapD_eq`: P0211's `estGapD x m` (pool estimates at round `m`) equals the realized data history since
  entry (P0156's `gChat`, frozen estimates via `gEst_frozen`) minus `B̂` since entry, for `E x ≤ m`.
- `Pool.P0219.conc_good`: on `GoodV` of P0203's `DS` for copy `x` and `GoodV` of P0216's `DB` (both on `pre P ω T`), if
  `x` is active and `Fits` holds at every round of `[E x, m)` with `E x ≤ m ≤ T`, then
  `Σ_{t∈[E x,m)} (ℓr t x − bPol t) ≤ estGapD x m + widV(Σ_{[E x,m)} rS x, rmax1 …, L) + widV(Σ_{[E x,m)} cB, rmax1 …, L)`.
  Proof: P0203's `goodV_run` on `[E x, m)` (gate true on the whole window) telescopes to data − loss; P0216's
  `goodB_run` gives B̂ − bPol; combine with `estGapD_eq`.
- `Pool.P0219.check_bound`: if `x` is active on `[E x, b)` with `b ≤ T`, threads fit on `[E x, m)`, `E x < m < b` and
  `Bmin ∣ m`, then the true gap since entry is `≤ Λ x (m−1) + (the two widths at m)` (P0211's `check_le` fed with
  `conc_good`).
- Tests (`Pool.P0219.Tests`): `estGap_at_entry` (positive control: `estGapD` at the entry round is 0) and
  `conc_good_instance` (the statement instantiates on P0203's test instance `parL`).

**Limitations.** Pathwise: the good events are hypotheses; their probabilities are bounded by
`Pool.P0203.prob_not_goodDS_all` and `Pool.P0216.prob_not_goodB`, not combined here. The widths are interval-scale
(Σ over `[E x, m)` of `1/x_{curT}`, resp. `cB`), not uniform in the copy. No bound on the probing term itself, no
expectation, no fit probability. A follow-up (waiting for P0215) plugs this into P0209 together with P0215's active
interval and the rate identity on fitting rounds, and bounds the remaining credit term with P0162.
