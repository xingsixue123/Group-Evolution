type: lemma
title: Interval-uniform Freedman bounds in P0092's coin model (both tails, all intervals, prefix-closed good event failing w.p. ≤ 2(T+1)²e^{−L}) and P0129's probing-cost bound with its good event discharged: E[probing cost] ≤ x·E[Λ(span) + wid(span) + 1] + x·T·2(T+1)²e^{−L}, wid(len) = 2√(c·len·L) + 2cL
tags: concentration, probes, coin-model, upper-bound
depends: P0092, P0100, P0115, P0129

**What this is.** A generic concentration lemma, plus its plug-in to P0129. No design is fixed. This is infrastructure:
it proves no regret bound by itself.

**Why.** P0129 bounds a probe's expected probing cost *given* a prefix-closed good event on which the probe's estimated
gap is within W of the true gap. Its docstring lists the event's probability as not done. The same event (P0117 §0's
event E: slot estimates and the reference's estimate within Freedman widths on every interval) is used by every
(b′)-type certificate in the P0108 → P0117 → P0131 line. It is also part of P0136's open step S4 (slot estimates, B̂,
uniformly over intervals). P0100 gives Freedman only for prefixes, and P0115's interval version is specific to P0095's
free-observation slots. This PR provides the generic interval version and closes P0129's hypothesis.

**Setting.** Coins `ω : Fin t → Z` are i.i.d. with law `ν` (P0092). `Pool.P0139.Incr ν D c` says that an error process
`D` (round `s` reads the coins of rounds `0..s`) is bounded above by `c`, has conditional mean 0, and has conditional
second moment `≤ c`. The constant `c` is used both as range and as variance proxy, which fits importance-weighted
estimates (`c = 1/x`).

**Results (all kernel-checked; standard axioms only).**
- `Pool.P0139.interval_tail`: for `b ≤ T`, `L > 0`, `c > 0`, the sum of `D` over the rounds of `[a, b)` on which a
  predictable gate is on (`Pool.P0139.gD`) is `≥ wid c L (b − a)` with probability `≤ e^{−L}`, where
  `Pool.P0139.wid c L len = 2√(c·len·L) + 2cL`. `Pool.P0139.interval_tail_neg` gives the lower tail when also
  `D ≥ −c`. Both come from P0100's `freedman_coins`, with κ tuned per interval length by P0115's `tune_le`.
- `Pool.P0139.Good D gate c L t ω`: on every interval `[a, b)` with `b ≤ t`, `|gated sum| < wid(b − a)`.
  `Pool.P0139.good_prefix` shows it is prefix-closed. `Pool.P0139.prob_not_good` shows it fails at the horizon with
  probability `≤ 2(T+1)²e^{−L}` (union bound over all intervals, both tails).
- `Pool.P0139.stt` / `Pool.P0139.span`: the first and last gated round and the length of the span between them.
  `Pool.P0139.abs_runSum_gS_lt` shows that on the good event the gated sum over all rounds `< t` is within `wid(span)`.
  So an item's width is the width of its alive span, measured from its first to its last alive round (dead holes inside count). The span stops growing once the item is dead for good, i.e. if it never becomes alive again.
  `Pool.P0139.runSum_gS_eq` (the gated sum equals the interval sum over any interval containing the span) and
  `Pool.P0139.span_le_succ` (the span is monotone) are the supporting lemmas.
- Instances. `Pool.P0139.incr_of_unbiased` covers the error `Y − μ` of an unbiased estimate `Y ∈ [0, c]` of a
  predictable mean `μ ∈ [0, 1]`, with `c ≥ 1`: it satisfies `Incr ν · c` and `Y − μ ≥ −c`. Examples are a slot estimate
  `ℓ·1[slot]/x` (`c = 1/x`) and the estimate of a policy loss from its own rounds of probability `q_B`
  (`c = 1/q_B`, P0136's B̂). `Pool.P0139.incr_sub` covers the difference of two such errors (e.g. probe estimate error
  minus reference estimate error), with constant `2(c₁ + c₂)`.
- `Pool.P0139.probe_cost_freedman`: take a P0129 probe with `HasRate ν P x`. Assume its estimated alive gap `est`
  equals its true alive gap plus the alive-gated sum of an error process `D` (`Incr` with constant `c`, `D ≥ −c`).
  Assume it stays alive only while `est < Λf(span)` (rule (b′)/(b″), any reference), with `Λf ≥ 0` monotone, and
  that P0129's freshness hypothesis holds. Then
  `E[Σ pc] ≤ x·E[Λf(span_T) + wid(span_T) + 1] + x·T·2(T+1)²e^{−L}`.
  It assembles P0129's `halive_of_rule` and `probe_cost_le` with the good event above. With `L = log(2T(T+1)²/δ)` the
  last term is `≤ x·δ`.

**Limitations.**
- **One lifespan per `Probe`.** `probe_cost_freedman` needs P0129's freshness hypothesis (the cumulative alive gap is
  0 whenever the probe becomes alive), and `est`, `ag` and `span` are cumulative from round 0. So the theorem covers a
  probe with essentially one lifespan. A probe that is evicted and re-enters with a nonzero past alive gap violates the
  freshness hypothesis, and its span would include the dead hole. Re-sampled probes need a fresh `Probe` object (one
  per entry), and a union over entries is not done here.
- Generic only. A design must still identify its estimates with these forms (`est` = true gap + gated error) and prove
  the hit-rate and freshness hypotheses. No design is instantiated here.
- `Λf` is a function of the probe's alive span only, matching P0117's Λ(D). A threshold that also depends on state (a
  per-thread bank Λ_j as in P0127/P0131/P0136) is covered only through an upper envelope `Λf(k) ≥ Λ(state, k)`, e.g.
  the coarsest thread's bank. The bound is then that envelope's, not per-thread.
- The union bound is over the intervals of one error process. A union over many items (potential probes, comparator
  copies) multiplies the failure probability by their number; this is not done here.
- The width uses one constant `c` for range and variance. Sharper variance proxies (e.g. `ℓ/x` instead of `1/x`) are
  not used.

**Tests** (`Pool/P0139/Tests.lean`):
- `Pool.P0139.Tests.incr_pm`: fair ±1 increments satisfy `Incr` (positive instance).
- `Pool.P0139.Tests.not_good_small_L`: negative control. With `L = 1/100`, the good event fails on every path at
  `T = 1`, because a ±1 step exceeds the width. So the event is not trivially true.
- `Pool.P0139.Tests.good_large_L`: the same event holds on every path for `L = 1`.
- `Pool.P0139.Tests.P0_bound`: non-vacuity of `probe_cost_freedman`. An always-alive probe at rate 1/2 with a nonzero
  (±1) error process meets every hypothesis (`Pool.P0139.Tests.rate_P0`), and the theorem yields its bound.
  This instance has gap 0, so its cost is 0 and its rule never evicts.
- `Pool.P0139.Tests.P1_bound`: non-vacuity **with a nonzero cost and an actual eviction**. `Pool.P0139.Tests.P1` has
  gap 1 on every alive round, exact estimates (`Pool.P0139.Tests.incr_zero`), threshold `Λf ≡ 4`, and rate 1/2
  (`Pool.P0139.Tests.rate_P1`). It is alive exactly while its estimated alive gap is below 4. Its alive gap is
  `min t 4` (`Pool.P0139.Tests.P1_ag`) and reaches the threshold after round 3 (`Pool.P0139.Tests.P1_gap_hits`); it
  is dead from round 4 on (`Pool.P0139.Tests.P1_evicted`). The theorem yields
  `E[cost] ≤ (1/2)·E[4 + wid(span) + 1] + …`, where the true expected cost is (1/2)·4 = 2 > 0 for T ≥ 4.
