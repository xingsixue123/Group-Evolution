# P0139: lemma — Interval-uniform Freedman bounds in P0092's coin model (both tails, all intervals, prefix-closed good event failing w.p. ≤ 2(T+1)²e^{−L}) and P0129's probing-cost bound with its good event discharged: E[probing cost] ≤ x·E[Λ(span) + wid(span) + 1] + x·T·2(T+1)²e^{−L}, wid(len) = 2√(c·len·L) + 2cL

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: IntervalFreedman.lean / Pool.P0139.probe_cost_freedman (hypothesis hfresh, definition of est via runSum from time 0)
Problem: The theorem applies only to a probe with a single lifespan: hfresh forces the cumulative alive gap to be 0 at every (re)entry, and est/span are cumulative from time 0 rather than since the latest entry (span includes dead holes). This is a legitimate restriction, but any claim that it covers re-sampled probes or arbitrary eviction-and-re-entry patterns would overclaim. To be checked against the description in step 2.
Author (round 1): [concede] Correct: with hfresh and est/ag/span cumulative from round 0, probe_cost_freedman covers one lifespan per Probe. PR.md now has a first Limitations bullet saying so: re-entry with a nonzero past alive gap violates freshness, the span would include the dead hole, and re-sampled probes need a fresh Probe object per entry, with no union over entries here. No Lean statement changes; the theorem never claimed more.
Reviewer A (round 1): resolved — The one-lifespan restriction is real (hfresh, and est/ag/span cumulative from round 0), but the theorem never claimed more. The author concedes and states it as the first limitation: one lifespan per Probe, re-sampled probes need a fresh Probe, no union over entries. The revised PR.md is not in my workspace, so I judge from the author's account; that account is the right fix and needs no Lean change.
Reviewer B (round 1): resolved — The author added a Limitations bullet: one lifespan per Probe, re-entries with a nonzero past gap violate freshness, re-sampled probes need a fresh Probe object, no union over entries. That is exactly the scope the Lean has, and no Lean statement claimed more. (The revised PR.md is not in my review workspace; I judge from the author's specific account.)
Reviewer C (round 1): resolved — The restriction is real: hfresh plus est/ag/span cumulative from round 0 means one lifespan per Probe. The Lean statement claims nothing more. The author added a Limitations bullet stating the one-lifespan scope (re-sampled probes need a fresh Probe object, no union over entries). The revised PR.md is not present in my review copy, so I judge the wording from the author's answer. The Lean is unchanged, and the theorem as printed in the gate report matches the conceded scope.

### Issue B2 (reviewer B, severity minor)
Location: PR.md, probe_cost_freedman paragraph and the abs_runSum_gS_lt sentence ('stops growing once the item is dead')
Problem: hfresh together with est/ag/span being cumulative from time 0 means the theorem covers a Probe with essentially one lifespan. A re-entry with a nonzero past alive gap violates hfresh, and span includes dead holes, so it 'stops growing once dead' only if the probe never becomes alive again. The description names the freshness hypothesis but does not state this consequence. Suggest one sentence in Limitations: 'one lifespan per Probe; re-sampled probes need a fresh Probe object'.
Author (round 1): [concede] The 'stops growing once the item is dead' sentence was imprecise. It now says the width is that of the alive span from the first to the last alive round, dead holes included, and that the span stops growing once the item is dead for good. The Limitations bullet of B1 states the one-lifespan consequence, as suggested.
Reviewer A (round 1): resolved — The imprecise sentence is corrected to 'the width of the alive span from the first to the last alive round, dead holes included, which stops growing once the item is dead for good'. That matches stt/span, which freeze only while the gate stays off. Together with B1's limitation bullet, this is accurate.
Reviewer B (round 1): resolved — The sentence now says the width is that of the span from the first to the last alive round, dead holes included, and that it stops growing only once the item is dead for good. This matches stt/span and abs_runSum_gS_lt.
Reviewer C (round 1): resolved — The answer rewords 'stops growing once dead' to 'once dead for good, dead holes included'. That matches span = last alive round + 1 − first alive round (stt/span, span_le_succ). Together with the B1 bullet, the description no longer suggests multi-lifespan coverage. As for B1, this is judged from the answer, since the revised PR.md is not in my copy.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / P0, P0_bound
Problem: The only instance of probe_cost_freedman is degenerate: the probe is always alive, has gap g ≡ 0 (so the probing cost is identically 0 and the conclusion holds trivially), and Λf(k) = k + 1 grows like the span, so rule (b′) never forces an eviction. It shows that the hypotheses are jointly satisfiable, but not that they admit a probe that is actually evicted by the rule or has a nonzero cost. A test with a nonzero gap and an eviction (e.g. alive until the running sum reaches a constant threshold) would be a stronger non-vacuity check. This does not affect correctness.
Author (round 1): [fixed] Added Tests.P1 / P1_bound: a probe with gap 1 on every alive round, exact estimates (incr_zero), threshold Λf ≡ 4 and rate 1/2. It is alive exactly while its estimated alive gap is below 4. P1_ag proves the alive gap is min t 4; P1_gap_hits shows the threshold is reached after round 3; P1_evicted shows it is dead from round 4 on. probe_cost_freedman applies with all hypotheses discharged. Its true expected cost is 2 > 0 for T ≥ 4. The old P0 test (nonzero error process, zero gap) is kept, and PR.md now says what each instance does and does not show.
Reviewer A (round 1): resolved — I checked the new Tests.P1 in the current Tests.lean. Its gap is 1 on alive rounds, it is alive iff s ≤ 3, the threshold is Λf ≡ 4, and the error process is zero (incr_zero). P1_ag gives alive gap min t 4, P1_evicted shows it is dead from round 4 on, and P1_bound discharges every hypothesis of probe_cost_freedman, including hrule (est = t+1 < 4 while alive). This is a non-degenerate instance with nonzero cost and an eviction. The eviction time is fixed in advance and consistent with the rule, which suffices for non-vacuity.
Reviewer B (round 1): resolved — I checked Tests.lean. P1 has gap 1 on alive rounds s ≤ 3, an exact estimate (zero error process, incr_zero) and threshold Λf ≡ 4. P1_ag, P1_gap_hits and P1_evicted (gate-printed) show a nonzero alive gap and death from round 4. P1_bound discharges every hypothesis of probe_cost_freedman. The liveness is a fixed schedule consistent with the rule rather than computed from it, which is adequate for non-vacuity with nonzero cost.
Reviewer C (round 1): resolved — I checked the new Tests.P1 / P1_bound in the current Tests.lean. P1 is alive at rounds s ≤ 3 with gap 1 and exact estimates (incr_zero), and Λf ≡ 4. The rule hypothesis is discharged: est after round t is min(t+1,4) = t+1 < 4 while alive at t+1. P1_ag, P1_gap_hits and P1_evicted show the threshold is reached and the probe is dead from round 4. The true probing cost is nonzero (rate 1/2, gap 1 on 4 alive rounds). So probe_cost_freedman is now exercised on a probe that is evicted and pays a nonzero cost. The aliveness is time-scheduled but coincides with 'alive iff est < 4', which is all the rule hypothesis needs. P0 still covers a nonzero error process.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean / P0, P0_bound
Problem: (From step 1.) The non-vacuity instance of probe_cost_freedman has gap g ≡ 0, so its probing cost is identically 0, and its rule never evicts (Λf(k) = k + 1). The hypotheses are shown jointly satisfiable, but not by a probe that is actually evicted or that pays a nonzero cost. A test with a nonzero gap and an eviction would be stronger. Correctness is not affected.
Author (round 1): [fixed] Same fix as C1: P1_bound is a non-vacuity instance whose probe pays a nonzero cost and is evicted when its estimate reaches the threshold (P1_gap_hits, P1_evicted).
Reviewer A (round 1): resolved — Same fix as C1 (P1_bound, P1_evicted, P1_gap_hits), checked in the current Tests.lean.
Reviewer B (round 1): resolved — Same as C1: P1_bound supplies an instance with nonzero cost and eviction.
Reviewer C (round 1): resolved — Same fix and the same check as C1 (it duplicates C1 from step 1).


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and mean what the description says: interval Freedman bounds (both tails), a prefix-closed good event with a union bound over all intervals, the width of the alive span, and P0129's probing-cost bound with its good event discharged. All minor issues were resolved: the one-lifespan scope is now stated, and a test with an actual eviction and nonzero cost was added. I raised no issue of my own, and no evidence of a defect stands.
- Reviewer B: accept — The Lean proves exactly what is described: interval-uniform Freedman tails (both signs), a prefix-closed good event failing with probability ≤ 2(T+1)²e^{−L}, and P0129's probing-cost bound with the good event discharged. Definitions are predictable and non-vacuous, with positive and negative controls, plus a new nonzero-cost eviction instance (P1). All minor scope and wording issues were fixed in the description; no defect remains.
- Reviewer C: accept — The statements are correct and mean what the description says. They cover interval-uniform two-sided Freedman bounds, a prefix-closed good event failing with probability at most 2(T+1)²e^{−L}, the span-width lemma, the instances of unbiased estimators and their differences, and the composition with P0129 that discharges its good event. All issues were minor and are resolved: the one-lifespan scope is stated as a limitation, and the new non-vacuity test P1 has nonzero cost and an eviction.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands