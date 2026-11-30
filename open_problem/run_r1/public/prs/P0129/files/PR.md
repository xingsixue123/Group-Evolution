type: lemma
title: Probing-cost identity (P0014 §3.1) and the stopped-gap bound of rule (b′) (P0117 §1), in P0092's coin model: a probe played on its slot event (rate x after every past, slot may move) pays in expectation exactly x·E[its alive gap against ALG]; if, on a prefix-closed good event, the gap stays ≤ Ψ while alive (e.g. rule (b′) with estimates within W, Ψ ≥ Λ + W), then E[probing cost] ≤ x·E[if good then Ψ + 1 else T]; concentration (the good event's probability) and any concrete design are NOT included
tags: probes, exploration, coin-model, upper-bound
depends: P0092, P0064, P0014, P0117

**Limitations first.**
- Abstract. There is no concrete design here: the probe's alive status `alive`, its per-round gap `g` against the
  algorithm, and the estimate `est` used by rule (b′) are arbitrary predictable functions of the earlier coins.
- The probability of the good event (concentration of the probe's and ALG's estimates, P0117's event E) is not
  bounded here. It enters `probe_cost_le` only through the term `x·T·P(not good)`. Tools for it: P0092 (Azuma),
  P0100/P0115 (Freedman).
- **Constant rate.** The slot event `hit s ω' z` may depend on the round and on the earlier coins (a slot label that
  moves as items enter or leave), but `HasRate` requires its `ν`-mass to be the same `x` after every past.
  Adaptive-rate probes (mass depending on the state) and occupancy effects that change the mass (e.g. a capped
  layout that sometimes leaves the probe without a slot) are not covered; whoever applies this to a pool design must
  check `HasRate` for it.
- One probe at a time. A bound over all probes is the sum of these bounds (linearity); the count of probes and
  Cauchy–Schwarz (P0117 §1's `Σ√(x·D)`) are not formalized.

**Setting** (`Pool/P0129/ProbeCost.lean`). Coins `ω : Fin t → Z` are i.i.d. `ν`, with P0092's weights `wgt` and
running sums `runSum`. `Pool.P0129.expect ν t f = Σ_ω wgt ν ω · f ω`. A `Pool.P0129.Probe Z` has:
- `alive s ω' : Bool`, whether the probe is alive in round `s`, read on the coins `ω'` of the rounds `< s`;
- `g s ω' : ℝ`, its gap in round `s` (e.g. `ℓ_s(probe) − ⟨p_s, ℓ_s⟩`, ALG's expected loss given the state);
- `hit s ω' z : Bool`, the event on the current coin `z` on which the probe is played in round `s`; it may depend on
  the round and on the earlier coins `ω'`.

`Pool.P0129.HasRate ν P x`: the slot event has `ν`-mass `x` after every past (constant rate x, possibly moving slot);
`Pool.P0129.HasRate.nonneg`. `Pool.P0129.ag` is the gap on alive rounds, and `Pool.P0129.pc` is the
gap on alive rounds whose own coin hits: the probing cost against "play ALG instead".

**Proved.**
- `Pool.P0129.expect_runSum_succ` and `Pool.P0129.expect_runSum_mul`: for increments `A s (past)·h (current coin)`,
  `E[Σ] = (Σ_z ν z·h z)·E[Σ A]`.
- **`Pool.P0129.probe_cost_identity`**: under `HasRate ν P x`, `E[Σ pc] = x·E[Σ ag]` (P0014 §3.1). Only the
  freshness of the current coin is used. The probe pays x times its whole alive
  gap (time spent ahead of ALG counts negatively), not x per alive round.
- **`Pool.P0129.runSum_ag_le`**: let `G` be a prefix-closed good event and `Ψ` nondecreasing along extensions with
  `Ψ₀ + 1 ≥ 0`. If on `G` the alive gap is `≤ Ψ` whenever the probe is alive, and `g ≤ 1`, then the total alive gap
  is `≤ Ψ + 1` on `G` at every horizon.
- `Pool.P0129.abs_runSum_ag_le` (`|Σ ag| ≤ t` when `|g| ≤ 1`).
- **`Pool.P0129.probe_cost_le`**: under `HasRate ν P x` and two-sided gaps `|g| ≤ 1`,
  `E[Σ_{s<T} pc] ≤ x·E[if G_T then Ψ_T + 1 else T]`. The off-event term uses the horizon `T` (from
  `abs_runSum_ag_le`), not the probe's lifetime.
- **`Pool.P0129.halive_of_rule`**: rule (b′) gives `runSum_ag_le`'s hypothesis. Assume:
  - the probe stays alive after round `t` only if `est t < Λ t`;
  - a probe that becomes alive was never alive before (alive gap `0`);
  - on `G`, the true alive gap through round `t` is `≤ est t + W t`;
  - `Λ + W ≤ Ψ` and `Ψ ≥ 0`.

  Then on `G`, the alive gap is `≤ Ψ` whenever the probe is alive.

Informal reading (NOT a Lean statement; the widths `w, w′` are not defined here). With P0117's widths
(`Λ(D) + W(D) ≈ √(D/x)` at age `D`, `Ψ` the value at the final age), `probe_cost_le` gives the form of P0117 §1's
`E[cost] ≤ x·(2w(D) + 2w′(D) + 2) + x·D·P(E^c)` with `D` replaced by the horizon `T` in the failure term, up to the
concentration step, which is not done here. CLAIMED, not checked: P0127's banked rule (Λ_j larger by M_j) fits
`halive_of_rule` with a different `Λ`, provided it also satisfies `hfresh` (a probe that becomes alive has accrued
alive gap `0`, i.e. no revival with a nonzero accrued gap); that condition must be checked for that rule.

**Tests** (`Pool/P0129/Tests.lean`).
- `P0`: always alive, gap `1`, played on a fair coin's `true`.
  - `rate_P0`: `HasRate` with `x = 1/2`; `runSum_ag_P0`: alive gap `t`.
  - **`cost_P0`**: the expected probing cost is exactly `T/2`.
  - `bound_P0`: a degenerate satisfiability check of `probe_cost_le` (good event `True`, `Ψ t = t`; it gives
    `x·(T+1)`, weaker than the trivial `x·T`).
- **Negative control** `cost_P0_ne_alive_rounds`: after one round the expected cost is `1/2 ≠ 1`, so the probe is not
  charged every alive round.
- `P1`: alive in rounds `0` and `1`, killed by rule (b′) (threshold 2, exact estimate) after round `1`;
  `halive_P1` instantiates `halive_of_rule`. **`cost_P1_le`** (informative): `probe_cost_le` with the bounded
  `Ψ = 2` gives expected probing cost `≤ 3/2` for every horizon `T` (the trivial bound is `T/2`).
- `P2` (moving slot): the slot event is the `true` coin in even rounds and the `false` coin in odd rounds;
  `rate_P2` (`HasRate` with `1/2`) and `cost_P2` (exactly `T/2`).

**Why it matters.** P0117 §1's claim (P)(i), "a constant-rate probe with rule (b′) checked at every round costs
Õ(√(x·D)) over its lifetime", rests on this identity plus the stopping argument. Both are now kernel-checked in the
coin model used by the pool's machines (P0064/P0092), for constant-rate slot events (possibly moving with the state,
`HasRate`), with concentration as an explicit hypothesis.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
