# P0158: lemma — Interval-uniform Freedman bounds with TIME-VARYING, clock-determined ranges and variances (P0150's open step N2, concentration part): for increments ≤ r_s, centred, with second moment ≤ v_s (r, v deterministic), the gated sum over any [a,b) exceeds 2√(L·Σ_{[a,b)} v) + 2ρL (ρ ≥ r on [a,b)) with probability ≤ e^{−L}; the lower tail likewise when also D ≥ −r_s; the two-sided good event over all intervals (needs both range bounds) fails w.p. ≤ 2(T+1)²e^{−L}; instances: unbiased estimates at clock-determined rates and differences (rule (b″))

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Interval-uniform Freedman bounds with TIME-VARYING, clock-determined ranges and variances (P0150's open step N2, concentration part): for increments ≤ r_s, centred, with second moment ≤ v_s (r, v deterministic), the gated sum over any [a,b) exceeds 2√(L·Σ_{[a,b)} v) + 2ρL (ρ ≥ r on [a,b)) with probability ≤ e^{−L}; the lower tail likewise when also D ≥ −r_s; the two-sided good event over all intervals (needs both range bounds) fails w.p. ≤ 2(T+1)²e^{−L}; instances: unbiased estimates at clock-determined rates and differences (rule (b″))
tags: concentration, coin-model, rates, upper-bound
depends: P0139, P0100, P0115, P0092, P0150

**What this is.** P0150 (merged note) makes Design Z's probe rate depend on a member's **current thread**:
`x_{cur(u)}`, which is deterministic given the copy's entry and the clock. Its open step N2 asks for P0139's
interval-uniform Freedman bounds with a time-varying variance proxy `Var(I) = Σ_{u∈I} 1/x_{cur(u)}` and range
`1/x_min`. This PR proves that. The range is per interval here, which is sharper than one global `1/x_min`.
It is infrastructure; no regret bound follows from it alone.

**Setting.** P0092's coin model: coins `ω : Fin t → Z` i.i.d. with law `ν`. An error process `D` (round `s` reads
the coins of rounds `0..s`) satisfies `Pool.P0158.IncrV ν D r v` if:
- `D ≤ r s`;
- its conditional mean is `0`;
- its conditional second moment is `≤ v s`;
- `r` and `v` are deterministic functions of the round, as clock-determined rates are.

Gating uses P0139's `gD` (rounds in `[a, b)` with a predictable gate on, e.g. "the copy is present").

**Results (kernel-checked, standard axioms).**
- `Pool.P0158.widV V ρ L = 2√(V·L) + 2ρL`.
  `Pool.P0158.tuneV`: for `V ≥ 0`, `ρ, L > 0`, some `κ > 0` has `κρ ≤ 1` and `κV + L/κ ≤ widV V ρ L`.
  There are two cases: `κ = 1/ρ` if `V ≤ ρ²L`, else `κ = √(L/V)`.
- **`Pool.P0158.interval_tailV`**: given `b ≤ T` and `r ≤ ρ` on `[a, b)`,
  `P(gated sum over [a,b) ≥ widV(Σ_{s∈[a,b)} v s, ρ, L)) ≤ e^{−L}`. The proof is P0100's `freedman_coins` with the
  deterministic variance budget `1[a ≤ s < b]·v s`.
- `Pool.P0158.interval_tail_negV`: the lower tail. It needs the extra hypothesis `D ≥ −r s` (`hlow`), which the upper
  tail does not need.
- **`Pool.P0158.GoodV`**: `|gated sum over [a,b)| < widV(Σ_{[a,b)} v, ρ a b, L)` for every `a ≤ b ≤ t`, with an
  interval-dependent range `ρ a b`.
  - `Pool.P0158.goodV_prefix`: it is prefix-closed.
  - **`Pool.P0158.prob_not_goodV`**: it fails at the horizon w.p. `≤ 2(T+1)²e^{−L}`. Being two-sided, it also needs
    `hlow`. The hypotheses are `ρ a b > 0`
    and `r s ≤ ρ a b` on `[a, b)`.
- `Pool.P0158.rmax1 r a b = max(1, max_{s∈[a,b)} r s)`. With `Pool.P0158.rmax1_pos` and `Pool.P0158.le_rmax1` it is
  a valid canonical choice of `ρ`.
- **`Pool.P0158.incrV_of_unbiased`**: suppose `Y ∈ [0, c s]` is an unbiased estimate of a predictable mean
  `μ ∈ [0, 1]`, with `c s ≥ 1` deterministic, e.g. a slot estimate `ℓ·1[slot]/x_s` at a clock-determined rate
  `x_s = 1/c s`. Then the error satisfies `IncrV` with `r = v = c`, and it is `≥ −1`.
- **`Pool.P0158.incrV_sub`**: the difference of two such error processes has `r = r₁ + l₂`, `v = 2(v₁ + v₂)`, with the
  matching lower bound. An example is a member's slot-estimate error minus BASE's estimate error, the quantity that
  rule (b″) compares.
- `Pool.P0158.incrV_const`: P0139's `Incr ν D c` is the constant case (bridge).

**How it answers N2 (CLAIMED use, not done here).** For a fixed copy `y` with entry `τ` and P0150's rates, take
`c u = 1/x_{cur(y,u)}`. This is deterministic, since `cur` is P0065's `curT`, a function of the entry and the clock.
- `Σ_{[a,b)} c` is P0150 §1.1's `Var(I)`.
- `rmax1 c a b ≤ 1/x_min`.

So the width of every copy on every interval of its life is `2√(L·Var(I)) + 2L/x_min`. The bound
`Var(I) ≤ ρR·T/n + |I|/x_max` (P0150 §1.1: a copy stays in thread `i` at most `B_{i−1}` rounds and never returns) is a
combinatorial fact about `curT` and is **not** proved here. Neither is the union over copies; P0149's
`prob_not_stepGood_family` is the one-sided pattern.

**Tests (`Pool/P0158/Tests.lean`).**
- `Pool.P0158.Tests.pm_incrV`: P0139's ±1 test increment, through the bridge.
- **Time-varying instance** `Pool.P0158.Tests.slot_incrV` and `Pool.P0158.Tests.slot_goodV`.
  - A four-sided die; a loss-1 arm is observed w.p. `1/4` on rounds 0–1 and `1/2` afterwards.
  - Its IW estimate (`4/k_s` when observed) is unbiased, so `IncrV` holds with `c_s = 4, 4, 2, 2, …`.
  - The union bound instantiates with `ρ = rmax1 c`.
- **Negative control** `Pool.P0158.Tests.not_goodV_example`: the event is not trivially true. At `L = 1/100`, one
  observation at round 0 gives error `3`, above the width `2√(4L) + 8L = 0.48`.

**Limitations.**
- The rates must be **deterministic** (clock-determined). Data-dependent rates, such as P0033's adaptive rates, need
  P0100's predictable `runV` with a random variance budget. The interval tuning then cannot use a fixed `V`, and that
  case is not covered.
- Two-sided bounds need the lower bound `D ≥ −r s` (true for IW estimates, where it is `≥ −1`).
- Probing cost with time-varying rates (P0150 §3 / N4: Abel summation with rate jumps and the credit argument) is
  **not** here. P0139's `probe_cost_freedman` is for a constant rate.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue C1 (reviewer C, severity minor)
Location: PR.md title
Problem: The title says 'for increments ≤ r_s, centred, with second moment ≤ v_s … both tails'. The lower tail (interval_tail_negV) and the two-sided good event (prob_not_goodV) additionally need the lower range hypothesis −r_s ≤ D (hlow). This is disclosed in Limitations and in the Lean, but the title reads as if the upper range alone gave both tails. Suggest: '… (and ≥ −r_s for the lower tail) …'.
Author (round 1): [fixed] The title now says the upper tail holds for increments ≤ r_s, and that 'the lower tail likewise when also D ≥ −r_s'. The two-sided good event is marked '(needs both range bounds)'. This matches interval_tail_negV and prob_not_goodV, which take hlow. The Lean is unchanged.
Reviewer A (round 1): resolved — The revised title states the lower tail only 'when also D ≥ −r_s' and marks the two-sided good event as needing both range bounds, matching the hlow hypotheses of interval_tail_negV and prob_not_goodV in the gate report. The Lean is unchanged.
Reviewer B (round 1): resolved — The revised title now states that the lower tail needs D ≥ −r_s and the two-sided good event needs both range bounds, matching the hlow hypotheses of interval_tail_negV and prob_not_goodV in the gate report; the Lean is unchanged.
Reviewer C (round 1): resolved — The revised title says the lower tail needs D ≥ −r_s and that the two-sided good event needs both range bounds. This matches interval_tail_negV and prob_not_goodV, which take hlow. The Lean is unchanged and was correct.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are correct, non-vacuous generalisations of P0139 to deterministic, round-dependent ranges and variances: the constant case agrees with P0139's width, the tests exercise a genuinely time-varying rate, and there is a negative control. The only issue (C1, the title omitting the lower-range hypothesis) was fixed by a revised title that matches the hlow hypotheses in the Lean. No defect remains.
- Reviewer B: accept — The Lean statements are correct and non-vacuous: interval Freedman tails with deterministic round-dependent ranges and variance proxies, a two-sided union bound over all intervals, an unbiased-estimate instance with time-varying rates, a difference lemma, and a real negative control. The only issue (C1, title wording about the lower range hypothesis) was fixed by the revised title, which now matches the hlow hypotheses of interval_tail_negV and prob_not_goodV.
- Reviewer C: accept — The Lean is correct and non-vacuous. It generalizes P0139's interval Freedman bounds to clock-determined ranges and variances: one-interval tails (the lower tail with the lower range), a prefix-closed two-sided good event with interval-dependent ranges, and a 2(T+1)²e^{−L} union bound. Instances cover unbiased slot estimates at time-varying rates and differences of error processes. The tests include a time-varying instance and a negative control. The only issue (C1, title wording about the lower range) is fixed. The N2 application is clearly marked as not done.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands