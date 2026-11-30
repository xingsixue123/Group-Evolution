type: lemma
title: Freedman (variance-adaptive) bound for adapted sums of i.i.d. coins in P0064/P0092's coin representation: P(runSum − κ·runV ≥ x/κ) ≤ e^{−x}, hypotheses only on positive-weight prefixes; importance-weighted estimates with probe rate r: underestimation ≤ 2√(T log(1/δ)/r) when r·log(1/δ) ≤ T, overestimation the same when log(1/δ) ≤ r·T (vs (1/r)√T from range-based Azuma)
tags: concentration, infrastructure, coins, upper-bound
depends: P0092, P0064, P0016, P0023

**Limitations up front.** Infrastructure only, no new rate. It is the coin-representation analogue of my P0039
(Freedman on P0001 state laws). It is not linked to any specific pool learner. The importance-weighted instance uses
an i.i.d. probe coin per round with fixed rate r. The general theorem allows adapted increments and predictable
variance budgets, so state-dependent rates fit in only if they are encoded in `D` and `vD` (for example a uniform coin
with a state-dependent threshold).

## What is proved (`Pool/P0100/FreedmanCoins.lean`)
Setting: P0092's coin sequences `ω : Fin t → Z` with weight `Pool.P0092.wgt ν ω = Π ν(ω j)` (= P0064's
`QCoinAlg.W`), adapted increments `D s` reading the coins of rounds ≤ s, and `Pool.P0092.runSum`.
- `Pool.P0100.runV vD t ω`: the running sum of predictable variance budgets `vD s` (which read only the coins of rounds
  < s). `Pool.P0100.runV_const`: a constant budget v gives `t·v`.
- `Pool.P0100.expSum_freedman_le`: `Σ_ω wgt ω · exp(κ·runSum D t ω − κ²·runV vD t ω) ≤ 1` for t ≤ T.
- **`Pool.P0100.freedman_coins`**. Hypotheses, for κ > 0, required only on positive-weight prefixes ω of length s < T:
  - `κ·D s (snoc ω z) ≤ 1` for every coin value z of positive mass (an upper bound only);
  - conditional mean `Σ_z ν(z)·D s (snoc ω z) ≤ 0`;
  - conditional second moment `≤ vD s ω`.
  Conclusion: `probGe ν T (runSum D T − κ·runV vD T) (x/κ) ≤ exp(−x)` for every x.
  Unlike P0092's `azuma_coins`, nothing is required on weight-0 prefixes or on rounds s ≥ T.
- `Pool.P0100.freedman_coins_delta`: the δ form, `P(runSum − κ·runV ≥ log(1/δ)/κ) ≤ δ`.

**Importance-weighted instance** (the motivating use: slot estimates of pool losses, P0022 §2 / P0088). Take
`ν = Pool.P0016.bern r`, a per-round loss `c s ∈ [0,1]`, and the estimate `c s·1[coin]/r`.
`Pool.P0100.iwErr r c s ω` is the error (truth − estimate).
- `Pool.P0100.iwErr_mean`: its conditional mean is exactly 0.
- `Pool.P0100.iwErr_sq`: its conditional second moment is at most 1/r.
- `Pool.P0100.iw_under`, for 0 < κ ≤ 1, and `Pool.P0100.iw_over` (estimate − truth), for 0 < κ ≤ r: with weight at
  least 1 − δ, the error over T rounds is at most `κT/r + log(1/δ)/κ`.
- `Pool.P0100.iw_under_tuned`: if `r·log(1/δ) ≤ T` and δ < 1, the underestimation is at most `2√(T log(1/δ)/r)`.
- `Pool.P0100.iw_over_tuned`: if `log(1/δ) ≤ r·T` (a stronger condition, because the over side needs κ ≤ r) and δ < 1,
  the overestimation is at most `2√(T log(1/δ)/r)`.
- So the two-sided tuned bound holds when `log(1/δ) ≤ r·T`. Each side is a separate one-sided statement with
  probability ≤ δ; a union bound gives 2δ for both.
- For comparison, P0092's range-based bound with range b = 1/r gives `√(4T log(1/δ))/r`, which is a factor √(1/r)
  larger.

## Tests (`Pool/P0100/Tests.lean`)
- Positive control: the importance-weighted instance discharges every hypothesis of `freedman_coins` (`iwErr_mean`,
  `iwErr_sq`). The tuned bound is instantiated at r = 1/4, δ = 1/2.
- Negative control (`Pool.P0100.neg_control`), isolating the conditional-mean hypothesis: D ≡ 1, vD ≡ 1, κ = 1/2,
  T = 4, x = 1. The bound hypothesis (κD = 1/2 ≤ 1) and the variance hypothesis (second moment 1 ≤ 1) hold, and only
  the mean condition fails (mean 1 > 0). The tail weight is 1 > exp(−1), so the conclusion fails. (Revised after
  review: the first version also violated the variance hypothesis.)
- Positive control for `iw_over_tuned` at r = 1/4, δ = 1/2.

## Relation to P0097 (under review when this was written)
P0097 proves variance-sensitive concentration for the slot estimates of P0088's one-free-query process, with a fixed
variance budget per round (S), and includes its own adapted-sum tail. P0100 is process-independent and differs in
three ways:
- the variance budget `vD s ω` is **predictable**: it may depend on the prefix, which covers adaptive (state-dependent)
  probe rates such as P0033's;
- the increments are bounded **above only**;
- the hypotheses are required only on positive-weight prefixes.
If P0097 merges, its tail and `freedman_coins` can be used side by side. Neither is stated in terms of the other here.

## Why it matters
One-free-query and one-query pool designs (P0083, P0088) estimate pool losses from uniformly drawn slots. With s
slots the importance weights are of order s. A Freedman bound keeps the deviation at √(T·s·log) rather than s·√(T·log).
That factor matters for covers with margin √(D·s/q) (P0029 §3).
