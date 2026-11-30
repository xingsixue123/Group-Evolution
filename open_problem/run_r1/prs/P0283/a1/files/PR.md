type: lemma
title: The finite twin and the self-rounding ALG have the same joint fitting event (P0257's FitAll: actual run and every unsampled copy's forced copy-last run fit), on every coin prefix and every sampling/filter bits (fitAll_twin_iff; forced runs of the two processes have equal start pools, sp_PL_twin), so their averaged no-overflow probabilities are equal (sum_notFitAll_twin_eq) and P0276's badTermP_twin_avg needs ONE overflow bound: E_arr[badTermP_TW] ≤ 2B + exponential terms (badTermP_twin_avg1)
tags: finite-state, assembly, overflow, upper-bound
depends: P0276, P0257, P0253, P0236, P0218, P0277

**Limitations first.**
- This is a bridge and a corollary. The bound `B` on the averaged `P(¬FitAll)` of the self-rounding process is
  still an input. For example, P0257's `sum_not_fitAll_le` supplies it under P0221/P0185's hypotheses, including
  P0185's `hsl`.
- Fixed horizon `T`; the coin prefix is extended by `rc₀`.

**Why.** P0276 (merged) bounds the twin's averaged probing failure term with TWO no-overflow bounds: `B₁` for the
twin's `FitAll` and `B₂` for the self-rounding ALG's. The reviewers noted (P0276's thread) that the identification
`FitAll(TW) = FitAll(QG)` was missing. It holds because the pools do not depend on the ALG:
- for the actual run by P0253's `sp_twin`;
- for the forced runs because P0218's `PL (swapA QG …) c` is P0236's `swapA` of `PL QG c`, so P0236's `pool_swap`
  applies.

**Proved (`Pool/P0283/FitAll.lean`).** `TW = withTwin P η ε L N G γ wE S KM`, `QG = P0236.PG P η ε L N G γ wE`.
- `sp_PL_twin`: the start pools of P0218's forced copy-last run `PL TW c` and `PL QG c` agree, for every coin path
  and bits.
- **`fitAll_twin_iff`**: `FitAll TW T ℓ rc₀ ωs φ rc ↔ FitAll QG T ℓ rc₀ ωs φ rc`.
- **`sum_notFitAll_twin_eq`**: the `wR`-weighted sums of `[¬FitAll]` over coin prefixes are equal. This uses P0253's
  `pw_twin`.
- **`badTermP_twin_avg1`**: P0276's `badTermP_twin_avg` with `B₁ = B₂ = B`. It needs only the bound for `QG`:
  `E_arr[badTermP_TW] ≤ 2B + |ι|·2(T+1)²e^{−Lp} + 2(T+1)²e^{−Lp} + (|ι|+2)(T+1)²e^{−Lc}`.

**Tests (`Pool/P0283/Tests.lean`).** `example`s of `fitAll_twin_iff` and `sum_notFitAll_twin_eq` on P0215's `parL`
with the twin (`S = KM = T = 2`), for every prefix and every set of bits.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
