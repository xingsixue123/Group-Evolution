type: lemma
title: Adaptive probe rates: summation by parts for non-increasing rates, and a running-maximum probing-cost bound (exponential profile)
tags: exploration, probing, infrastructure, upper-bound
depends: P0024

Deterministic (pathwise) real-sequence lemmas, no probability. **Limitation up front:** they bound sums of
rate × increment for given sequences. They are a bookkeeping step for adaptive probing schedules (P0024 §§2–4) and do
not by themselves prove any regret bound. In applications G is an *estimated* gap, so the gap between estimate and
truth must be handled separately (for instance by a Freedman bound with predictable rates).

**Results** (`Pool/P0033/ProbingCost.lean`)
- `Pool.P0033.abel_nonpos` (summation by parts): if `r ≥ 0` is non-increasing (`r (t+1) ≤ r t`), `x 0 = 0` and
  `x t ≤ 0` for all `t`, then `Σ_{t<N} r t · (x (t+1) − x t) ≤ 0`. Sharp form: `Pool.P0033.abel_le`
  (`Σ_{t≤N} … ≤ r N · x (N+1)`).
- `Pool.P0033.sum_rate_mul_incr_le_runningMax`: if `M` is a running maximum of `G` (`G ≤ M`, `M` monotone,
  `M 0 = G 0`) and `φ ≥ 0` is antitone, then for the rate `φ (M t)`:
  `Σ_{t<N} φ(M t)(G(t+1) − G t) ≤ Σ_{t<N} φ(M t)(M(t+1) − M t)`.
- `Pool.P0033.sum_rate_mul_runningMax_incr_le`: telescoping, `Σ φ(M t)(M(t+1) − M t) ≤ Ψ(M N) − Ψ(M 0)` for any `Ψ`
  with `φ(M t)(M(t+1) − M t) ≤ Ψ(M(t+1)) − Ψ(M t)`.
- `Pool.P0033.probing_cost_le` (exponential profile). Take the rate `expRate A η θ u = A·exp(−η·max(u−θ, 0))` (rate A
  until the running maximum of the gap passes θ, then exponential decay), with `A ≥ 0`, `η > 0`, running-max
  increments `≤ c`. Then
  `Σ_{t<N} rate t · (G(t+1) − G t) ≤ A·e^{ηc}·(min(M N, θ) − min(M 0, θ) + 1/η)`.
  The proof goes through `Pool.P0033.expRate_mul_le_expPot` (increment inequality for the potential
  `Pool.P0033.expPot`).

**How it is meant to be used** (CLAIMED, not proved here). P0024 gap 6 says that with adaptive time-varying probe
rates q_t, the cost Σ q_t·(ℓ_t(BM_t) − ℓ_t(i*)) is not bounded by a cover alone. If each arm's rate is reset at every
epoch start and is a non-increasing function of the running maximum of its gap behind a reference BM (as in
`expRate`), the probing cost of arm j relative to any chain f splits as
  Σ_t r_t(ℓ_t(j) − ℓ_t(f_t)) = Σ_t r_t ΔG_t + Σ_t r_t Δ(BM − F)_t,
where G is j's gap behind BM and F is the cumulative loss of f within the epoch.
- The first sum is ≤ A e^{ηc}(θ + 1/η) per arm per epoch (`probing_cost_le`).
- The second is ≤ 0 by `abel_nonpos`, *provided* BM ≤ F cumulatively, i.e. f is among the chains that BM minimises
  over.

So gap 6 is closed at the level of true gaps, *if* the reference set contains the arms of the comparator chain. Whether
a copy-independent reference set can contain them is a separate open question: certificate chains use filter arms
chosen at cover time, which is the obstruction recorded in P0020 §4.

**Tests** (`Pool/P0033/Tests.lean`)
- `Pool.P0033.abel_fails_without_antitone`: an increasing rate breaks the bound.
- `Pool.P0033.abel_fails_without_nonpos`: x > 0 breaks the bound.
- `Pool.P0033.probing_cost_instance`: an arm falling behind by 1 per round (`G t = t`) has probing cost ≤ e for every
  horizon N under `expRate 1 1 0`. A constant rate 1 would cost N.
