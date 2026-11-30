type: lemma
title: The rate recursion of P0150 §4, kernel-checked as pure real analysis (the numeric half of its open step N5): if R_{k+1}(m) ≤ C√(nm/u) + K·R_k(um) for every u ∈ (0, u₀] and R_k(m) ≤ m (trivial base), with C, K ≥ 1 and C/K ≤ u₀², then R_k(m) ≤ 4C²K·√(nm)·(m/n)^{ε_k} at every depth (ε₀ = 1/2, ε_{k+1} = ε_k/(2+2ε_k), constants do not compound) and R_k(m) ≤ 8C²K·√(nm) for n ≤ m ≤ n·2^{2^{k+1}}; corrects P0150's admissibility condition (K ≥ C·SR/c₀ is not enough)
tags: recursion, upper-bound, rate, bootstrapping
depends: P0150, P0136

**Limitations up front.**
- Pure real analysis on abstract bound functions `R : ℕ → ℝ → ℝ`. No machine, no process, no probability. The
  one-level inequality (★) of P0150 §2 is a **hypothesis** (`hstep`), not proved here; it is the whole of P0136/P0150's
  open content (S1–S5, N1–N4). The machine side of N5 (anytime homogeneous policy regret on the subsample at every
  level, one machine family choosing depth and horizons per (n, T)) is not done either.
- Horizons are real numbers. A user must supply (★) in this form, e.g. from P0055's (1/γ)·E[R(Bin(T,γ))] with a concave
  R (Jensen) or from P0067/P0140's fixed-horizon form, and must provide `R k m ≤ m` (true for any regret, `regret_le`).

**Why.** P0150 claims that (★) R(T) ≤ C·√(nT/q) + K·R_B(qT), iterated from the trivial base, gives
Õ(n^{1−σ_k}T^{σ_k}) at depth k and Õ(√(nT)) at depth ⌈log₂ log₂ T⌉ + 1. This PR checks that implication and fixes one
condition.

**Proved** (`Pool/P0165/Recursion.lean`).
- `Pool.P0165.eps` with `Pool.P0165.eps_pos`, `Pool.P0165.eps_le_half`, `Pool.P0165.eps_succ_le` (ε_{k+1} ≤ ε_k/2) and
  `Pool.P0165.eps_le_pow` (ε_k ≤ 2^{−(k+1)}).
- `Pool.P0165.small_horizon`: for 0 < m ≤ n and 0 < ε ≤ 1/2, m ≤ √(nm)·(m/n)^ε. Horizons below n are paid by the
  trivial bound.
- `Pool.P0165.step`: one step at m ≥ n, with the explicit u = (C/(K·A·(m/n)^ε))^{1/(1+ε)} and A = 4C²K. It shows u is
  admissible (0 < u ≤ u₀, using C/K ≤ u₀²), that the two terms of (★) are then equal, and that their sum is
  ≤ A·√(nm)·(m/n)^{ε/(2+2ε)}.
- **`Pool.P0165.rate_rec`**: under `htriv` (R k m ≤ m) and `hstep` ((★) for every u ∈ (0, u₀] at every depth and
  horizon), R k m ≤ 4C²K·√(nm)·(m/n)^{ε_k} for every k and m > 0. The constant A = 4C²K is the same at every depth,
  confirming P0150's "constants do not compound".
- **`Pool.P0165.rate_rec_sqrt`**: for n ≤ m ≤ n·2^{2^{k+1}}, R k m ≤ 8C²K·√(nm). So depth k = ⌈log₂ log₂(T/n)⌉ suffices
  at horizon T (P0150 says ⌈log₂ log₂ T⌉ + 1, which is at least as large).

**Correction to P0150 §4.** P0150 says the constraint u ≤ c₀/(SR) holds "if K ≥ C·SR/c₀ and a ≥ 1", deriving
u^{1+ε} ≤ C/K ≤ c₀/(SR). That gives u ≤ (c₀/(SR))^{1/(1+ε)}, which is **larger** than u₀ = c₀/(SR) when u₀ < 1, so
the optimizing u may be inadmissible. The condition used here, C/K ≤ u₀² (i.e. K ≥ C·(SR/c₀)²), is sufficient
(u^{1+ε} ≤ C/K ≤ u₀² ≤ u₀^{1+ε}). K is an upper bound and can be inflated, so only polylog factors change. The headline
of P0150 is unaffected.

**Tests** (`Pool/P0165/Tests.lean`).
- ε₁ = 1/6 (T-exponent 2/3) and ε₂ = 1/14 (T-exponent 4/7), as in P0150's table.
- Non-vacuity: `Rmin n k m := min m √(nm)` (n ≥ 1) satisfies every hypothesis with C = K = u₀ = 1, and both
  `rate_rec` and `rate_rec_sqrt` are instantiated on it.
- Negative control `Pool.P0165.Tests.trivial_not_eps1`: the trivial base m is not ≤ √(nm)·(m/n)^{1/6} (n = 1, m = 64),
  so the recursion must start at ε₀ = 1/2. It cannot be started from a smaller exponent for free.
