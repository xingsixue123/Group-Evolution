type: lemma
title: The rate recursion of P0150 §4, kernel-checked as pure real analysis (the numeric half of its open step N5): if R_k(m) ≤ m at every depth (trivial bound; R_0 is the trivial base) and R_{k+1}(m) ≤ C√(nm/u) + K·R_k(um) at the explicit rate u = u*(k, m) for m ≥ n (or, in an infimum form, for every u ∈ (0, u₀]), with C, K ≥ 1, then R_k(m) ≤ 4C²K·√(nm)·(m/n)^{ε_k} at every depth (ε₀ = 1/2, ε_{k+1} = ε_k/(2+2ε_k), constants do not compound) and R_k(m) ≤ 8C²K·√(nm) for n ≤ m ≤ n·2^{2^{k+1}}; u* is exported and is admissible (u* ≤ u₀) when C/K ≤ u₀², which corrects P0150's condition K ≥ C·SR/c₀
tags: recursion, upper-bound, rate, bootstrapping
depends: P0150, P0136

**Limitations up front.**
- Pure real analysis on abstract bound functions `R : ℕ → ℝ → ℝ`. No machine, no process, no probability. The
  one-level inequality (★) of P0150 §2 is a **hypothesis** (`hstep`), not proved here; it is the whole of P0136/P0150's
  open content (S1–S5, N1–N4). The machine side of N5 (anytime homogeneous policy regret on the subsample at every
  level, one machine family choosing depth and horizons per (n, T)) is not done either.
- **Two forms.** `rate_rec_at` needs (★) only at the ONE explicit rate `u*(k, m) = ustar C K ε_k (m/n)` and only at
  horizons `m ≥ n`. This is the form a machine family built with one rate per (depth, horizon) satisfies; such a family
  must still check that `u*` is admissible for its design (`ustar_mem`: `u* ≤ u₀` when `0 < u₀ ≤ 1`, `C/K ≤ u₀²`).
  `rate_rec` needs (★) for every `u ∈ (0, u₀]`, the form satisfied by an infimum-defined bound.
- **Trivial bound at every depth.** Both forms assume `R k m ≤ m` at EVERY depth k (not only the depth-0 base). It is
  used for horizons `m ≤ n`, and it holds for any regret (P0001's `regret_le`).
- **Real horizons.** `R k` is evaluated at real horizons `u*·m`. A user must extend a machine family's bound from
  integer horizons (or P0055's binomial average) to real arguments, e.g. as a nondecreasing or concave function of the
  horizon (Jensen for P0055's `E[R(Bin(T, γ))]`).

**Why.** P0150 claims that (★) R(T) ≤ C·√(nT/q) + K·R_B(qT), iterated from the trivial base, gives
Õ(n^{1−σ_k}T^{σ_k}) at depth k and Õ(√(nT)) at depth ⌈log₂ log₂ T⌉ + 1. This PR checks that implication, exports the
rate choice, and fixes one condition.

**Proved** (`Pool/P0165/Recursion.lean`).
- `Pool.P0165.eps` with `Pool.P0165.eps_pos`, `Pool.P0165.eps_le_half`, `Pool.P0165.eps_succ_le` (ε_{k+1} ≤ ε_k/2) and
  `Pool.P0165.eps_le_pow` (ε_k ≤ 2^{−(k+1)}).
- `Pool.P0165.ustar C K ε Tp = (C/(K·A·Tp^ε))^{1/(1+ε)}` with A = 4C²K, and `Pool.P0165.ustar_mem`: 0 < u* ≤ u₀ when
  C, K ≥ 1, 0 < u₀ ≤ 1, C/K ≤ u₀², 0 < ε ≤ 1/2, Tp ≥ 1.
- `Pool.P0165.small_horizon`: for 0 < m ≤ n and 0 < ε ≤ 1/2, m ≤ √(nm)·(m/n)^ε. Horizons below n are paid by the
  trivial bound.
- `Pool.P0165.stepAt`: at m ≥ n, if (★) holds at u = ustar C K ε (m/n) and the depth-k bound is A·√(nm')·(m'/n)^ε at
  every horizon, then the depth-(k+1) bound at m is ≤ A·√(nm)·(m/n)^{ε/(2+2ε)}. `Pool.P0165.step`: the same from (★)
  for every u ∈ (0, u₀] (via `ustar_mem`).
- **`Pool.P0165.rate_rec_at`** and **`Pool.P0165.rate_rec`**: R k m ≤ 4C²K·√(nm)·(m/n)^{ε_k} for every k and m > 0,
  under the two forms of hstep above. The constant A = 4C²K is the same at every depth, confirming P0150's "constants
  do not compound".
- **`Pool.P0165.rate_rec_sqrt_at`** and **`Pool.P0165.rate_rec_sqrt`** (via `Pool.P0165.pow_eps_le_two`): for
  n ≤ m ≤ n·2^{2^{k+1}}, R k m ≤ 8C²K·√(nm). So depth k = ⌈log₂ log₂(T/n)⌉ suffices at horizon T.

**Correction to P0150 §4.** P0150 says the constraint u ≤ c₀/(SR) holds "if K ≥ C·SR/c₀ and a ≥ 1", deriving
u^{1+ε} ≤ C/K ≤ c₀/(SR). That gives u ≤ (c₀/(SR))^{1/(1+ε)}, which is **larger** than u₀ = c₀/(SR) when u₀ < 1, so
the optimizing u may be inadmissible. The condition used here, C/K ≤ u₀² (i.e. K ≥ C·(SR/c₀)²), is sufficient
(u^{1+ε} ≤ C/K ≤ u₀² ≤ u₀^{1+ε}, `ustar_mem`). K is an upper bound and can be inflated, so only polylog factors
change. The headline of P0150 is unaffected.

**Tests** (`Pool/P0165/Tests.lean`).
- ε₁ = 1/6 (T-exponent 2/3) and ε₂ = 1/14 (T-exponent 4/7), as in P0150's table.
- **Informative instance** `Pool.P0165.Tests.Rrec`: the recursion itself, at the explicit rates, from the exact trivial
  base R 0 m = m, with C = K = 1: R (k+1) m = min(m, √(nm/u*) + R k (u*m)) for m ≥ n. `rate_rec_at` applies to it
  (`Pool.P0165.Tests.rate_rec_at_instance`). At depth 1 it exceeds √(nm) (`Pool.P0165.Tests.Rrec_one_not_sqrt`:
  R 1 64 > 8 = √(1·64) at n = 1), so the conclusion is not trivially true for it and the factor (m/n)^{ε_k} is needed.
- Satisfiability of the infimum form: `Pool.P0165.Tests.Rmin n k m := min m √(nm)` (n ≥ 1) satisfies the hypotheses
  of `rate_rec`/`rate_rec_sqrt` with C = K = u₀ = 1. This instance only shows the hypotheses are satisfiable: it
  already satisfies the conclusion trivially.
- Negative control `Pool.P0165.Tests.trivial_not_eps1`: the trivial base m is not ≤ √(nm)·(m/n)^{1/6} (n = 1, m = 64),
  so the recursion must start at ε₀ = 1/2.
