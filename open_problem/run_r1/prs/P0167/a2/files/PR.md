type: lemma
title: P0150 §4's bookkeeping recursion, kernel-checked (pure real arithmetic): if R_{k+1}(m) ≤ C√(nm/q) + K·R_k(qm) for every q ∈ (0, q0] and R_k(m) ≤ m, then R_k(m) ≤ 4C²K·√(nm)·(m/n)^{ε_k} with ε_0 = 1/2, ε_{k+1} = ε_k/(2+2ε_k) ≤ 2^{−k−1} (constants do NOT compound), and at a depth k with log₂T ≤ 2^{k−1}, R_k(m) ≤ 2^{1/4}·4C²K·√(nm) for all m ≤ T; no machine, no process
tags: recursion, upper-bound, bookkeeping
depends: P0150

**Limitations up front.**
- This is arithmetic only. It checks the recursion step of P0150 §4 (the "constants do not compound" invariant and the
  depth). It proves nothing about Design Z: the hypothesis `hrec` is P0150's inequality (★), which is open (P0136's
  S1–S5 and P0150's N1–N5).
- `R k : ℝ → ℝ` is an **abstract real-indexed bound**, not the regret of one machine. To apply the lemma, level k+1
  must be the design that **chooses its subsampling rate per horizon m**, and integer-horizon regrets must be
  extended to real m consistently with `R k m ≤ m`. A recursion with one FIXED q at every horizon is not covered.
- Two forms are given. `recursion_bound_at` needs the recursion only at m > n and only at the explicit balancing rate
  `Pool.P0167.rate n C K k m = (C/(K·4C²K·(m/n)^{ε_k}))^{1/(1+ε_k)}`. A level-(k+1) design built with that rate can use
  it directly. `recursion_bound` assumes the bound at every q ∈ (0, q0]. The balancing rate lies in (0, q0]
  (`rate_pos`, `rate_le`) whenever q0 ≥ (4CK²)^{−2/3}. In P0150's setting q0 = c₀/(SR), and this holds after inflating
  K. Inflating K in the hypothesis is valid only for nonnegative R: replace R by max(R, 0) first, which keeps
  `R k m ≤ m` for m ≥ 0.

**What is proved** (`Recur.lean`).
- `Pool.P0167.eps`: ε₀ = 1/2, ε_{k+1} = ε_k/(2 + 2ε_k); `eps_pos`, `eps_le_half`, and `eps_le_pow : ε_k ≤ (1/2)^{k+1}`.
- `Pool.P0167.recursion_bound_at`: the same conclusion as below, with the recursion required only at m > n and at the
  rate `Pool.P0167.rate n C K k m`, and no q0. `rate_pos`, `rate_le`: that rate is in (0, q0] when q0 ≥ (4CK²)^{−2/3}.
- `Pool.P0167.recursion_bound` (derived from the `_at` form): for 1 ≤ n, 1 ≤ C, 1 ≤ K, (4CK²)^{−2/3} ≤ q0, any `R : ℕ → ℝ → ℝ` with
  `R k m ≤ m` (m ≥ 0) and `R (k+1) m ≤ C·√(n·m/q) + K·R k (q·m)` for all m ≥ 0 and q ∈ (0, q0] satisfies
  `R k m ≤ 4C²K·√(n·m)·(m/n)^{ε_k}` for every k and every m ≥ 0. The constant 4C²K is the same at every level (P0150's
  invariant A = 4C²K with 2C·(K·A)^{1/2} = A). Below n the trivial bound gives the claim (since (m/n)^{1/2} ≤ (m/n)^ε for
  m ≤ n). Above n the step uses q = (C/(K·A·(m/n)^ε))^{1/(1+ε)}, where the two terms balance.
- `Pool.P0167.pow_eps_le`: if 1 ≤ n, 0 ≤ m ≤ T, k ≥ 1 and log₂T ≤ 2^{k−1}, then (m/n)^{ε_k} ≤ 2^{1/4}.
- `Pool.P0167.recursion_sqrt` and `Pool.P0167.recursion_sqrt_at` (the latter with the `_at` hypothesis): hence `R k m ≤ 2^{1/4}·(4C²K)·√(n·m)` for every m ≤ T at such a depth, e.g.
  k = ⌈log₂ log₂ T⌉ + 1 (P0150's depth).

So P0150 §4's claims (T-exponents σ_k = 1/2 + ε_k = 2^k/(2^{k+1}−1), constants bounded by 4C²K at every level, and
2^{1/4}·4C²K·√(nT) at depth ⌈log₂log₂T⌉+1) are correct as arithmetic, given (★) for every q ≤ q0 and the trivial base.

**Tests** (`Tests.lean`): ε₁ = 1/6 and ε₂ = 1/14 (σ = 2/3, 4/7); a degenerate satisfiable instance (levels ≥ 1 equal
to 0); a non-degenerate one, `Pool.P0167.Rt` (in Tests.lean), where level k+1 is the balancing-rate bound itself capped by m, run through
`recursion_bound_at`; a negative
control: the trivial R_k(m) = m violates the conclusion at k = 1, n = C = K = 1, m = 4096 (4096 > 1024), so the
recursion hypothesis is needed.
