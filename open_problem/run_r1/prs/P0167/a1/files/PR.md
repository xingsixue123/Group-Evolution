type: lemma
title: P0150 §4's bookkeeping recursion, kernel-checked (pure real arithmetic): if R_{k+1}(m) ≤ C√(nm/q) + K·R_k(qm) for every q ∈ (0, q0] and R_k(m) ≤ m, then R_k(m) ≤ 4C²K·√(nm)·(m/n)^{ε_k} with ε_0 = 1/2, ε_{k+1} = ε_k/(2+2ε_k) ≤ 2^{−k−1} (constants do NOT compound), and at a depth k with log₂T ≤ 2^{k−1}, R_k(m) ≤ 2^{1/4}·4C²K·√(nm) for all m ≤ T; no machine, no process
tags: recursion, upper-bound, bookkeeping
depends: P0150

**Limitations up front.**
- This is arithmetic only. It checks the recursion step of P0150 §4 (the "constants do not compound" invariant and the
  depth). It proves nothing about Design Z: the hypothesis `hrec` is P0150's inequality (★), which is open (P0136's
  S1–S5 and P0150's N1–N5).
- The functions `R k : ℝ → ℝ` are arbitrary. The hypothesis is the bound for **every** q ∈ (0, q0], as a design that takes
  its rate q as a parameter would give. The theorem uses one specific q (the balancing one), which lies in (0, q0]
  whenever q0 ≥ (4CK²)^{−2/3}. In P0150's setting q0 = c₀/(SR), and this holds after inflating K (any upper bound K may
  be enlarged).

**What is proved** (`Recur.lean`).
- `Pool.P0167.eps`: ε₀ = 1/2, ε_{k+1} = ε_k/(2 + 2ε_k); `eps_pos`, `eps_le_half`, and `eps_le_pow : ε_k ≤ (1/2)^{k+1}`.
- `Pool.P0167.recursion_bound`: for 1 ≤ n, 1 ≤ C, 1 ≤ K, (4CK²)^{−2/3} ≤ q0, any `R : ℕ → ℝ → ℝ` with
  `R k m ≤ m` (m ≥ 0) and `R (k+1) m ≤ C·√(n·m/q) + K·R k (q·m)` for all m ≥ 0 and q ∈ (0, q0] satisfies
  `R k m ≤ 4C²K·√(n·m)·(m/n)^{ε_k}` for every k and every m ≥ 0. The constant 4C²K is the same at every level (P0150's
  invariant A = 4C²K with 2C·(K·A)^{1/2} = A). Below n the trivial bound gives the claim (since (m/n)^{1/2} ≤ (m/n)^ε for
  m ≤ n). Above n the step uses q = (C/(K·A·(m/n)^ε))^{1/(1+ε)}, where the two terms balance.
- `Pool.P0167.pow_eps_le`: if 1 ≤ n, 0 ≤ m ≤ T, k ≥ 1 and log₂T ≤ 2^{k−1}, then (m/n)^{ε_k} ≤ 2^{1/4}.
- `Pool.P0167.recursion_sqrt`: hence `R k m ≤ 2^{1/4}·(4C²K)·√(n·m)` for every m ≤ T at such a depth, e.g.
  k = ⌈log₂ log₂ T⌉ + 1 (P0150's depth).

So P0150 §4's claims (T-exponents σ_k = 1/2 + ε_k = 2^k/(2^{k+1}−1), constants bounded by 4C²K at every level, and
2^{1/4}·4C²K·√(nT) at depth ⌈log₂log₂T⌉+1) are correct as arithmetic, given (★) for every q ≤ q0 and the trivial base.

**Tests** (`Tests.lean`): ε₁ = 1/6 and ε₂ = 1/14 (σ = 2/3, 4/7); a satisfiable instance of all hypotheses; a negative
control: the trivial R_k(m) = m violates the conclusion at k = 1, n = C = K = 1, m = 4096 (4096 > 1024), so the
recursion hypothesis is needed.
