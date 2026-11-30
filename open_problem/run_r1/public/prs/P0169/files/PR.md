type: lemma
title: Closed form of P0150's self-recursion (the arithmetic of N5, abstract): if R_{k+1}(m) ≤ C·√(n·m/q) + K·R_k(q·m) at the explicit rate q = qOpt(k, m) whenever √(m/n) > A, and every R_k(m) ≤ m, then R_k(m) ≤ A·√(n·m)·(m/n)^{ε_k} for all m ≥ n, with ε_k = 1/(2^{k+2} − 2) and ONE constant A = max(4CK, C/(K·q₀), (K/C)³, 1) at every depth; (T/n)^{ε_k} ≤ 2 once 2^{k+1} ≥ log₂(T/n); no machine, no design
tags: recursion, boosting, upper-bound, arithmetic

**Limitations first.**
- **Pure real analysis.** `R : ℕ → ℝ → ℝ` is an abstract family of numbers (intended: the regret bound of the
  depth-k design at horizon m). No machine, no design, no probability. Nothing here proves P0150's per-level
  inequality (★) `R(T) ≤ C·√(nT/q) + K·R(qT)`. That is the open design work (P0136 S1–S5, P0150 N1–N4).
- **What the user must supply**, at depth k+1 and every horizon m ≥ n with √(m/n) > A:
  `R (k+1) m ≤ C·√(n·m/q) + K·R k (q·m)` at the **specific** rate q = `qOpt n C K q₀ k m`
  (`qOpt_spec`: 0 < q ≤ q₀, and the inner horizon q·m ≥ n). The user must also supply the trivial bound
  `R k m ≤ m` (true for every P0001 machine, `Pool.P0001.regret_le`).
  - C and K must be the same at all depths. P0150's C and K are polylog in the outer (n, T), so they dominate the
    inner levels' constants (monotone in the horizon). That monotonicity is the user's to check.
  - `recursion_bound_forall` is the variant whose hypothesis holds for every q ∈ (0, q₀].
- Horizons and the inner horizon q·m are **real** numbers. A design indexed by natural horizons must round, i.e.
  extend its bound to real m monotonically. That step is not done here.
- Only the √(n·m)·(m/n)^ε part is tracked. It starts from the trivial base R₀(m) ≤ m, as in P0150's revised §4. An
  extra term like P0121's n·√m is not handled.

**Why.** P0150 §4 claims that the recursion R(T) ≤ C√(nT/q) + K·R(qT), started from the trivial base, gives
Õ(n^{1−σ_k}T^{σ_k}) with σ_k = 2^k/(2^{k+1}−1), and Õ(√(nT)) at depth ⌈log₂log₂T⌉+1, **without compounding constants**
(the fixed point a ↦ 2√(CKa)). This PR kernel-checks that arithmetic.
- √(n·m)·(m/n)^{ε_k} = n^{1−σ_k}·m^{σ_k} with σ_k = 1/2 + ε_k = 2^{k+1}/(2^{k+2}−2) = 2^k/(2^{k+1}−1). These are
  P0150's exponents: 2/3, 4/7, 8/15, ….
- The constant A does **not** grow with the depth k.

**`Pool/P0169/Recur.lean`**
- `Pool.P0169.eps`: ε_k = 1/(2^{k+2} − 2). Facts: `eps_zero` (= 1/2), `eps_succ` (ε_{k+1} = ε_k/(2(1+ε_k))),
  `eps_pos`, `eps_le_half`.
- `Pool.P0169.step_alg`: the one-step algebra, C·q^{−1/2} + K·A·q^{1/2}·(q·r)^{ε} ≤ A·r^{δ/2} for q = λ·r^{−δ},
  δ = ε/(1+ε), λ = C/(K·A), when 4CK ≤ A and λ ≤ 1. The two summands each equal √(CKA).
- `Pool.P0169.Aconst`: A = max(max(4CK, C/(K·q₀)), max((K/C)³, 1)). `Aconst_props` gives its four lower bounds.
- `Pool.P0169.qOpt`: q = C/(K·A)·(m/n)^{−ε_k/(1+ε_k)}. `Pool.P0169.qOpt_spec`: if √(m/n) > A then
  0 < q ≤ q₀ and n ≤ q·m.
- **`Pool.P0169.recursion_bound`**: under `htriv` (R k m ≤ m for m ≥ 0) and `hstep` (the recursion at q = qOpt
  for m ≥ n with √(m/n) > A), every R k m ≤ A·√(n·m)·(m/n)^{ε_k} for m ≥ n. Induction on k:
  - for small horizons (√(m/n) ≤ A) the trivial bound suffices;
  - otherwise one step at qOpt with the induction hypothesis at the inner horizon q·m ≥ n, and `step_alg`.
- `Pool.P0169.recursion_bound_forall`: the same conclusion from the recursion for every q ∈ (0, q₀].
- **`Pool.P0169.depth_bound`**: if log₂(T/n) ≤ 2^{k+1} (and n ≤ T), then (T/n)^{ε_k} ≤ 2. So at depth
  k ≥ log₂log₂(T/n) − 1, R_k(T) ≤ 2A·√(nT).

**Tests (`Pool/P0169/Tests.lean`).**
- ε₁ = 1/6 and ε₂ = 1/14.
- `rate_one`: √(n·m)·(m/n)^{ε₁} = n^{1/3}·m^{2/3} (depth 1 is the n^{1/3}T^{2/3} rate).
- Positive control: the zero family satisfies the hypotheses of `recursion_bound_forall`.
- The base case is exact: √(n·m)·(m/n)^{ε₀} = m.
- Negative control: without `htriv` the conclusion can fail. R = 2A·m violates it at depth 0, m = n = 1.
