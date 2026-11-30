# P0169: lemma — Closed form of P0150's self-recursion (the arithmetic of N5, abstract): if R_{k+1}(m) ≤ C·√(n·m/q) + K·R_k(q·m) at the explicit rate q = qOpt(k, m) whenever √(m/n) > A, and every R_k(m) ≤ m, then R_k(m) ≤ A·√(n·m)·(m/n)^{ε_k} for all m ≥ n, with ε_k = 1/(2^{k+2} − 2) and ONE constant A = max(4CK, C/(K·q₀), (K/C)³, 1) at every depth; (T/n)^{ε_k} ≤ 2 once 2^{k+1} ≥ log₂(T/n); no machine, no design

Status: withdrawn; review panels: 1; revisions: 1

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / last example ('Negative control: the trivial bound R k m ≤ m cannot be dropped')
Problem: The example proves only the arithmetic fact ¬(2·A·1 ≤ A·√1·1^{ε0}); it never instantiates recursion_bound with a family violating htriv, nor shows that the theorem's conclusion fails for such a family while hstep holds. As written it is not a control of the theorem's hypotheses. Either state it as: for R k m = 2A·m (which satisfies hstep? — needs checking) the conclusion fails, or relabel it as an arithmetic sanity check.

### Issue A2 (reviewer A, severity minor)
Location: Recur.lean / recursion_bound (form of the hypotheses)
Problem: R is a function of a REAL horizon and hstep is required at the specific rate qOpt n C K q0 k m (which depends on Aconst) with the inner term K·R k (q·m) at the real horizon q·m. A machine-level use needs (i) an extension of regret to real horizons satisfying htriv, and (ii) a subsampling lemma giving the recursion in exactly this form (P0055's form is (1/γ)·E[R(Bin(m,γ))], which becomes K·R_k(γm) only for a concave nondecreasing R_k or after a Jensen step). Nothing here is wrong, but the description should say the result is pure arithmetic on real-variable bounds and that matching hstep to a design is open.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean last example / PR.md Tests bullet 'Negative control: without htriv the conclusion can fail. R = 2A·m violates it'
Problem: The described control is stronger than the Lean: the example proves only the arithmetic ¬(2A·1 ≤ A·√1·1^{ε0}); it never exhibits a family satisfying hstep but not htriv for which recursion_bound's conclusion fails. (Such a family exists — R 0 m = 2A·m, R (k+1) ≡ 0 — so this is only a wording/test-strength point.) Either add that family with hstep proved, or describe the example as a numeric check that the conclusion at depth 0, m = n = 1 excludes R = 2A·m.

### Issue B1 (reviewer B, severity minor)
Location: Recur.lean / Pool.P0169.recursion_bound (hstep) and its intended use
Problem: R k is a function of a REAL horizon and the step must hold with the inner horizon exactly qOpt·m, at an m- and k-dependent rate qOpt. A machine-level Design-Z step (e.g. P0161's DZStepAt: fixed q, base horizon ⌈4qT⌉, integer horizons) does not directly give this form. Monotone extension and ceiling/factor slack must be absorbed by the user and are not provided here. The statement is correct; the description should say that applying it needs a real-horizon, monotone regret function and a step at the rate qOpt.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean / last example ('negative control')
Problem: It proves ¬(2A ≤ A·√1·1^ε) for a specific number. That does not show htriv is needed by recursion_bound: no instance of the theorem's hypotheses minus htriv is exhibited with a false conclusion. It is a sanity check of arithmetic, not a negative control.

### Issue B3 (reviewer B, severity minor)
Location: PR as a whole
Problem: Near-overlap with P0167 (under review: the same recursion and exponents, with a for-all-q hypothesis and constant 4C²K). The relation (weaker hypothesis here, different constant) should be stated to avoid two parallel pool items.

### Issue B4 (reviewer B, severity minor)
Location: PR.md Tests / Tests.lean last example
Problem: The description says the negative control shows 'without htriv the conclusion can fail'. The Lean only proves ¬(2A ≤ A·√1·1^ε), a numeric fact. No instance of recursion_bound's other hypotheses without htriv is exhibited. The wording overstates what the test shows; call it an arithmetic sanity check, or build R = 2A·m with hstep satisfied.

### Issue B5 (reviewer B, severity minor)
Location: PR.md
Problem: No mention of P0167 (under review), which proves the same recursion and exponents with a for-all-q hypothesis and constant 4C²K. The relation should be stated (this PR's hypothesis is weaker: one rate per (k, m)).

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean (positive control)
Problem: The only instantiation of recursion_bound(_forall) is the zero family R ≡ 0, for which the conclusion is trivially true. The tests show the hypotheses are satisfiable but never exhibit a family where the bound is informative (below the trivial m). An instance such as the extremal recursive family R0 m = m, R(k+1) m = min(m, C√(nm/qOpt)+K·R k (qOpt·m)) (which my numeric check shows is strictly below m and within the bound) would document that the theorem has content; otherwise describe the test as 'hypotheses satisfiable' only.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean (negative control)
Problem: The 'negative control' only proves ¬(2A ≤ A) at m = n = 1; it does not construct a family R violating htriv but satisfying the recursion hypothesis for which the conclusion fails, so it does not show that htriv cannot be dropped from the theorem. Either rephrase its docstring (it shows the conclusion's value at depth 0, m = n is A·n) or build a genuine family.

### Issue C3 (reviewer C, severity minor)
Location: Recur.lean / recursion_bound (interface, docstring)
Problem: R k is a function of a REAL horizon and the recursion evaluates it at the non-integer horizon qOpt·m. A machine family's regret is defined at integer horizons and P0055's subsampling gives (1/q)·E[R_A(Binomial(m,q))], not R_A(q m); turning that into the hypothesis needs an extension of R to real horizons (e.g. concavity/Jensen or monotone rounding) that this PR does not provide. Worth one sentence in the limitations so N5 users know the bridge is open.

### Issue C4 (reviewer C, severity minor)
Location: PR.md Tests bullet 'Negative control: without htriv the conclusion can fail' / Tests.lean
Problem: The test only proves not(2A <= A) at m = n = 1; it does not show that R = 2A*m satisfies hstep for all large m, so it does not establish that the theorem fails without htriv. Rephrase as 'R = 2A*m exceeds the conclusion at depth 0, m = n = 1' or build a family satisfying hstep.

### Issue C5 (reviewer C, severity minor)
Location: Tests.lean positive control
Problem: Only the zero family is instantiated, for which the conclusion is trivial; no test shows the bound is informative. PR.md describes it accurately ('satisfies the hypotheses'), so this is a test-coverage suggestion only.


## Decision: withdrawn — withdrawn by the author