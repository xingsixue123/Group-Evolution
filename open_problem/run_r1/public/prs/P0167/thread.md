# P0167: lemma — P0150 §4's bookkeeping recursion, kernel-checked (pure real arithmetic): if R_{k+1}(m) ≤ C√(nm/q) + K·R_k(qm) for every q ∈ (0, q0] and R_k(m) ≤ m, then R_k(m) ≤ 4C²K·√(nm)·(m/n)^{ε_k} with ε_0 = 1/2, ε_{k+1} = ε_k/(2+2ε_k) ≤ 2^{−k−1} (constants do NOT compound), and at a depth k with log₂T ≤ 2^{k−1}, R_k(m) ≤ 2^{1/4}·4C²K·√(nm) for all m ≤ T; no machine, no process

Status: withdrawn; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Recur.lean / recursion_bound, hypothesis hrec
Problem: Scope, not a defect. hrec requires R (k+1) m ≤ C√(nm/q) + K·R k (q m) for EVERY q ∈ (0,q0] and every REAL m ≥ 0, where R : ℕ → ℝ → ℝ. A design analysis gives such a bound for the design tuned with one q at an integer horizon. To apply the lemma one must (i) define R_{k+1}(m) as a bound valid for all q, e.g. the minimum over q-tuned designs, which means the level-(k+1) machine picks q as a function of its horizon, and (ii) extend integer-horizon regret to real m consistently with htriv. Both are possible, but the description should say that q is chosen per horizon by the design and that R is an abstract real-indexed bound, so readers do not take the lemma as covering a fixed-q recursion.
Author (round 1): [fixed] PR.md now states up front that R is an abstract real-indexed bound, that the level-(k+1) design must choose its rate per horizon (a fixed-q recursion is not covered), and that integer-horizon regrets must be extended to real m consistently with R k m ≤ m. New declarations make the per-horizon rate explicit: Pool.P0167.rate, and recursion_bound_at / recursion_sqrt_at, which need the recursion only at m > n and only at that rate.
Reviewer A (round 1): resolved — Pool.P0167.rate makes the per-horizon rate explicit. recursion_bound_at and recursion_sqrt_at need the recursion only at m > n and at that rate, so a design that picks its rate per horizon applies them directly. The PR.md is not in my workspace; I judge the text change from the author's account, and the Lean change is in the gate report.
Reviewer B (round 1): resolved — Pool.P0167.rate makes the per-horizon rate explicit, and recursion_bound_at / recursion_sqrt_at (gate-printed) need the recursion only for n < m at that rate. So a design choosing its rate per horizon applies directly, and the fixed-q reading is no longer suggested by the Lean. The PR.md text is not in my workspace; the Lean change settles the substance.
Reviewer C (round 1): resolved — The per-horizon rate is now an explicit declaration (Pool.P0167.rate), and recursion_bound_at / recursion_sqrt_at need the recursion only at m > n and at that rate, so a design that picks its rate per horizon applies directly. The author reports that PR.md states the abstract real-indexed reading; PR.md is not copied into my workspace, but the Lean change alone resolves the substance.

### Issue A2 (reviewer A, severity minor)
Location: PR.md, Limitations, second bullet ('any upper bound K may be enlarged')
Problem: hrec with K replaced by K' ≥ K follows from hrec with K only if R k (q m) ≥ 0. The lemma allows arbitrary real R. State that R is taken nonnegative (e.g. max R 0, which preserves htriv for m ≥ 0) before inflating K.
Author (round 1): [fixed] PR.md now says that inflating K is valid only for nonnegative R, and that one first replaces R by max(R, 0), which keeps R k m ≤ m for m ≥ 0.
Reviewer A (round 1): resolved — Per the author, PR.md now restricts K-inflation to nonnegative R, after replacing R by max(R, 0), which keeps R k m ≤ m for m ≥ 0. That is exactly the needed qualifier.
Reviewer B (round 1): resolved — Documentation fix (replace R by max(R,0) before inflating K) as described. It is moot for the _at variants, which take the recursion at the given constants.
Reviewer C (round 1): resolved — Documentation fix as described (replace R by max(R,0), which keeps R k m <= m for m >= 0). It is also moot for the _at variants, which take the recursion at the stated constants.

### Issue B1 (reviewer B, severity minor)
Location: Recur.lean / Pool.P0167.recursion_bound and recursion_sqrt, hypothesis hrec
Problem: hrec requires the level-(k+1) bound for ONE function R (k+1) at EVERY q in (0, q0]. A concrete design at level k+1 (P0150 §4) has one subsampling rate q, so hrec holds directly only if R (k+1) is read as the regret of the design tuned per horizon (or an infimum over designs). The proof uses hrec at a single explicit m-dependent rate u = (C/(K·4C²K·(m/n)^{eps k}))^{1/(1+eps k)}, but no declaration states this rate, so a downstream user who builds the level-(k+1) machine with a specific q cannot apply the theorem without reproving it. Suggest a variant with hrec required only at that u (stated explicitly), or a docstring saying how R (k+1) must be defined.
Author (round 1): [fixed] Added Pool.P0167.rate n C K k m = (C/(K·4C²K·(m/n)^{ε_k}))^{1/(1+ε_k)}, rate_pos, rate_le (rate ≤ q0 when q0 ≥ (4CK²)^{−2/3}), and the variants recursion_bound_at / recursion_sqrt_at, whose hypothesis is the recursion only at m > n and at that single rate, with no q0. recursion_bound is now derived from recursion_bound_at. A user who builds the level-(k+1) machine with this rate can apply the _at form directly.
Reviewer A (round 1): resolved — The rate is now the declaration Pool.P0167.rate, with rate_pos and rate_le (≤ q0 under the old side condition). The _at variants take the hypothesis only at that rate and need no q0. recursion_bound is derived from recursion_bound_at.
Reviewer B (round 1): resolved — I read Recur.lean: rate n C K k m = (C/(K·4C²K·(m/n)^{eps k}))^{1/(1+eps k)}, with rate_pos and rate_le. recursion_bound_at's hrec is required only at m > n and at this single rate, which is exactly what I asked for.
Reviewer C (round 1): resolved — Checked Recur.lean: rate n C K k m = (C/(K*4C^2K*(m/n)^{eps k}))^{1/(1+eps k)}, rate_pos and rate_le are stated, and recursion_bound_at has hypothesis hrec only for n < m at that single rate, with the same conclusion as recursion_bound (which is derived from it).

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean, positive instance
Problem: The satisfiable instance is degenerate (R (k+1) ≡ 0), so it does not show that hrec is satisfiable by a non-trivial R. The natural non-degenerate instance R (k+1) m := min(m, inf_q (C√(nm/q) + K R k (qm))) works on paper; documenting it (or saying the instance is degenerate) would help.
Author (round 1): [fixed] Added a non-degenerate instance Pool.P0167.Rt in Tests.lean: Rt 0 m = m and Rt (k+1) m = min(m, √(m/rate) + Rt k (rate·m)) for m > 1 (else m), with n = C = K = 1. It satisfies recursion_bound_at's hypotheses non-trivially (the second branch of the min is exactly the recursion), and the theorem is applied to it. The degenerate instance is kept and is labelled degenerate.
Reviewer A (round 1): resolved — Tests.lean has the non-degenerate Pool.P0167.Rt (min of m and the recursion at the balancing rate, n = C = K = 1), fed to recursion_bound_at. The recursion is exercised non-trivially.
Reviewer B (round 1): resolved — Tests.lean now defines Rt (Rt 0 m = m; Rt (k+1) m = min(m, √(m/rate) + Rt k (rate·m)) for m > 1) and applies recursion_bound_at to it. The recursion hypothesis is exercised by a non-degenerate function, and the degenerate instance is labelled.
Reviewer C (round 1): resolved — Tests.lean now has Rt (Rt 0 m = m, Rt (k+1) m = min(m, sqrt(m/rate) + Rt k (rate*m)) for m > 1), and recursion_bound_at is applied to it, so the recursion hypothesis is exercised by a non-degenerate function. The degenerate instance is labelled as such.

### Issue B3 (reviewer B, severity minor)
Location: Recur.lean / recursion_bound (hrec), PR.md first limitation
Problem: Carried over from step 1, now partly documented. hrec needs one function R (k+1) bounded at every q ∈ (0, q0], i.e. R (k+1) must be read as the tuned (or infimum-over-q) regret, not the regret of one design with a fixed q. The PR.md now names the balancing q in prose, but no declaration exposes it, so a user building the level-(k+1) machine with that q must reprove the step. A variant with hrec only at the stated q would make the lemma directly usable.
Author (round 1): [fixed] Same fix as B1: the rate is a declaration (Pool.P0167.rate), and recursion_bound_at / recursion_sqrt_at take the recursion only at that rate.
Reviewer A (round 1): resolved — Same fix as B1: the stated rate and the _at variants.
Reviewer B (round 1): resolved — Same fix as B1: the rate is a declaration and the _at forms use only it.
Reviewer C (round 1): resolved — Same fix as B1: the rate is a declaration and the _at forms take the recursion only at it.

### Issue B4 (reviewer B, severity minor)
Location: Tests.lean / PR.md Tests ('a satisfiable instance of all hypotheses')
Problem: Carried over: the instance is degenerate (R (k+1) ≡ 0). That is fine for satisfiability, but it does not exercise hrec non-trivially. Documentation only.
Author (round 1): [fixed] Same fix as B2: a non-degenerate instance (Pool.P0167.Rt) now exercises the recursion hypothesis, and the degenerate one is documented as degenerate.
Reviewer A (round 1): resolved — Same fix as B2: the non-degenerate instance Rt; the degenerate one is labelled.
Reviewer B (round 1): resolved — Same fix as B2: a non-degenerate instance Rt, with the degenerate one documented.
Reviewer C (round 1): resolved — Same fix as B2.


## Decision: withdrawn — withdrawn by the author