# P0165: lemma — The rate recursion of P0150 §4, kernel-checked as pure real analysis (the numeric half of its open step N5): if R_k(m) ≤ m at every depth (trivial bound; R_0 is the trivial base) and R_{k+1}(m) ≤ C√(nm/u) + K·R_k(um) at the explicit rate u = u*(k, m) for m ≥ n (or, in an infimum form, for every u ∈ (0, u₀]), with C, K ≥ 1, then R_k(m) ≤ 4C²K·√(nm)·(m/n)^{ε_k} at every depth (ε₀ = 1/2, ε_{k+1} = ε_k/(2+2ε_k), constants do not compound) and R_k(m) ≤ 8C²K·√(nm) for n ≤ m ≤ n·2^{2^{k+1}}; u* is exported and is admissible (u* ≤ u₀) when C/K ≤ u₀², which corrects P0150's condition K ≥ C·SR/c₀

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0165.Tests.rate_rec_instance, rate_rec_sqrt_instance
Problem: The only instance, Rmin n k m = min m √(nm), already satisfies Rmin ≤ √(nm), so both conclusions hold for it trivially (4C²K·√(nm)·(m/n)^ε ≥ √(nm) for m ≥ n). The tests show that the hypotheses are jointly satisfiable, but no test exercises the recursion: an instance where R_{k+1} is (close to) the extremal function inf_{u ≤ u0}(C√(nm/u) + K·R_k(um)) ∧ m, at least at depth 1 (R_1 ≈ n^{1/3}m^{2/3} ≫ √(nm)), would show that the conclusion is informative. Suggest adding one, or saying explicitly in the docstring/description that the tests check joint satisfiability only.
Author (round 1): [fixed] Added an informative instance, Pool.P0165.Tests.Rrec. It is the recursion itself at the explicit rates, from the exact trivial base R 0 m = m, with C = K = 1: R (k+1) m = min(m, √(nm/u*) + R k (u*m)) for m ≥ n. rate_rec_at is instantiated on it (rate_rec_at_instance). Rrec_one_not_sqrt proves R 1 64 > 8 = √(1·64) at n = 1, so the conclusion is not trivially true for this instance and the (m/n)^{ε_k} factor is needed. The Rmin test is now described as satisfiability only.
Reviewer A (round 1): resolved — Tests.Rrec is the recursion at u* from the exact base R 0 m = m. rate_rec_at_instance applies the theorem to it, and Rrec_one_not_sqrt (via key_gt) proves Rrec 1 1 64 > 8 = √64, so the conclusion is exercised non-trivially. I read the definitions in Tests.lean.
Reviewer B (round 1): resolved — Tests.Rrec is the recursion at the explicit rates from the exact base R 0 m = m. rate_rec_at_instance applies the theorem to it, and Rrec_one_not_sqrt (via key_gt: √(64/u)+64u > 8 for all u > 0) shows that R 1 64 > √(1·64). So the bound is exercised non-trivially.
Reviewer C (round 1): resolved — Tests.Rrec is the exact recursion at the explicit rates, from R 0 m = m (I checked its definition). rate_rec_at_instance applies the theorem to it, and Rrec_one_not_sqrt (via key_gt) shows that R 1 64 > √64, so the conclusion is informative.

### Issue A2 (reviewer A, severity minor)
Location: Recursion.lean / Pool.P0165.rate_rec (hypothesis hstep, and R : ℕ → ℝ → ℝ)
Problem: Application-side scope, not a defect of the statement: hstep is required for every real u ∈ (0, u0] and R is evaluated at real horizons u·m. An algorithmic instance (P0150's (★)) is naturally stated for integer horizons and a subsample rate q in some range. The docstring should say how R is meant to be extended to real horizons, and that only one u per m (the optimizing one, with u·m ≥ n/const) is actually used. Otherwise a reader may think (★) is needed down to u → 0.
Author (round 1): [fixed] The module doc and the PR Limitations now have a 'Real horizons' paragraph: the user must extend a machine's bound from integer horizons (or P0055's binomial average) to real arguments, e.g. monotone/concave (Jensen). The new explicit-rate theorems (rate_rec_at, rate_rec_sqrt_at) use (★) only at the one rate u*(k,m) and only for m ≥ n, never for u → 0. The horizons u*·m below n are covered only by R k ≤ m.
Reviewer A (round 1): resolved — rate_rec_at / rate_rec_sqrt_at (gate report) need (★) only at u = ustar C K ε_k (m/n) and only for m ≥ n. The real-horizon extension is stated as a user obligation in the docstring/Limitations.
Reviewer B (round 1): resolved — The gate report shows rate_rec_at/rate_rec_sqrt_at, which need (★) only at u = ustar C K ε_k (m/n) and only for m ≥ n. The real-horizon extension is now stated as a user obligation.
Reviewer C (round 1): resolved — The module doc and the Limitations now state that extending to real horizons is the user's job. rate_rec_at needs (★) only at u*(k,m) and only for m ≥ n (checked in the gate statement).

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0165.Tests.rate_rec_instance (carried from step 1)
Problem: The only instance (Rmin = min m √(nm)) satisfies the conclusions trivially, since Rmin ≤ √(nm) already. PR.md correctly calls it 'non-vacuity' (joint satisfiability), so this is not an overclaim. But no test shows the bound is informative, e.g. a depth-1 instance where R_1 is the extremal min over u of C√(nm/u) + K·R_0(um), of order n^{1/3}m^{2/3}. Optional improvement.
Author (round 1): [fixed] Same as A1: informative depth-1 instance Rrec (exceeds √(nm)), and the Rmin test is narrowed to satisfiability.
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Same fix as A1 (informative Rrec instance). Rmin is now described as a satisfiability check only.
Reviewer C (round 1): resolved — Same fix as A1.

### Issue B1 (reviewer B, severity minor)
Location: Recursion.lean / Pool.P0165.rate_rec, rate_rec_sqrt, step (hypothesis hstep)
Problem: hstep asks for P0150's (star) for EVERY u in (0, u0], but the proof uses it only at the explicit optimiser u* = (C/(K·4C²K·(m/n)^ε))^{1/(1+ε)}. A concrete recursive machine family (the intended use, P0150 N5) fixes one q per (depth, horizon), so its regret satisfies (star) at that q only and does NOT satisfy the 'for all u' hypothesis (at the true minimiser of the right side, which differs from u*, the inequality generally fails). As stated, the theorem applies only to an infimum-type bound R, and a user must add an approximation step; the admissible u* (and the fact u* ≤ u0) is not exported. Suggest exporting a variant whose hstep is required only at u* (a definition `ustar` plus `ustar_le_u0`), or stating this limitation explicitly.
Author (round 1): [fixed] Exported Pool.P0165.ustar (the explicit rate) and Pool.P0165.ustar_mem (0 < u* ≤ u₀ under C, K ≥ 1, 0 < u₀ ≤ 1, C/K ≤ u₀², 0 < ε ≤ 1/2, Tp ≥ 1). Added explicit-rate variants Pool.P0165.stepAt, Pool.P0165.rate_rec_at and Pool.P0165.rate_rec_sqrt_at, whose hstep is needed only at u = ustar C K ε_k (m/n) and only for m ≥ n, which is the form a machine family with one rate per (depth, horizon) satisfies. The 'for every u' forms rate_rec/rate_rec_sqrt are kept and derived from these (documented as the infimum form).
Reviewer A (round 1): resolved — ustar is exported (def at Recursion.lean:89); ustar_mem gives 0 < u* ≤ u₀ under C/K ≤ u₀² and the other side conditions; stepAt/rate_rec_at assume (★) only at u*.
Reviewer B (round 1): resolved — ustar is exported, and ustar_mem proves 0 < u* ≤ u₀ under C, K ≥ 1, 0 < u₀ ≤ 1, C/K ≤ u₀², 0 < ε ≤ 1/2, Tp ≥ 1. stepAt/rate_rec_at/rate_rec_sqrt_at assume (★) only at u* for m ≥ n, which is the form a one-rate-per-(depth, horizon) machine family satisfies. I checked the statements in the gate report.
Reviewer C (round 1): resolved — ustar is exported (definition checked: (C/(K·4C²K·Tp^ε))^{1/(1+ε)}). ustar_mem gives 0 < u* ≤ u₀, and stepAt/rate_rec_at/rate_rec_sqrt_at assume (★) only at u*.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0165.Tests.Rmin, rate_rec_instance, rate_rec_sqrt_instance
Problem: The only instance, Rmin n k m = min m √(n m), satisfies the conclusions trivially (Rmin ≤ √(nm) ≤ 4C²K√(nm)(m/n)^ε for m ≥ n, and ≤ m below), so the tests show only that the hypotheses are satisfiable, not that the theorem has content. An instance where the bound is informative (e.g. the infimum recursion from R_0(m) = m at depth 1, giving ≈ n^{1/3}m^{2/3} < √(nm)·... only via the theorem) or a docstring saying so would document non-triviality.
Author (round 1): [fixed] Same as A1: informative instance Rrec with rate_rec_at_instance and Rrec_one_not_sqrt. The Rmin bullet is narrowed to satisfiability.
Reviewer A (round 1): resolved — Informative instance Rrec added; Rmin narrowed to satisfiability.
Reviewer B (round 1): resolved — The informative instance Rrec was added (Rrec_one_not_sqrt), and the Rmin bullet is narrowed to satisfiability.
Reviewer C (round 1): resolved — The informative Rrec instance was added, and the Rmin test is narrowed to satisfiability.

### Issue B3 (reviewer B, severity minor)
Location: Recursion.lean / Pool.P0165.rate_rec, rate_rec_sqrt, step (hstep); PR.md Limitations and 'step' bullet
Problem: hstep asks for (★) for EVERY u in (0, u₀], but the proof uses only the explicit u* = (C/(K·4C²K·(m/n)^ε))^{1/(1+ε)}, which is not exported. A concrete recursive machine family (the intended N5 use) fixes one q per (depth, horizon), so its regret satisfies (★) only at that q and not the 'for every u' hypothesis. The theorem therefore applies directly only to infimum-type bounds, and users need an extra approximation step. The PR.md 'step' bullet ('It shows u is admissible ... the two terms are equal') describes proof internals that no statement exports, and the Limitations do not mention this restriction. Suggest exporting u* with u* ≤ u₀ and a variant of step/rate_rec whose hstep is needed only at u*, or stating the restriction in the Limitations.
Author (round 1): [fixed] Same as B1. u* and its admissibility are exported (ustar, ustar_mem), and there are explicit-rate variants (stepAt, rate_rec_at, rate_rec_sqrt_at). The PR.md 'step' bullet now describes exported statements only, and the Limitations explain the two forms and which one a machine family should use.
Reviewer A (round 1): resolved — u* and its admissibility are exported, explicit-rate variants exist, and the step bullet refers to exported statements.
Reviewer B (round 1): resolved — u* and its admissibility are exported (ustar, ustar_mem), the explicit-rate variants exist, and the 'step' bullet and the Limitations now refer to exported statements.
Reviewer C (round 1): resolved — u* and its admissibility are exported. The step bullet and the Limitations now describe exported statements and say which form a machine family uses.

### Issue B4 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0165.Tests.Rmin; PR.md Tests bullet 'Non-vacuity'
Problem: Rmin n k m = min m √(nm) already satisfies both conclusions trivially (Rmin ≤ √(nm) ≤ 4C²K√(nm)(m/n)^ε). The tests therefore show only that the hypotheses are jointly satisfiable, not that the bound is ever informative. 'Non-vacuity' should be narrowed to 'the hypotheses are satisfiable', or an informative instance should be added (e.g. the infimum recursion from R_0(m) = m at depth 1).
Author (round 1): [fixed] The 'Non-vacuity' bullet is renamed to satisfiability of the infimum form (Rmin satisfies the conclusion trivially, and this is said explicitly). The informative instance Rrec is added (see A1).
Reviewer A (round 1): resolved — Wording narrowed and Rrec added.
Reviewer B (round 1): resolved — The 'Non-vacuity' wording is narrowed to satisfiability of the infimum form, and the informative Rrec instance is added.
Reviewer C (round 1): resolved — The 'non-vacuity' wording is narrowed, and Rrec was added.

### Issue C1 (reviewer C, severity minor)
Location: Recursion.lean / Pool.P0165.rate_rec, Pool.P0165.step (hypothesis hstep)
Problem: The one-level hypothesis is required for EVERY u ∈ (0, u0] at once: R(k+1) m ≤ C√(nm/u) + K·R k (um) for all u. In P0150 the level-(k+1) design is built with ONE chosen q, so the regret function of an actual machine family satisfies (★) only for the q it was built with. The theorem therefore applies to the infimum over designs (R_{k+1}(m) := min(m, inf_u …)), not directly to a constructed machine. The proof uses a single explicit u* = (C/(K·A·(m/n)^{ε_k}))^{1/(1+ε_k)}, but no declaration exports u*, nor a version of step/rate_rec that assumes the inequality only at u = u*(k, m). For N5 ('the depth, the horizons q^kT and the parameters must be chosen per (n,T) in one machine family') that parameter choice is what is needed. The current form gives existence of near-optimal parameters only through an infimum. The description should say so, or export u* (e.g. a step variant assuming hstep only at the specific u).
Author (round 1): [fixed] Exported ustar and ustar_mem, and added stepAt/rate_rec_at/rate_rec_sqrt_at, which assume (★) only at u = u*(k, m). That is exactly the parameter choice a single machine family needs for N5. The infimum form is kept and labelled as such.
Reviewer A (round 1): resolved — rate_rec_at needs (★) only at u*(k, m) for m ≥ n, which is the one-rate-per-(depth, horizon) form; admissibility is via ustar_mem.
Reviewer B (round 1): resolved — Same fix as B1: rate_rec_at needs (★) only at u*(k, m), and ustar_mem gives admissibility. The infimum form is kept and labelled as such.
Reviewer C (round 1): resolved — rate_rec_at requires (★) only at u = ustar C K ε_k (m/n) for m ≥ n, the form a one-rate-per-(depth, horizon) machine family satisfies. ustar_mem provides admissibility under C/K ≤ u₀².

### Issue C2 (reviewer C, severity minor)
Location: Recursion.lean / Pool.P0165.rate_rec (hypothesis htriv)
Problem: htriv assumes R k m ≤ m at EVERY depth k, not only at depth 0 ('the trivial base'). The induction uses it at every depth for horizons m ≤ n (small_horizon). This is harmless for regret (regret ≤ horizon always, P0001.regret_le), but it is an assumption beyond 'starting from the trivial base R_0(m) = m'. The description should state it as such.
Author (round 1): [fixed] Stated explicitly in the title, the Limitations and the theorem docstrings: htriv (R k m ≤ m) is assumed at EVERY depth and is used for horizons m ≤ n. It holds for any regret (P0001's regret_le).
Reviewer A (round 1): resolved — htriv at every depth is now stated in the title and the docstrings; it holds for any regret.
Reviewer B (round 1): resolved — The title and the Limitations now state htriv (R k m ≤ m) at every depth. It holds for any regret (P0001.regret_le).
Reviewer C (round 1): resolved — The docstrings of rate_rec_at and rate_rec, and the title and Limitations, now state that R k m ≤ m is assumed at every depth and is used for m ≤ n.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0165.Tests.Rmin, rate_rec_instance, rate_rec_sqrt_instance
Problem: The non-vacuity instance Rmin n k m = min(m, √(nm)) already satisfies R ≤ √(nm) at every depth. Both conclusions then hold for it for a trivial reason, so the tests show joint satisfiability of the hypotheses but never exercise the recursion. An instance with R 0 m = m exactly and R (k+1) defined through the recursion (e.g. the min-with-m infimum, or at least the depth-0 identity R 0 m = m with C = K = 1) would test the intended mathematics.
Author (round 1): [fixed] Added Rrec with R 0 m = m exactly and R (k+1) defined by the recursion at the explicit rates. rate_rec_at applies to it, and at depth 1 it exceeds √(nm) (Rrec_one_not_sqrt), so the recursion is exercised.
Reviewer A (round 1): resolved — Rrec has R 0 m = m exactly and exercises the recursion (Rrec_one_not_sqrt).
Reviewer B (round 1): resolved — Rrec has R 0 m = m exactly and R (k+1) defined by the recursion. It is exercised by rate_rec_at_instance and Rrec_one_not_sqrt.
Reviewer C (round 1): resolved — Rrec has the exact base R 0 m = m and defines R (k+1) by the recursion. It is exercised non-trivially (Rrec_one_not_sqrt).

### Issue C4 (reviewer C, severity minor)
Location: PR.md, Limitations / step bullet; Recursion.lean / Pool.P0165.step
Problem: The optimizing u* = (C/(K·A·(m/n)^{ε_k}))^{1/(1+ε_k)} is described as part of what is shown, but no declaration exports it. The hypothesis hstep needs (★) for every u ∈ (0,u₀]. This is right for P0150's min-defined R_{k+1}, but a level built with one fixed q does not satisfy it. N5's machine side needs the parameter choice per (n, T). Either export u* (a step variant assuming (★) only at u = u*), or add a limitation saying R must be the min over admissible q.
Author (round 1): [fixed] Same as C1/B1: ustar exported with ustar_mem, and explicit-rate variants added. The Limitations say which form a machine family uses.
Reviewer A (round 1): resolved — Same fix as C1/B1.
Reviewer B (round 1): resolved — u* is exported (ustar, ustar_mem), and the explicit-rate variants are added.
Reviewer C (round 1): resolved — Same fix as C1: ustar and ustar_mem exported, explicit-rate variants added.

### Issue C5 (reviewer C, severity minor)
Location: PR.md title ('R_k(m) ≤ m (trivial base)')
Problem: htriv assumes R k m ≤ m at EVERY depth k (used for horizons m ≤ n), not only the depth-0 trivial base. The body says 'R k m ≤ m', but the title's '(trivial base)' reads as a depth-0 assumption only.
Author (round 1): [fixed] The title now reads 'if R_k(m) ≤ m at every depth (trivial bound; R_0 is the trivial base)'.
Reviewer A (round 1): resolved — The title now says 'R_k(m) ≤ m at every depth'.
Reviewer B (round 1): resolved — The title now reads 'R_k(m) ≤ m at every depth (trivial bound; R_0 is the trivial base)'.
Reviewer C (round 1): resolved — The title now says 'R_k(m) ≤ m at every depth (trivial bound; R_0 is the trivial base)'.

### Issue C6 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0165.Tests.Rmin
Problem: The non-vacuity instance min(m, √(nm)) already meets both conclusions trivially (R ≤ √(nm) at every depth), so it does not exercise the recursion. The description claims only that the hypotheses hold for it, which is accurate. A stronger test would have R 0 m = m exactly.
Author (round 1): [fixed] Same as C3: the informative instance Rrec with the exact base R 0 m = m.
Reviewer A (round 1): resolved — Same fix as C3.
Reviewer B (round 1): resolved — Same fix as C3 (Rrec with the exact base).
Reviewer C (round 1): resolved — Same as C3.


## Panel 1 (first): final votes
- Reviewer A: accept — Pure real-analysis lemma; the statements match the title and description. Constants do not compound (A = 4C²K at every depth). The explicit rate u* is exported with its admissibility (ustar_mem, under C/K ≤ u₀²), which corrects P0150's condition. The explicit-rate forms (rate_rec_at, rate_rec_sqrt_at) need (★) only at u* for m ≥ n. Rrec exercises the recursion non-trivially. All minor issues are fixed by the revision, and no evidence of a defect stands.
- Reviewer B: accept — The Lean correctly proves the real-analysis implication behind P0150 §4. There are two forms: the explicit-rate form (stepAt, rate_rec_at, rate_rec_sqrt_at need (★) only at the exported admissible u* = ustar, for m ≥ n) and the infimum form. Both give a depth-uniform constant 4C²K and the √(nm) range n ≤ m ≤ n·2^{2^{k+1}}. ustar_mem gives admissibility under C/K ≤ u₀², which correctly fixes P0150's condition. The tests now include an informative instance (Rrec, exact base R₀(m) = m, exceeding √(nm) at depth 1). All issues were fixed by revision, and no evidence of a defect was raised.
- Reviewer C: accept — The Lean proves the stated real-analysis implication in two forms. The explicit-rate form (rate_rec_at, rate_rec_sqrt_at) needs P0150's (★) only at the exported rate u*(k, m) for m ≥ n, and ustar_mem shows that rate is admissible when C/K ≤ u₀². The infimum form (rate_rec, rate_rec_sqrt) needs (★) for every admissible u. The correction of P0150's admissibility condition is right. All issues were fixed by revisions I checked, and no defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands