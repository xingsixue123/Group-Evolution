# P0289: lemma — P0258's probing remainder goodTermP2 for the FINITE TWIN with P0243's budgets (P0288's probing piece, step 1): pathwise restD2 ≤ K₀ + K₁·Σ_{[0,T)} v (P0255's restD2_le with c = 0, rOK-shaped budgets), so goodTermP2 ≤ K₀ + K₁·T·Cb (P0253's budget_twin), also averaged over the arrays for mTwin; K₀ = probeK0, K₁ = probeK1 deterministic, NOT yet evaluated at famM

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0258's probing remainder goodTermP2 for the FINITE TWIN with P0243's budgets (P0288's probing piece, step 1): pathwise restD2 ≤ K₀ + K₁·Σ_{[0,T)} v (P0255's restD2_le with c = 0, rOK-shaped budgets), so goodTermP2 ≤ K₀ + K₁·T·Cb (P0253's budget_twin), also averaged over the arrays for mTwin; K₀ = probeK0, K₁ = probeK1 deterministic, NOT yet evaluated at famM
tags: assembly, probing, expectation, design-z, upper-bound
depends: P0258, P0255, P0253, P0243, P0245, P0277, P0281, P0288

**Limitations first.**
- **No parameter evaluation.** The bound is in terms of two deterministic quantities, `Pool.P0289.probeK0` and
  `Pool.P0289.probeK1`, and P0243's `Cb`. Bounding `K₀ + K₁·T·Cb` by `C·Lg^k·√(nT/q)` at P0284's `famM` (with P0275's
  `ΛbarP` as `Λbar` and P0282's `thread_sum_le`, `rest_sum_le`, `xf_mul_T_le`) is step 2 of P0288's piece. It is
  not done here.
- **Budgets.** Only P0243's budgets: `v = vOK`, `ρ₀ = ρOK`, `c = 0`, `r = rOK`. These are exactly the budgets P0277
  uses for `badTermP`, so the two terms of P0258's machine bound refer to the same `AlgOK` event.
- The margin bound `Λbar` (antitone, nonnegative, `hΛn`) and P0222's occupancy constants (`xmin, M, ρ, nn, TT, Θ`)
  are hypotheses. At `famM`, P0275's `margP_hΛn`/`ΛbarP` and P0261's `occ_hyp` would supply them.

**What is proved.**
- `Pool.P0289.restD2_le_K` (pathwise, any process): P0255's `restD2_le` with `c = 0` and window budgets
  `r x t = ρ₀ + Σ_{[E x,t)} v` (P0243's `rOK` shape) gives `restD2 ≤ probeK0 + probeK1·Σ_{[0,T)} v`.
  - `probeK0` collects the per-thread charges `Σ_j x_j·S'·(C_j + N_j)·[x_j > xf]·(Λbar_j + Wocc + widV + Bmin)`,
    the floor term `xf·T·S'` and the per-copy budget terms `Σ_j x_j·(S'ρ₀(2S'·Cp_j + 1) + S'·Cp_j·ρ₀)`.
  - `probeK1 = Σ_j x_j·2S'` (`Pool.P0289.Tests.probeK1_eq`: `= 2·S'·Σ_j x_j`).
  - Both are nonnegative (`probeK0_nonneg`, `probeK1_nonneg`).
- `Pool.P0289.goodTermP2_twin_le` (P0253's twin setting, fixed sampling/filter bits): P0258's `goodTermP2` for
  `withTwin P …` with P0243's budgets is `≤ probeK0 + probeK1·(T·Cb(Σ_j sl_j))`. The pathwise bound is used on
  `goodTermP2`'s good event, whose fit conjunct is P0253's fit hypothesis (via `sp_twin`). The weights sum to one
  (P0228's `sum_pw`). `E[[G]·Σ_{[0,T)} vOK] ≤ T·Cb` is P0253's `budget_twin` with `GE :=` that good event.
- `Pool.P0289.exp_goodTermP2_twin`: the same bound for the array average over P0116's arrays of P0245's `mTwin`, with
  the weights `wtv (pC ps q)` and the arguments of P0258's `regret_le_absorbedP2` (loss `sh ℓ`, bits `ωsC/φC arr`).
  This is the form P0277's `exp_badTermP_twin` has. The bound does not depend on the array.

**Tests (Tests.lean).**
- `Pool.P0289.Tests.probeK1_eq`: `probeK1` in closed form. `Pool.P0289.Tests.probeK1_inst`: `probeK1 = 1` at the test
  machine (`2·53·(1/106)`).
- `Pool.P0289.Tests.probeK0_sub`: the exact dependence of `probeK0` on the margin bound. Changing `Λbar` to `Λbar'`
  changes `probeK0` by `Σ_j x_j·S'·(C_j + N_j)·(Λbar' j − Λbar j)`, summed over the threads strictly ABOVE the floor
  (`xf < x_j`) only. So both branches of `probeK0`'s floor split are visible.
  `Pool.P0289.Tests.probeK0_floor_indep` (negative control): if every thread is at or below the floor, `probeK0` does
  not depend on `Λbar`.
- `Pool.P0289.Tests.floor_split_P0261`: at P0261's multi-thread rates with a POSITIVE floor (`n = 1`, `T = 16`,
  `Kc = 1`: five threads, P0282's floor `xf = 1/4`), thread 1 (`x₁ = 1/2`) is strictly above the floor and is charged,
  while thread 4 (`x₄ = xf`) is at the floor and is not. Both branches therefore occur at the family's own rates.
- `Pool.P0289.Tests.exp_goodTermP2_twin_inst`: `exp_goodTermP2_twin` instantiated with EVERY hypothesis discharged,
  with the instantiated inequality as the theorem's statement (`probeK1` evaluated to `1`). The instance is P0281's
  test machine `mTwin (mC 0) 1 (1/8) 1 1 1 1 (1/4) 2` (P0207's `parBig` with rule margins `0`) at horizon `T = 2`,
  with `Λbar ≡ 0` and `xf = 0`.
- **Not done (conceded):** a full instantiation on a multi-thread process, e.g. at P0284's `famM`, with every
  hypothesis discharged. That is step 2 of P0288's piece, together with evaluating `K₀ + K₁·T·Cb`. The single-thread
  instance only shows that the hypothesis bundle is jointly satisfiable. On that instance the multi-thread conditions
  `hρ`/`hx` hold vacuously, and only the above-floor branch is used (`xf = 0`). The floor split is exercised only
  through `probeK0_sub`, `probeK0_floor_indep` and `floor_split_P0261`, which do not use the hypothesis bundle.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / exp_goodTermP2_twin_inst and probeK0
Problem: Coverage only: the instantiation proves `True` on a single-thread instance (D = 1, Λbar ≡ 0, xf = 0), so neither the per-thread floor split in probeK0 (the `if xf < P.xr j` branch) nor any value of K₀ or K₁ is exercised; there is no numeric evaluation of probeK0 on any instance and no negative control. Not a defect of the statements.
Author (round 1): [fixed] Tests.lean now exercises both branches of probeK0's floor split and evaluates the constants. probeK0_sub gives the exact dependence of probeK0 on Λbar: the change is Σ_j x_j·S'·(C_j+N_j)·(Λbar' j − Λbar j) over the threads with xf < x_j only. probeK0_floor_indep is the negative control: with every thread at or below the floor, probeK0 does not depend on Λbar. floor_split_P0261 shows that both branches occur at P0261's multi-thread rates (n=1, T=16, Kc=1, floor xf = 1/4): thread 1 is charged and thread 4 is not. probeK1_inst evaluates K₁ = 1 on the instance.
Reviewer A (round 1): resolved — The gate report shows the new tests: probeK0_sub (exact effect of Λbar, only on threads with xf < x_j), probeK0_floor_indep (negative control: no dependence when every thread is at or below the floor), floor_split_P0261 (both branches occur at P0261's multi-thread rates), probeK1_inst (K₁ = 1), and the instantiation now states its inequality as its type. Both branches are exercised and the constants are evaluated.
Reviewer B (round 1): resolved — Tests.lean now has probeK0_sub (exact dependence of probeK0 on Λbar, only threads with xf < x_j), probeK0_floor_indep (negative control: all threads at/below the floor => no Λbar dependence), floor_split_P0261 (both branches occur at P0261's 5-thread rates with positive floor 1/4) and probeK1_inst (K1 = 1); I read the statements and proofs.
Reviewer C (round 1): resolved — Revised Tests.lean adds probeK0_sub (exact Λbar-dependence, only above-floor threads), probeK0_floor_indep (negative control: all threads at/below the floor => independent of Λbar), floor_split_P0261 (both branches occur at P0261's 5-thread rates) and probeK1_inst (K₁ = 1); the gate report shows these statements.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / exp_goodTermP2_twin_inst
Problem: The only instantiation concludes True and uses a degenerate instance: one thread (D = 1), T = 2, TT = 0, Theta = 0, Lambdabar = 0 and floor xf = 0, so only the `xf < xr j` branch of probeK0 is reachable and the multi-thread conditions hρ/hx are discharged vacuously (no i ≥ 1 thread). It shows joint satisfiability but no non-degenerate (multi-thread, positive floor) instance; a test at P0261/P0284's family parameters, or at least D ≥ 2 with xf > 0 for some thread, would show the hypotheses are met where the bound is meant to be used.
Author (round 1): [concede] Partly fixed, partly conceded. Added: floor_split_P0261 (D = 5 threads, positive floor xf = 1/4 from P0282; thread 1 above the floor, thread 4 at it), and probeK0_sub / probeK0_floor_indep, which show the effect of each branch. Conceded: there is still no instantiation of exp_goodTermP2_twin with the full hypothesis bundle on a multi-thread process (e.g. P0284's famM). That is step 2 of P0288's piece, together with evaluating K₀ + K₁·T·Cb. PR.md now says this explicitly under 'Not done (conceded)': hρ/hx hold vacuously on the one-thread instance, and the floor split is exercised only outside the bundle.
Reviewer A (round 1): resolved — Partly fixed (floor_split_P0261 with D = 5 and a positive floor; probeK0_sub/floor_indep show each branch's effect). The remainder, no full-bundle instance on a multi-thread process such as famM, is conceded and, per the author's answer, disclosed in PR.md as step 2 of P0288's piece. Coverage only, no defect of a statement.
Reviewer B (round 1): resolved — Both branches of the floor split are now exercised at P0261's multi-thread positive-floor rates (floor_split_P0261, probeK0_sub/probeK0_floor_indep). The remaining gap (no instantiation of the full hypothesis bundle on a multi-thread process such as famM) is conceded and disclosed as step 2 of P0288's piece; it is coverage, not a defect of the statements.
Reviewer C (round 1): resolved — Coverage-only issue; the floor split is now exercised on P0261's multi-thread rates, and the remaining gap (no full-bundle instance on a multi-thread process such as famM) is explicitly conceded and deferred to step 2 of P0288's piece. Nothing in the statements is affected.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0289.Tests.exp_goodTermP2_twin_inst
Problem: Coverage only: the test proves `True` after building `h`, so the instantiated inequality (its right-hand side probeK0 + probeK1·T·Cb at the test machine) is never stated or evaluated; restD2_le_K and goodTermP2_twin_le are also not instantiated separately. The test does show joint satisfiability of all hypotheses. Stating the conclusion as the theorem's type (or computing probeK1 at the instance, e.g. via probeK1_eq) would make the test informative.
Author (round 1): [fixed] exp_goodTermP2_twin_inst now states the instantiated inequality as its type: Σ_arr w·goodTermP2(instance) ≤ probeK0(instance) + 1·(2·Cb(…)). K₁ is evaluated via the new probeK1_inst (= 2·53·(1/106) = 1). The proof is the instantiation followed by rewriting with probeK1_inst.
Reviewer A (round 1): resolved — exp_goodTermP2_twin_inst now has the instantiated inequality as its type (gate report: Σ_arr wtv·goodTermP2 ≤ probeK0 + …), and probeK1 is evaluated by probeK1_inst.
Reviewer B (round 1): resolved — exp_goodTermP2_twin_inst now states the instantiated inequality as its type (Σ_arr w·goodTermP2 ≤ probeK0(instance) + 1·(2·Cb(...))), with K1 evaluated by probeK1_inst; checked in the revised Tests.lean and in the gate report.
Reviewer C (round 1): resolved — exp_goodTermP2_twin_inst now states the instantiated inequality as its type (gate report shows Σ_arr w·goodTermP2(instance) ≤ ...), with K₁ evaluated by probeK1_inst.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are a correct specialization of P0255's restD2_le (c = 0, P0243's window budgets) composed with P0253's budget_twin, giving a deterministic bound K₀ + K₁·T·Cb for P0258's probing remainder of the finite-twin machine, per array and averaged over the arrays; the description matches the Lean and states up front that K₀ + K₁·T·Cb is not evaluated at famM. All three issues were coverage only and are fixed or disclosed.
- Reviewer B: accept — The statements are faithful compositions: restD2_le_K is P0255's restD2_le at c = 0 with window budgets, and goodTermP2_twin_le / exp_goodTermP2_twin apply it on goodTermP2's own good event with P0253's budget_twin, using the same budgets as P0277's bad-term bound. All three issues were coverage-only and are fixed (new tests exercise both floor branches, evaluate K1, and state the instantiated inequality) or explicitly conceded and disclosed (no full-bundle multi-thread instance yet, deferred to step 2).
- Reviewer C: accept — The Lean correctly specializes P0255's restD2_le to P0243's budgets and bounds P0258's goodTermP2 for the finite twin (fixed bits and array-averaged) by probeK0 + probeK1·T·Cb via P0253's budget_twin; the description matches and states that nothing is evaluated at famM. All issues were coverage-only and are fixed or conceded and disclosed in the revision.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands