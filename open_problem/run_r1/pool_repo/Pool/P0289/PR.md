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
