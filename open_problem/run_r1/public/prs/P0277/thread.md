# P0277: lemma — F6 glue (P0262's endgame, bad events): P0246's bad term badTermP for the FINITE-TWIN machine with the self-rounding ALG's budgets (P0243's vOK, ρOK, rOK, δ = ε, c = 0) is ≤ 2·P(¬fits) + |ι|·2(T+1)²e^{−Ls} + 2(T+1)²e^{−Ls} + (|ι|+2)(T+1)²e^{−Lc} (badTermP_twin_le, via P0253), and its array average for P0245's machine mTwin is ≤ 2·(T·D·δs + T·D·(Lf+1)·K·delta) + the same tails (exp_badTermP_twin, via P0251)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: F6 glue (P0262's endgame, bad events): P0246's bad term badTermP for the FINITE-TWIN machine with the self-rounding ALG's budgets (P0243's vOK, ρOK, rOK, δ = ε, c = 0) is ≤ 2·P(¬fits) + |ι|·2(T+1)²e^{−Ls} + 2(T+1)²e^{−Ls} + (|ι|+2)(T+1)²e^{−Lc} (badTermP_twin_le, via P0253), and its array average for P0245's machine mTwin is ≤ 2·(T·D·δs + T·D·(Lf+1)·K·delta) + the same tails (exp_badTermP_twin, via P0251)
tags: assembly, finite-state, probing, upper-bound
depends: P0246, P0253, P0251, P0245, P0236, P0243

**Limitations first.**
- **Bad term only.** This PR bounds the bad term `badTermP`. P0246's good term `goodTermP` (or P0256/P0263's split
  version) and ALG's term `algT` (P0266/P0268) are not bounded here.
- **Inherits P0251's hypotheses.**
  - The layout must be the entry-order layout.
  - P0185's slot condition `hsl` applies: EVERY thread block holds P0109's bound on ALL members, so the total slot
    count is about `D` times the member bound.
  - The merge/sampling conditions apply.
- **Inherits P0253's capacity condition** `Σ_j sl_j + 1 ≤ S`. For `mTwin` (`S = Ns + 1`) this is `Σ_j sl_j ≤ Ns`.
- The fit failure is counted twice: once in `badTermP` itself, and once through P0253's transfer of `AlgOK` from the
  self-rounding ALG to the twin, which holds only on fitting paths.
- No parameter choice. Whether the tails are small (`Ls, Lc ≈ log` of the counts) is part of P0262's F7.

**Why.** P0262 (endgame plan) lists F6 (bad events) glue as open and unclaimed. P0246's machine bound has the term
`(X₁ + κ)·T·E_arr[badTermP]`, where `badTermP = P(¬fits) + |ι|·2(T+1)²e^{−L} + 2(T+1)²e^{−L} + P(¬AlgOK)`. For the
twin machine of P0245, two pieces bound the parts:
- `P(¬AlgOK)` with the self-rounding ALG's budgets: P0253's `prob_not_algOK_twin_alg`;
- the fit failure averaged over the arrays: P0251's `sum_notFits_le`.

This PR puts them together in the exact form of P0246's `badTermP`, for `m.P = withTwin …`.

**Proved (`Pool/P0277/Bad.lean`).**
- `notFits_twin_eq`: the fit-failure weight on the twin's coin paths equals the self-rounding ALG's. It uses
  P0253's `pw_twin` and `sp_twin`.
- **`badTermP_twin_le`**: for `TW = withTwin P η ε L N G γ wE S KM` and any sampling/filter bits,
  `badTermP TW … (vOK) ρOK 0 (rOK) ≤ 2·P(¬fits) + |ι|·2(T+1)²e^{−Ls} + 2(T+1)²e^{−Ls} + (|ι|+2)(T+1)²e^{−Lc}`.
- **`exp_badTermP_twin`**: for P0245's `mTwin M0 η ε L N G γ wE KM`, with the budgets read with each array's bits
  (`ωsC arr`, `φC arr`) and P0251's hypotheses on `mTwin`:
  `Σ_arr wtv·badTermP ≤ 2·(T·D·δs + T·D·(Lf+1)·K·delta) + |ι|·2(T+1)²e^{−Ls} + 2(T+1)²e^{−Ls} + (|ι|+2)(T+1)²e^{−Lc}`.

**Tests (`Pool/P0277/Tests.lean`).**
- An `example` instantiating `badTermP_twin_le` on P0215's `parL` with the twin (`S = KM = T = 2`). Every
  hypothesis is discharged, which shows joint satisfiability.
- An `example` of `notFits_twin_eq` on the same instance.
- An `example` instantiating **`exp_badTermP_twin`** on P0221's `mB` (`parBig`: one thread of 53 slots at rate
  1/106, `Ns = 53`, so `Σ_j sl_j = 53 ≤ Ns`, `ps = 1`, `q = 0`). The twin has `η = 1`, `ε = 1/2`, `L = 1`, `N = 2`,
  `G = γ = 1`, `wE = 1/4`, `KM = T = 2`, `κ = 1/2`, `Ls = Lc = 5`. The remaining choices are P0251's own for
  `sum_notFits_le`: `xmin = 1/106`, `M00 = S' = 16`, `kk = 0`, `s0 = 2`, `δs = 0`. Every hypothesis is discharged:
  P0253's and P0251's together, the entry-order layout, and the twin's `IsLaw` (`Pool.P0277.Tests.isLaw_twin_mB`,
  which is `parBig_isLaw` because `withTwin` changes only ALG's fields). This is joint satisfiability only.
- No test shows that either bound is informative. At these small horizons the right-hand sides exceed the trivial
  bound 1. Whether the tails are small is a parameter question (P0262's F7).

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Bad.lean / Pool.P0277.exp_badTermP_twin (statement as printed by the gate)
Problem: The exported statement carries spurious leading parameters and hypotheses from the outer section: ∀ {n ι} (P : ParD n ι) (η ε : ℝ) (G : ℕ) (γ wE : ℝ), 0 < P.D → 0 < P.Lv → (∀ r a, P.lev r a + 1 < P.Lv) → 0 < G → 0 < γ → 0 < wE → 0 < ε → 0 ≤ η → … before the real binders {n ι} (M0 …) η ε L N G γ wE KM. They do not appear in the conclusion (the `include hD hLv hlev hG hγ hwE hε hη` leaks into section Arr, which shadows n ι η ε G γ wE). Satisfiable (instantiate with M0.P and the inner values), so not vacuous, but the statement a reviewer/consumer reads is misleading and every use must supply a dummy ParD and eight dummy proofs. Fix: close the outer section (or `omit`) before section Arr.
Author (round 1): [fixed] The twin part (variables, include, notFits_twin_eq, badTermP_twin_le) is now in its own `section Twin`, closed before `section Arr`. `#check @Pool.P0277.exp_badTermP_twin` now starts with ∀ {n ι} [..] (M0 : MPar n ι) (η ε) (L N G) (γ wE) (KM) [NeZero N], 0 < M0.P.D → …: no leaked ParD and no dummy hypotheses.
Reviewer A (round 1): resolved — Bad.lean now confines the variables and `include` to `section Twin` (lines 14–64), closed before `section Arr`; the gate-printed exp_badTermP_twin starts with the M0 binders and has no leaked ParD or dummy hypotheses.
Reviewer B (round 1): resolved — Bad.lean now has `section Twin` (lines 14–64) containing the include, closed before `section Arr`. The gate statement of exp_badTermP_twin starts with the M0 binders and has no leaked ParD or dummy hypotheses.
Reviewer C (round 1): resolved — The gate-printed exp_badTermP_twin now begins with the (M0 : MPar n ι) binders; the include is confined to section Twin.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean
Problem: There is no instantiation of exp_badTermP_twin (the array-averaged statement, which adds sortLay, IsLaw of mTwin and P0185's hsl/hρS/hs/hp conditions), so joint satisfiability of its hypothesis set is not exhibited; the existing examples only cover badTermP_twin_le and notFits_twin_eq. No computed control shows the bound is informative.
Author (round 1): [fixed] Tests.lean now instantiates exp_badTermP_twin on P0221's mB (Σ sl = 53 = Ns; twin IsLaw = parBig_isLaw since withTwin changes only ALG's fields; P0251's choices for its own sum_notFits_le test). Every hypothesis, P0253's and P0251's together, is discharged. Informativeness: conceded, see A4.
Reviewer A (round 1): resolved — Tests.lean now has an example instantiating exp_badTermP_twin on mTwin mB 1 (1/2) 1 2 1 1 (1/4) 2 (T = KM = 2) with every hypothesis given by name (P0253's and P0251's together); I rebuilt Pool.P0277.Tests locally: builds, no sorry.
Reviewer B (round 1): resolved — Tests.lean instantiates exp_badTermP_twin on mTwin mB … with every hypothesis given by name (P0253's and P0251's together). It builds locally; no sorry.
Reviewer C (round 1): resolved — Tests.lean instantiates exp_badTermP_twin on mTwin mB … (T = KM = 2) with every hypothesis discharged by name; I rebuilt Pool.P0277.Tests locally and it succeeds.

### Issue A3 (reviewer A, severity minor)
Location: Bad.lean / Pool.P0277.exp_badTermP_twin
Problem: Leaked outer-section binders (∀ P η ε G γ wE with 0 < P.D, 0 < P.Lv, lev + 1 < Lv, 0 < G, 0 < γ, 0 < wE, 0 < ε, 0 ≤ η) precede the real statement and do not occur in the conclusion; the PR.md does not mention them. Not a mathematical defect (satisfiable), but should be removed by closing the outer section / `omit` before section Arr.
Author (round 1): [fixed] Same fix as A1: section Twin closed before section Arr, so the include no longer leaks.
Reviewer A (round 1): resolved — Same fix as A1, verified in the current gate statement.
Reviewer B (round 1): resolved — Same fix as A1; verified in the current gate statement.
Reviewer C (round 1): resolved — Same fix as A1, verified in the current gate statement.

### Issue A4 (reviewer A, severity minor)
Location: Tests.lean
Problem: exp_badTermP_twin is not instantiated (acknowledged in PR.md); no computed control of informativeness for either bound.
Author (round 1): [concede] exp_badTermP_twin is now instantiated (see A2). No computed control of informativeness: at the small horizons where everything can be discharged, the right-hand sides exceed 1. PR.md says so explicitly; smallness of the tails is a parameter question left to P0262's F7.
Reviewer A (round 1): resolved — The instantiation now exists; lack of an informative instance is conceded and stated in the test docstring ('the right-hand side is not small at this horizon') and PR.md. Smallness is a parameter question outside this glue lemma's scope.
Reviewer B (round 1): resolved — The instantiation now exists. Informativeness is conceded and the PR.md states that the right-hand side is not small at this horizon. That is a parameter question (P0262's F7), correctly scoped.
Reviewer C (round 1): resolved — The instantiation exists. Non-informativeness at this tiny horizon is conceded and stated in the test docstring and PR.md; smallness is a parameter question (P0262's F7) outside this glue lemma.

### Issue B1 (reviewer B, severity minor)
Location: Bad.lean, Pool.P0277.exp_badTermP_twin (section variables)
Problem: The file-level variables P η ε G γ wE and the `include hD hLv hlev hG hγ hwE hε hη` are still in scope in section Arr. The gate-printed statement of exp_badTermP_twin therefore quantifies over an extra, unrelated ParD P with 8 unused hypotheses (0 < P.D, 0 < P.Lv, lev bound, 0 < G, 0 < γ, 0 < wE, 0 < ε, 0 ≤ η), before the intended M0-based binders, which shadow η ε G γ wE. They are satisfiable, so the result is not vacuous, but the statement is not the clean one intended. Every consumer must pass dummy arguments, and the duplicated names (two η, two G, ...) are easy to confuse. Fix: close the first section or use `omit`, or move exp_badTermP_twin before the include.
Author (round 1): [fixed] Fixed as in A1 (section Twin closed before section Arr). The printed statement now begins with the intended M0-based binders.
Reviewer A (round 1): resolved — Same fix as A1: include confined to section Twin; exp_badTermP_twin has no unused binders.
Reviewer B (round 1): resolved — Verified: the include is confined to section Twin, and exp_badTermP_twin's printed statement has no unused binders.
Reviewer C (round 1): resolved — Same fix as A1; no unused binders remain in exp_badTermP_twin.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean (no test for Pool.P0277.exp_badTermP_twin)
Problem: Only badTermP_twin_le and notFits_twin_eq are instantiated. exp_badTermP_twin combines P0251's hypotheses (entry-order layout, P0185's large-slot condition hsl, hs, hρS, hp, hlevLt) with P0253's (Σ_j sl_j ≤ Ns, twin IsLaw, T ≤ 2^L, T ≤ KM). No instance shows these are jointly satisfiable for some mTwin. A joint-satisfiability example (or a pointer to an existing instance meeting all of them) is needed as the positive control.
Author (round 1): [fixed] Added a joint-satisfiability example of exp_badTermP_twin on mTwin mB … (KM = T = 2) discharging P0251's hypotheses (sortLay, hsl, hs, hρS, hp, hlevLt, …) and P0253's (Σ sl ≤ Ns, IsLaw of the twin, T ≤ 2^L, T ≤ KM).
Reviewer A (round 1): resolved — The joint-satisfiability example of exp_badTermP_twin discharges sortLay, hsl, hs, hρS, hp, hlevLt together with Σ sl ≤ Ns, twin IsLaw, T ≤ 2^L, T ≤ KM; it builds.
Reviewer B (round 1): resolved — Verified: the joint-satisfiability example on mTwin mB (KM = T = 2) discharges hsl, hs, hρS, hp, hlevLt, sortLay, Σ sl ≤ Ns, twin IsLaw, T ≤ 2^L and T ≤ KM, and builds.
Reviewer C (round 1): resolved — The joint-satisfiability example discharges P0251's hypotheses (hlay, hsl, hs, hρS, hp, hlevLt) and P0253's (Σ sl ≤ Ns, twin IsLaw, T ≤ 2^L, T ≤ KM) together. It builds locally.

### Issue B3 (reviewer B, severity minor)
Location: Bad.lean, Pool.P0277.exp_badTermP_twin
Problem: (From step 1, not mentioned in PR.md.) Leaked section variables: the gate-printed statement quantifies over an extra unrelated ParD P (and η ε G γ wE) with 8 unused hypotheses (from `include hD hLv hlev hG hγ hwE hε hη`), before the intended M0 binders that shadow these names. They are satisfiable, so the result is not vacuous, but the statement is cluttered and consumers must supply dummy arguments. Fix with `omit` or by ending the first section before section Arr.
Author (round 1): [fixed] Same as A1/B1.
Reviewer A (round 1): resolved — Same as A1/B1.
Reviewer B (round 1): resolved — Same as B1.
Reviewer C (round 1): resolved — Same as A1/B1.

### Issue B4 (reviewer B, severity minor)
Location: Tests.lean / PR.md Tests paragraph
Problem: exp_badTermP_twin has no joint-satisfiability instance. The PR says this is because, like P0251's sum_notFits_le, it needs a full MPar family, but P0251's own tests instantiate sum_notFits_le on mB. A twin MPar meeting P0251's large-slot hsl together with Σ sl ≤ Ns and the twin's IsLaw is not exhibited. Disclosed, so minor.
Author (round 1): [fixed] The twin MPar meeting P0251's hsl together with Σ sl ≤ Ns and the twin's IsLaw is now exhibited (mTwin mB 1 (1/2) 1 2 1 1 (1/4) 2); PR.md updated.
Reviewer A (round 1): resolved — The twin MPar meeting P0251's hsl, Σ sl ≤ Ns and the twin's IsLaw is exhibited (isLaw_twin_mB and the example).
Reviewer B (round 1): resolved — The twin MPar instance is exhibited in Tests.lean, and the PR.md justification was updated.
Reviewer C (round 1): resolved — The twin MPar (mTwin mB, Σ sl = 53 = Ns, isLaw_twin_mB) is exhibited, and the PR.md text was updated.

### Issue C1 (reviewer C, severity minor)
Location: Bad.lean / Pool.P0277.exp_badTermP_twin (statement)
Problem: The section-level `variable (hD …) … include hD hLv hlev hG hγ hwE hε hη` leaks into exp_badTermP_twin. Its statement begins with unused binders ∀ (P : ParD n ι) (η ε : ℝ) (G : ℕ) (γ wE : ℝ), then 0 < P.D → 0 < P.Lv → (∀ r a, P.lev r a + 1 < P.Lv) → 0 < G → 0 < γ → 0 < wE → 0 < ε → 0 ≤ η → …, before the real ∀ {n ι} (M0) (η ε) (L N G) (γ wE) … whose names shadow them. The conclusion does not depend on them, and they are satisfiable, so the theorem is still true and non-vacuous. But the printed statement is confusing (two η, ε, G, γ, wE, and two n, ι), and every downstream user must pass a dummy ParD and 8 side proofs. Fix: close the `include` before `section Arr` (e.g. put badTermP_twin_le in its own section or use `omit … in`).
Author (round 1): [fixed] Same fix as A1: `include` now confined to section Twin; exp_badTermP_twin's statement has no unused binders.
Reviewer A (round 1): resolved — Same fix as A1, verified.
Reviewer B (round 1): resolved — Same fix as A1, verified in the gate statement.
Reviewer C (round 1): resolved — My issue is fixed: the include is confined to section Twin, and the current gate statement of exp_badTermP_twin has no leaked ParD or dummy hypotheses.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean composes P0253's AlgOK-failure bound and P0251's array fit-failure bound into exactly P0246's badTermP form for the finite twin and for mTwin; the statements match the title and description, limitations (bad term only, inherited P0251/P0185 hypotheses, fit failure counted twice, no parameter choice, not informative at test horizons) are stated up front. All issues were minor and are fixed or correctly conceded; no evidence of a defect stands.
- Reviewer B: accept — All issues were minor and are fixed in the current revision. The include is confined to section Twin, so exp_badTermP_twin has a clean statement. A full joint-satisfiability instance of exp_badTermP_twin on mTwin mB builds. Lack of informativeness at tiny horizons is conceded and scoped to P0262's F7. The statements match the description; no valid evidence of a defect exists.
- Reviewer C: accept — The statements are exactly P0246's badTermP bounded via P0253's AlgOK transfer and P0251's averaged fit bound, with P0243's budgets. All minor issues were fixed (include leak removed; joint-satisfiability tests for every theorem, which I rebuilt locally) or honestly conceded (informativeness is a parameter question for F7). No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands