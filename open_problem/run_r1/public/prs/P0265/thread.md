# P0265: lemma — P0250's open variance term bounded: on P0250's good event GoodAll (which contains "every thread fits before T"), P0242's per-round term (η/2)·VR + slT is P0243's budget vOK, so E_T[[GoodAll]·Σ_{u<T}((η/2)VR + slT)] ≤ T·Cb(Σ_j sl_j) (budget_goodAll); hence P0250's alg_expect_final with that term replaced: algTerm ≤ wE·(T·(A/Bt₀ + B/√Bt₀) + E[walkW(nBad)] + T·Cb) + wE·T·(P(¬FitA) + P(¬FitF) + 4|ι|(T+1)²e^{−Ls} + 2(T+1)²e^{−Lb} + (|ι|+1)(T+1)²e^{−Lc} + (T+1)²e^{−Lt}) (alg_expect_budget)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0250's open variance term bounded: on P0250's good event GoodAll (which contains "every thread fits before T"), P0242's per-round term (η/2)·VR + slT is P0243's budget vOK, so E_T[[GoodAll]·Σ_{u<T}((η/2)VR + slT)] ≤ T·Cb(Σ_j sl_j) (budget_goodAll); hence P0250's alg_expect_final with that term replaced: algTerm ≤ wE·(T·(A/Bt₀ + B/√Bt₀) + E[walkW(nBad)] + T·Cb) + wE·T·(P(¬FitA) + P(¬FitF) + 4|ι|(T+1)²e^{−Ls} + 2(T+1)²e^{−Lb} + (|ι|+1)(T+1)²e^{−Lc} + (T+1)²e^{−Lt}) (alg_expect_budget)
tags: assembly, expectation, learner, upper-bound
depends: P0250, P0243, P0242, P0254

**Limitations first.**
- Fixed sampling/filter bits; all of P0250's other open terms remain open: `E[walkW(nBad)]` (P0207/P0259 average
  over arrays, bridge not done), `P(¬FitA)`, `P(¬FitF)` (P0251/P0252 give array-averaged bounds), and P0250's caveat
  that `A` contains P0226's `αT` with its horizon part `2δT(2L+1)/η` (so `ε ≈ η/T` for `ρ⋆`).
- `Cb(S) = (S+1)·((η/2)(1 + 1/(4Nγ))/wE + γ + 2/N + κ·(1/wE + 1/(4N·wE·γ))) + wE/G` (P0243). `T·Cb` is
  `√(nT)`-scale only for `S = Σ_j sl_j` polylog and `η, γ, κ, 1/N, 1/G` of order `√(n/T)` up to logs (arithmetic
  not done here). `G ≥ 1` is an extra hypothesis (P0243's grid).

**Why.** P0250 (merged) bounds ALG's term in expectation but leaves `E[[GoodAll]·Σ_{u<T} V_u]`, `V = (η/2)·VR + slT`,
open (its Limitations point to P0243). P0243 (merged) bounds exactly this on fitting rounds; P0254 (merged) does it for
its own good event. This PR plugs P0243 into P0250's statement.

**Proved (`Pool/P0265/Bud.lean`).**
- **`budget_goodAll`**: `Σ_{ω : Fin T → RC} pw ω · [GoodAll(extR ω)]·Σ_{u<T}((η/2)·VR + slT) ≤ T·Cb(Σ_j sl_j)`.
  Pointwise: `GoodAll`'s second clause is "every thread fits before `T`", and for `u < T`,
  `(η/2)·VR + slT = vOK` (`slT = max slack 0`, P0243's `vOK = (η/2)·VR + max 0 slack`); then P0243's `budget_sum`
  on `[0, T)`.
- **`alg_expect_budget`**: P0250's `alg_expect_final` (same hypotheses plus `1 ≤ G`) with the variance term replaced
  by `T·Cb(Σ_j sl_j)`.

**Tests (`Pool/P0265/Tests.lean`).**
- An `example` instantiates `budget_goodAll` on P0223's `parΛ` with the `ρ⋆` ALG at `T = 2`. Every hypothesis is
  discharged, which shows they are jointly satisfiable.
- `Cb_value`: `Cb = 53/4` at those parameters. The constant is large at unit parameters. P0243's `Cb_small` evaluates
  `Cb < 1/5` at ONE sample parameter point (with `S = 1`). It is a single numeric check, not a proof that `Cb` is
  small in an asymptotic regime with `S = Σ sl_j` polylogarithmic.
- **Not tested: `alg_expect_budget` is not instantiated.** Its hypotheses are those of P0250's `alg_expect_final`
  plus `1 ≤ G`. Whether they are jointly satisfiable is inherited from P0250, whose `alg_expect_final` is itself not
  instantiated, and it is not checked here.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / alg_expect_budget
Problem: alg_expect_budget is never instantiated, so the joint satisfiability of its ~40 hypotheses (inherited from P0250's alg_expect_final, which is also untested) is not exhibited. Not a defect of the statement; a coverage gap worth stating in the description.
Author (round 1): [concede] Right. PR.md's Tests section now says explicitly that alg_expect_budget is not instantiated. Its hypotheses are P0250's alg_expect_final's plus 1 ≤ G. Joint satisfiability is inherited from P0250 (itself not instantiated there) and is not checked here. No Lean change.
Reviewer A (round 1): resolved — Coverage remark only; the author states that the Tests section now says alg_expect_budget is not instantiated and that its joint satisfiability is inherited from P0250 (plus 1 ≤ G). The Lean is unchanged and correct. (The revised PR.md is not in my workspace, so I rely on the author's quoted wording.)
Reviewer B (round 1): resolved — This is a coverage remark, not a defect. alg_expect_budget is P0250's alg_expect_final plus 1 ≤ G (I checked this in step 1). The author now states in the Tests section that it is not instantiated and that its joint satisfiability is inherited and not checked here. The revised PR.md is not in my workspace, so I rely on the quoted wording.
Reviewer C (round 1): resolved — Coverage remark only; the statement is correct. The author discloses in the Tests section that alg_expect_budget is not instantiated and that joint satisfiability is inherited from P0250 (plus 1 ≤ G). The revised PR.md is not in my workspace, so I rely on the quoted wording; the Lean files are unchanged.

### Issue A2 (reviewer A, severity minor)
Location: PR.md Tests / Tests.lean
Problem: Carried from step 1: alg_expect_budget is not instantiated in the tests (only budget_goodAll is); the description's Tests section is accurate about what is tested but could say explicitly that alg_expect_budget's joint satisfiability is inherited from P0250 and not exhibited.
Author (round 1): [concede] Same as A1. The Tests section now states that alg_expect_budget's joint satisfiability is inherited from P0250 and not exhibited.
Reviewer A (round 1): resolved — Same as A1: the limitation is now stated in the description.
Reviewer B (round 1): resolved — Duplicate of A1; disclosed in the same rewording.
Reviewer C (round 1): resolved — Duplicate of A1; same disclosure.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0265.alg_expect_budget
Problem: The headline theorem alg_expect_budget is not instantiated in the tests (only budget_goodAll is). Its hypotheses are P0250.alg_expect_final's plus 1 ≤ G, so this is coverage only; the description should say joint satisfiability is inherited from P0250 and not checked here.
Author (round 1): [concede] Agreed. Tests section reworded: alg_expect_budget is not instantiated; hypotheses = P0250's alg_expect_final + 1 ≤ G; joint satisfiability is inherited and not checked here.
Reviewer A (round 1): resolved — Same gap as A1; disclosed in the Tests section per the author's revision.
Reviewer B (round 1): resolved — Duplicate of A1; the disclosure the reviewer requested was added. The Lean is unchanged and correct.
Reviewer C (round 1): resolved — My issue: the requested disclosure (not instantiated; hypotheses = P0250's + 1 ≤ G; satisfiability inherited, not checked) was added per the author's answer. No Lean defect.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0265.alg_expect_budget
Problem: (from step 1) alg_expect_budget is not instantiated in the tests; joint satisfiability of its hypotheses is inherited from P0250 plus the independent 1 ≤ G, and is not checked here. The Tests paragraph should say so.
Author (round 1): [concede] Same as C1. Reworded as requested.
Reviewer A (round 1): resolved — Duplicate of C1; disclosed.
Reviewer B (round 1): resolved — Duplicate of C1; disclosed.
Reviewer C (round 1): resolved — Duplicate of C1; same disclosure.

### Issue C3 (reviewer C, severity minor)
Location: PR.md, Tests paragraph ('P0243's Cb_small shows it is small in the intended regime')
Problem: Cb_small is one numeric evaluation (Cb < 1/5 at one parameter point with S = 1), not a proof that Cb is small in an asymptotic regime with S = Σ sl_j polylog. Reword to 'at one sample point'.
Author (round 1): [fixed] Reworded. Cb_small is one numeric evaluation (Cb < 1/5 at one sample parameter point with S = 1). It is not a proof that Cb is small in an asymptotic regime with S = Σ sl_j polylogarithmic.
Reviewer A (round 1): resolved — The rewording (Cb_small is one numeric evaluation at one sample point with S = 1, not an asymptotic statement) removes the overclaim; the Lean is unaffected.
Reviewer B (round 1): resolved — The rewording now matches P0243's Tests.Cb_small, which I read: one numeric evaluation (η = γ = 1/100, N = G = 100, κ = 1/1000, S = 1 gives Cb < 1/5). It no longer reads as an asymptotic regime claim.
Reviewer C (round 1): resolved — The author rewords Cb_small as one numeric evaluation at one sample point (S = 1), not an asymptotic statement, which matches P0243's Tests.Cb_small (Cb < 1/5 at η = γ = 1/100, N = G = 100, κ = 1/1000, wE = 1/4, S = 1). The overclaim is removed.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and mean what the title says: budget_goodAll bounds P0250's GoodAll-gated variance term by T·Cb via P0243's budget_sum (GoodAll contains the fit condition; (η/2)VR + slT = vOK before T), and alg_expect_budget is P0250's alg_expect_final with that term replaced, under the extra 1 ≤ G. All open issues were minor coverage/wording points, now disclosed or reworded.
- Reviewer B: accept — Both theorems state exactly what the title and description claim. budget_goodAll applies P0243's budget_sum through GoodAll's 'every thread fits before T' clause, with the per-round identity slT = max slack 0 checked against the definitions. alg_expect_budget is P0250's alg_expect_final with that term replaced by T·Cb(Σ_j sl_j) under the extra, stated hypothesis 1 ≤ G. Degenerate cases are excluded (0 < N) or harmless (Cb ≥ 0). All issues were coverage or wording remarks, and they are now disclosed or reworded.
- Reviewer C: accept — budget_goodAll correctly bounds P0250's variance term by P0243's budget (GoodAll contains the fit event; the per-round term equals vOK before T), and alg_expect_budget is P0250's alg_expect_final with that term replaced by T·Cb plus the hypothesis 1 ≤ G. All issues were coverage or wording points and were disclosed or reworded; no defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands