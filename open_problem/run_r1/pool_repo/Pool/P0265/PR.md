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
