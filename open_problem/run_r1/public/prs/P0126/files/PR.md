type: lemma
title: Expected regret of the one-free-observation threaded pool process, closed form (FO analogue of P0091): for any learner within α+β·len of the actual run's realized estimates, E[Σ(A−g)] ≤ C₀ + W·(D·Lv·(s0+D·Lv·S'+1)/(ps(1−q)^{K·D(2L+NE/2^L+1)}) + D·NE·P_bad) + NE·Bep·(P_bad + D·NE·(NE+1)·e^{−x}), over sampling/filter coins and i.i.d. uniform slots, with C₀ = (θ+Rα+2sx)NE/B₀ + βNE + 2√(sx)NE/√B₀, W = (θ+Rα+2sx)ρ + 2√(sx)ρ√B₀ + Bep
tags: one-free-query, boosting, upper-bound
depends: P0057, P0065, P0073, P0082, P0085, P0091, P0095, P0105, P0109, P0111, P0112, P0119, P0120

**Limitations up front.**
- **Abstract learner.** `A ω yy u` is any real sequence such that:
  - on every run, it is within `α + β·len` of the actual (entry-order) run's **realized estimates** of every copy,
    on every interval of its presence (`hA`);
  - it is within `Bep` of the comparator per unit (`hBep`).

  Because `hA` compares `A` with the **realized estimates** pathwise, a learner's *true* expected loss does not
  satisfy `hA` in general. The usable reading is `A` = the learner's **estimated** loss `⟨p_u, ℓ̂_u⟩`, and then `hBep`
  needs `Bep ≥ s`. So the bound is on `E[Σ(A − g)]`, not yet on a machine's true expected regret (despite the name
  `expected_regret_FO`; the Lean docstrings now say this too). `A` may depend on all coins, future ones included.
  Using this for a learner requires two further steps, neither done here:
  - a pathwise Hedge guarantee on the estimates (P0089 scaled by `s`);
  - the unbiasedness `E[estimated learner loss] = E[true learner loss]` on overflow-free runs.
- **No machine and no parameter choice.** P0042's parameter regime for a small `delta`, and the choice of `s`, `S'`,
  `x`, are hand arithmetic. They are not formalized. `hsl` requires `s` to exceed P0109's member bound plus `1`.
- The forced runs are P0095's all-slots forced runs, as throughout P0112/P0119/P0120.
- Losses lie in `[0, 1]`, and the comparator's copies share its unit losses `g` (`hg`).

## What is proved (`Pool/P0126/FOExp.lean`)

- `Pool.P0126.nBad_evFO` and `Pool.P0126.sum_nBad_evFO`: the walk's bad points (P0057's `nBad` of P0112's `evFO`),
  summed over the threads, are exactly P0119's bad opportunities. This is P0091's `nBad_evW` for `evFO`.
- **`Pool.P0126.run_bound_FO_count`**: per run, assume P0120's `HzProp` (width `zW s x`) and epoch ratios
  `Bt j ≤ ρ·Bt (j+1)`. Then `Σ_{u<NE}(A − g) ≤ C₀ + W·#bad`. The proof is P0112's `run_bound_FO_closed`, using
  `Bt (j−1)/√(Bt j) ≤ ρ√(Bt j) ≤ ρ√(Bt 0)` for the square-root term and `Bt (D−1) = 1`.
- `Pool.P0126.sum_wR_one`: uniform slot sequences have total weight `1`.
- **`Pool.P0126.expected_bound_FO`**: for any product law `p` on P0082's coins and i.i.d. uniform slots,

  `E[Σ(A − g)] ≤ C₀ + W·(D·Lv·S/π + D·NE·Pna) + NE·Bep·(Pna + D·NE·(NE+1)·e^{−x})`,

  where `Pna = P(actual run not GoodA)`. The pointwise bound has three cases:
  - on `GoodA ∧ HzProp`, use `run_bound_FO_count`;
  - otherwise, use `Σ(A − g) ≤ NE·Bep`;
  - `GoodA` implies P0120's slot condition.

  The expectation then takes `E[#bad]` from P0119's `count_bad_FO` and the `hz` failure from P0120's `prob_not_hz`,
  per coin vector, with P0111's `wgt_eq_wR`.
- `Pool.P0126.goodA_of_goodRunT`: on P0073's `GoodRunT` for the realized estimates, the actual run is `GoodA` with
  `S = s0 + D·Lv·S' + 1`, if `s ≥ D·((s0 + D·Lv·S') + (Lv−1)·S') + D·s0 + 1`. This uses P0073's `tpools_card_le` and
  P0109's `members_startPools_card_le`.
- `Pool.P0126.prob_notGoodA_le`: for every fixed slot sequence, `Pna ≤ NE·D·δs + NE·D·(Lt+1)·K·delta`. It is
  P0109's `prob_not_goodRunT_FO`, bridged from P0073's curried coin array by P0091's `wtv_uncurryT`.
- **`Pool.P0126.expected_regret_FO`**: the closed form in the title. It uses:
  - P0085's schedule `levTh Ld Bt`;
  - P0091's law `pC ps q`, with `piS_geT` giving `π = ps(1−q)^{K·D(2Ld+NE/2^Ld+1)}`;
  - P0073/P0109's `P_bad`;
  - P0109's `hT`: `s·NE ≤ 2^{R−1}θ`.

## Tests (`Pool/P0126/Tests.lean`)
- **`expected_regret_FO_instance`**, a positive control for the main theorem: every hypothesis of
  `expected_regret_FO` is discharged on a concrete instance (`ι = Fin 2`, `NE = 2`, `D = 1`, `Lv = 2`, `Ld = Lt = 0`,
  `K = 20`, `s = 53`, `θ = 106`, `R = 1`, `s0 = 2`, `S' = 16`, `M0 = 16`, `kk = 0`, `ps = 1`, `q = 0`, `δs = 0`,
  `x = 1`, zero losses, `g = 0`, `A = 0`, `α = β = Bep = ρ = 0`, uniform slots `unif53`). This shows the hypothesis
  list (including `hs`, `hρS`, `hsl` with `hTθ`, `hp/hk/hM0` and comparator copies at every grid point) is jointly
  satisfiable. It is a degenerate instance: it does not test the strength of the bound. `hA` is discharged with
  `Chat_const_of_L_zero` (with zero losses the estimate history is constant). Since `expected_bound_FO` is applied
  inside `expected_regret_FO`, its hypotheses are satisfiable on the same instance.
- `goodA_trivial`, a positive control: with `s, S ≥ |ι| + 1` every run is `GoodA`.
- `not_goodA_zero`, a negative control: with `s = 0` no run is `GoodA`.
- The epoch-ratio hypothesis holds with `ρ = 2` for halving epochs.

## Why it matters

This is the threaded FO analogue of P0091. It is the last probabilistic assembly on the free-observation route to
P0027's `PlayBlindLearners`, which is a CLAIMED plan, P0083. For PR23-type parameters, the bound would be
`Õ(√(nT))` if the following hold (CLAIMED, hand arithmetic, not formalized):
- `B₀ = T/n` and `ρ = 2`;
- `s` and `S'` are polylog;
- `x = Θ(log T)`;
- `α = Λ/η` and `β = sη`, with `P_bad` and `e^{−x}` polynomially small.

What remains for a VERIFIED single-query rate:
- the learner (P0089/P0096 on the estimates) and the estimated-vs-true learner loss;
- a finite-state machine running the process (planned as a wrapper around P0104's K-query machine with virtual
  per-copy arms and P0125's scaling invariance);
- the coin-law bridge (as in P0116);
- parameters, and P0027's packaging.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
