type: lemma
title: Expected regret of the threaded (inheritance) K-query pool process, closed form: E[Σ(A−g)] ≤ (θ+Rα)·NE/B₀ + β·NE + ((θ+Rα)ρ+Bep)·(D·Lv·(s0+D·Lv·S+1)/(ps(1−q)^{K·D(2L+NE/2^L+1)}) + D·NE·P_bad), with P_bad P0073's bound, for any learner within α+β·len of every present copy (the threaded analogue of P0071)
tags: upper-bound, boosting, pool, counting
depends: P0086, P0082, P0085, P0073

**Limitations first.**
- **K-query only.** The covers use exact cumulative losses (`C = cumL cu`), as in P0086, P0082 and P0073.
  Estimated covers (one-query, P0088-style) are not covered.
- **The learner is abstract.** `A ω u` is a per-run, per-unit loss with P0086's two hypotheses:
  - `hA`: within `α + β·len` of every copy on every interval during which that copy is in the start pools;
  - `hBep`: within `Bep` of the comparator per unit.

  P0089 (in review) gives such a learner (finite-precision dyadic sleeping Hedge, `hedge_interval_hyp`). It is not
  plugged in here. Nothing here encodes a machine, and no parameters are chosen.
- **The schedule is P0085's `levTh L Bt`.** P0085's caveat applies: it uses the global thread-epoch index, which is a
  reading of PR23's schedule, not an established identity.
- **Coarse constants.** `count_bad`'s good event bounds every sub-pool (level 0 included) at `NE`. So the cap uses
  `S' = s0 + D·Lv·S + 1` (P0073's level-0 bound plus one), and the per-bad-point weight is `(θ+Rα)ρ + Bep`, the maximum
  over threads. Nothing is optimized.
- The regret is in units (finest epochs) against one fixed comparator with unit losses `g`, shared by its copies
  `cstar j a`. The bounded quantity is an average over the coin law `pC ps q`.

**Why.** All per-run and counting pieces of PR23's threaded boosting (Algorithm 8, with inheritance) are merged:
- P0065: the process;
- P0074 and P0086: the certificates and the walk;
- P0082: the count of bad opportunities;
- P0085: the slot count;
- P0073: the pool sizes.

This PR combines them into one expectation bound. What remains for a K-query Õ(√(nT)) learner is to plug in the
learner (P0089), encode the machine, and choose parameters. P0021 (via P0015's block reduction for K-query learners) then gives the single-query rate. (P0028/P0027 apply only to play-blind one-free-query learners, not to the K-query learner here.)

**Proved** (`Pool/P0091/Exp.lean`).
- `Pool.P0091.nBad_evW` and `Pool.P0091.sum_nBad_evW` match the two counts.
  - The bad points of thread `j` in the walk (P0057's `nBad` of P0086's `evW`) are the opportunities `(j, a)` whose
    comparator copy is not sampled and whose forced copy is never evicted (`evict … = none`).
  - Summed over `j < D`, this is exactly the set that P0082's `count_bad` counts.
- `Pool.P0091.run_bound_count` is P0086's `run_bound_closed` for epoch ratios `B j ≤ ρ·B (j+1)`, using
  `B (D−1) = 1`. Per run, `Σ_{u<NE}(A u − g u) ≤ (θ+Rα)·NE/B₀ + β·NE + ((θ+Rα)ρ + Bep)·#bad`.
- **`Pool.P0091.expected_boundT`**. Take any product coin law `p` on P0082's coins and any `π` that lower-bounds the
  probability of every opportunity. Then `E[Σ(A−g)] ≤ (θ+Rα)·NE/B₀ + β·NE + ((θ+Rα)ρ + Bep)·(D·Lv·S/π + D·NE·P(¬good))`.
  The proof uses the pointwise bound (`run_bound_count`), P0048's `sum_wtv` and P0082's `count_bad`.
- `Pool.P0091.pC ps q` is P0073's `qOfT` law, uncurried.
- `Pool.P0091.piS_geT`: under the schedule `levTh L Bt`, a copy on its thread's grid has opportunity probability
  `≥ ps·(1−q)^{K·D(2L+NE/2^L+1)}`. The filter coordinates inject into P0085's `slotsT × Fin K`, by
  `Pool.P0085.mem_slotsT` and `Pool.P0085.card_slotsT_le`.
- `Pool.P0091.wtv_uncurryT`: P0048's weight is P0046's `bw2` of the curried array.
- `Pool.P0091.notGood_le`: with `S' = s0 + D·Lv·S + 1`, the not-good term is at most P0073's bad-run probability (the
  event of `prob_tpools_large_le`).
- **`Pool.P0091.expected_regretT`** combines all of the above with `Pool.P0073.prob_tpools_large_le`, under P0073's
  hypotheses (`E` monotone, interval losses in `[0, Tmax]`, `Tmax ≤ 2^{R−1}θ`, `M0`, `kk`, `q(e−1) ≤ 1/(32R)`, the
  sample tail `δs`, `ρ_K(S + s0 + D·Lv·S) ≤ S`), with `L + 2 ≤ Lv`, `L ≤ Lt`, `0 < ps ≤ 1` and `0 ≤ q < 1`:
  `E[Σ(A−g)] ≤ (θ+Rα)·NE/B₀ + β·NE + ((θ+Rα)ρ + Bep)·(D·Lv·(s0+D·Lv·S+1)/(ps(1−q)^{K·D(2L+NE/2^L+1)})
  + D·NE·(NE·D·δs + NE·D·(Lt+1)·K·delta(|ι|, q, R, kk, M0)))`.

Informal reading (NOT a Lean statement). Take PR23-type parameters: dyadic `B` (ρ = 2), polylog `D, Lv, K, L, S, s0`,
`ps ≈ polylog/n`, `B₀ = NE/n`, and a filter rate `q = 1/polylog` small enough that `q·K·D·(2L + NE/2^L + 1) = O(1)`
(as with PR23's 1/log⁴ rate; this is also compatible with `expected_regretT`'s hypothesis `q(e−1) ≤ 1/(32R)`), with
`M0`/`S` enlarged so that P0073/P0042's failure probability stays small. Then `(1−q)^{K·D(2L+NE/2^L+1)} = Ω(1)` and the
middle term is `Õ(n)·((θ+Rα)ρ + Bep)`. For `q` constant (or any `q` with `q·K·D·L ≫ log n`) the factor
`(1−q)^{…}` is superpolynomially small and this reading does NOT apply. With P0089's
`α = Õ(1/η)`, `β = η/2` and `η ≈ √(n/NE)`, the total is `Õ(√(n·NE))` plus the failure term.

**Tests** (`Pool/P0091/Tests.lean`). The instance has copy type `Fin 4` with monotone entries, two threads, and
`NE = 2`.
- `piS_geT_instance`.
- An `example` that discharges **every** hypothesis of `expected_regretT` (`K = 10`, `ps = 1/2`, `q = 0`, `s0 = 4`,
  `S = M0 = 16`). So the hypotheses are jointly satisfiable. This is a degenerate instance (`q = 0`: no filter draws; zero losses and a zero learner): it does not show that the bound is informative in any regime.
- `piS_le_ps` (control): an opportunity's probability is at most `ps`, because the opportunity contains the sampling
  bit.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
