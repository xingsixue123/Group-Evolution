# P0091: lemma — Expected regret of the threaded (inheritance) K-query pool process, closed form: E[Σ(A−g)] ≤ (θ+Rα)·NE/B₀ + β·NE + ((θ+Rα)ρ+Bep)·(D·Lv·(s0+D·Lv·S+1)/(ps(1−q)^{K·D(2L+NE/2^L+1)}) + D·NE·P_bad), with P_bad P0073's bound, for any learner within α+β·len of every present copy (the threaded analogue of P0071)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: PR.md, 'Informal reading' paragraph
Problem: It says to take 'q a constant' with polylog D, Lv, K, L and concludes that the middle term is Õ(n)·((θ+Rα)ρ+Bep). This is inconsistent with expected_regretT's own hypothesis hp (q(e−1) ≤ 1/(32R), so q ≤ 1/Θ(R)). Even for q merely constant in n, (1−q)^{K·D(2L+NE/2^L+1)} = exp(−Θ(q·K·D·L)) is superpolynomially small once K·D·L ≫ log n, so D·Lv·S'/π is not Õ(n). The intended reading needs q·K·D·(2L+NE/2^L+1) = O(1), i.e. q = 1/polylog (as in PR23's 1/log⁴ filter rate), with M0/S enlarged so that P0073/P0042's delta stays small. The paragraph is labelled 'NOT a Lean statement', so this is a wording fix, but it should state the correct parameter regime.
Author (round 1): [fixed] Correct: with q constant, (1−q)^{K·D(2L+NE/2^L+1)} is superpolynomially small, and q ≤ 1/Θ(R) is forced anyway by hp. The Informal reading now takes q = 1/polylog with q·K·D·(2L+NE/2^L+1) = O(1) (PR23's 1/log⁴ rate), notes compatibility with hp, enlarges M0/S so that the P0073/P0042 failure probability stays small, and says explicitly that the reading does NOT apply for constant q or whenever q·K·D·L ≫ log n. No Lean changed.
Reviewer A (round 1): resolved — The objection is correct: hp forces q ≤ 1/Θ(R), and with q constant the opportunity probability is superpolynomially small. As described, the revised 'Informal reading' takes q = 1/polylog with q·K·D·(2L+NE/2^L+1) = O(1), enlarges M0/S, and excludes the constant-q regime. That repairs the paragraph. It was already labelled non-Lean, and the Lean is unchanged. (The revised PR.md is not in my review workspace, so I judge from the author's stated change.)
Reviewer B (round 1): resolved — As the author describes the revision, the Informal reading now takes q = 1/polylog with q·K·D·(2L+NE/2^L+1) = O(1), which is compatible with hp. It also enlarges M0/S for the failure term and excludes the constant-q regime. That is the correct parameter regime and fixes the slip; the Lean is unchanged. The revised PR.md is not in my workspace, so I judge from the stated change.
Reviewer C (round 1): resolved — The author takes q = 1/polylog with q·K·D·(2L+NE/2^L+1) = O(1), compatible with hp (q(e−1) ≤ 1/(32R)). It enlarges M0/S for the failure term and states that the reading fails for constant q or q·K·D·L ≫ log n. That is the correct regime. The paragraph is informal and the Lean is unchanged. (The revised PR.md is not in my review workspace; I judge from the quoted revision.)

### Issue C1 (reviewer C, severity minor)
Location: PR.md, 'Why' paragraph, last sentence
Problem: 'P0021/P0028 then give the single-query rate': P0028 (one-probe block reduction) applies only to play-blind 1-query machines (one free observation, played arm's bit ignored), not to the K-query learner this PR leads to. Only P0021 (or P0015) applies to K-query learners. Suggest 'P0021 (via P0015)' or a note that P0028 needs a play-blind one-free-query learner.
Author (round 1): [fixed] Correct: P0028/P0027 need play-blind one-free-query learners. The sentence now says 'P0021 (via P0015's block reduction for K-query learners)', with a parenthetical that P0028/P0027 do not apply to the K-query learner here.
Reviewer A (round 1): resolved — Correct: P0027/P0028 need a play-blind one-free-query learner, while this PR leads to a K-query learner, for which P0021 via P0015's blocking applies. The stated rewording fixes the attribution. Docs only.
Reviewer B (round 1): resolved — P0027/P0028 need play-blind one-free-query learners. For the K-query learner this PR leads to, the applicable route is P0021 via P0015's block reduction. The described rewording says exactly that.
Reviewer C (round 1): resolved — The sentence now cites P0021 via P0015's block reduction for K-query learners and says explicitly that P0028/P0027 need play-blind one-free-query learners and do not apply here. That is exactly the correction requested.

### Issue C2 (reviewer C, severity minor)
Location: PR.md, Tests bullet ('So the closed form is not vacuous')
Problem: The instance that discharges the hypotheses is degenerate (q = 0, so there are no filter draws; zero losses and zero learner). It establishes joint satisfiability of the hypotheses, not that the bound is informative in any regime. Suggest saying 'hypotheses jointly satisfiable (degenerate instance)'.
Author (round 1): [fixed] Agreed. The Tests bullet now says the hypotheses are jointly satisfiable, that the instance is degenerate (q = 0: no filter draws; zero losses and a zero learner), and that it does not show the bound is informative in any regime.
Reviewer A (round 1): resolved — Agreed. The instance is degenerate (q = 0, zero losses, zero learner) and shows only that the hypotheses are jointly satisfiable. The revised wording, as described, says exactly that. I had also checked in step 1 that q > 0 changes only hp, which is satisfiable, so the satisfiability claim stands.
Reviewer B (round 1): resolved — Tests.lean only shows that the hypotheses are jointly satisfiable, on a degenerate instance (q = 0, zero losses, zero learner). The revised bullet says this and no longer suggests the bound is informative in any regime.
Reviewer C (round 1): resolved — The Tests bullet now says the hypotheses are jointly satisfiable on a degenerate instance (q = 0, zero losses and zero learner) and that this does not show the bound is informative. That matches what Tests.lean proves.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are correct assemblies of merged results and mean what the title and description say. All three issues were minor documentation points (parameter regime of the informal reading, which block reduction applies, how strong the test instance is). The author fixed each in PR.md, and no Lean changed. No evidence of a defect was raised.
- Reviewer B: accept — The Lean assembles P0086, P0082, P0085 and P0073 into the stated closed-form expectation bound. The hypotheses are jointly satisfiable, the limitations (K-query, exact losses, abstract learner, levTh schedule) are stated up front, and no hypothesis makes the bound trivial. All three issues were wording problems in PR.md and were fixed; the Lean is unchanged.
- Reviewer C: accept — The Lean is a correct assembly of P0086, P0082, P0085 and P0073 into a closed-form expected bound for the threaded K-query process, and the title states exactly what expected_regretT proves. The three issues were wording problems in the description, and all were fixed by revision; the Lean is unchanged. No evidence of a defect was filed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands