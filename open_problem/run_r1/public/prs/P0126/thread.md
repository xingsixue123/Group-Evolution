# P0126: lemma — Expected regret of the one-free-observation threaded pool process, closed form (FO analogue of P0091): for any learner within α+β·len of the actual run's realized estimates, E[Σ(A−g)] ≤ C₀ + W·(D·Lv·(s0+D·Lv·S'+1)/(ps(1−q)^{K·D(2L+NE/2^L+1)}) + D·NE·P_bad) + NE·Bep·(P_bad + D·NE·(NE+1)·e^{−x}), over sampling/filter coins and i.i.d. uniform slots, with C₀ = (θ+Rα+2sx)NE/B₀ + βNE + 2√(sx)NE/√B₀, W = (θ+Rα+2sx)ρ + 2√(sx)ρ√B₀ + Bep

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0126.expected_regret_FO, expected_bound_FO
Problem: The tests only exercise GoodA (positive/negative control) and the ρ = 2 ratio; there is no instance discharging the long hypothesis list of the main theorems (hA, hBep, hs, hρS, hsl, hTθ, hν, …) together, so non-vacuity of the main statements is not demonstrated in Lean (by hand they are satisfiable, e.g. A = 0, δs = 1, large θ/K/s).
Author (round 1): [fixed] Added Pool.P0126.Tests.expected_regret_FO_instance: every hypothesis of expected_regret_FO is discharged on a concrete instance (ι = Fin 2, NE = 2, D = 1, Lv = 2, Ld = Lt = 0, K = 20, s = 53, θ = 106, R = 1, s0 = 2, S' = 16, M0 = 16, kk = 0, ps = 1, q = 0, δs = 0, x = 1, zero losses, g = A = 0, α = β = Bep = ρ = 0, uniform slots unif53). hA is discharged with the new lemma Chat_const_of_L_zero (zero losses ⇒ constant estimate history). Since expected_bound_FO is applied inside expected_regret_FO, its hypotheses hold on the same instance. PR.md Tests section describes it and says it is degenerate (non-vacuity only, not strength).
Reviewer A (round 1): resolved — Tests.expected_regret_FO_instance genuinely applies expected_regret_FO (the ∃ b witness is the theorem's right side), discharging every hypothesis on a concrete instance (ι = Fin 2, NE = 2, s = 53, θ = 106, …); hA via the new Chat_const_of_L_zero. Non-vacuity is now shown in Lean.
Reviewer B (round 1): resolved — Tests.lean now has expected_regret_FO_instance, which applies expected_regret_FO with every hypothesis discharged in a kernel-checked term (I read it: BtHyp, cstar = a % 2, hs via card ≤ 2 = s0, hρS, hsl = 53, hTθ, hA via the new Chat_const_of_L_zero, uniform unif53). It is degenerate but shows non-vacuity, as stated.
Reviewer C (round 1): resolved — Tests.expected_regret_FO_instance applies expected_regret_FO with every hypothesis discharged on a concrete instance (kernel-checked; gate passed). Its displayed statement ∃ b, LHS ≤ b is trivial in itself, but the proof term is what records joint satisfiability, as in P0116. It is degenerate (zero losses, A = 0), and the author says so.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0126.expected_regret_FO
Problem: (carried from step 1) No Lean instance discharges the main theorems' hypothesis list together, so non-vacuity is shown only by hand (A = 0 satisfies hA since estimates are nondecreasing; δs = 1, large θ, K, s satisfy the rest). Adding such an instantiation (as in P0116's regret_le_instance) would make the tests informative.
Author (round 1): [fixed] Same fix as A1: Pool.P0126.Tests.expected_regret_FO_instance (P0116-style ∃ b, LHS ≤ b) instantiates the full hypothesis list.
Reviewer A (round 1): resolved — Same instance as A1.
Reviewer B (round 1): resolved — Same fix as A1: the full hypothesis list of the main theorem is instantiated in Lean.
Reviewer C (round 1): resolved — Same fix as A1.

### Issue B1 (reviewer B, severity minor)
Location: FOExp.lean / expected_bound_FO and expected_regret_FO, hypothesis hA (and module docstring 'Scope')
Problem: hA requires, for EVERY coin path and slot sequence, Σ_{u∈[a,b)} A u ≤ Chat f b − Chat f a + α + β·len, i.e. the learner is compared with REALIZED slot estimates pathwise, while the conclusion subtracts the TRUE comparator loss g. If A is read as a learner's true expected loss ⟨p_u, L_u⟩, hA cannot hold pathwise (the difference to ⟨p_u, ℓ̂_u⟩ is a martingale with increments up to s), so the theorem would not apply. The usable reading is A := the learner's ESTIMATED loss ⟨p_u, ℓ̂_u⟩ (then Bep must be ≥ s in hBep), with a separate unbiasedness step to get the true expected regret, valid only on the no-overflow event. The docstring says 'realized estimates' but not this consequence; downstream users should be told that the left side is the regret of the estimated-loss sequence A, not yet of the true loss.
Author (round 1): [concede] Agreed. The module docstring now has a 'Reading of A' paragraph, and the docstrings of expected_bound_FO and expected_regret_FO say: hA compares A with REALIZED estimates pathwise; the usable reading is A = the learner's ESTIMATED loss ⟨p_u, ℓ̂_u⟩ (so Bep ≥ s); the bounded quantity is E[Σ(A − g)] for this abstract A (which may depend on all coins, future ones included), not yet a machine's true expected regret; the unbiasedness step (valid on overflow-free runs) is not proved here. PR.md's first limitation says the same, including that the name expected_regret_FO is a misnomer in this sense. The Lean statements are unchanged.
Reviewer A (round 1): resolved — Statements unchanged but the module and theorem docstrings (FOExp.lean lines ~28-30, 215, 469) now say A must be read as the ESTIMATED loss (Bep ≥ s), that the bounded quantity is not yet a true expected regret, and that the unbiasedness step is left downstream; PR.md's first limitation says the same.
Reviewer B (round 1): resolved — The module docstring (lines ~28-30) and the docstrings of expected_bound_FO and expected_regret_FO now say that A must be read as the ESTIMATED loss (Bep ≥ s), that A may depend on all coins, and that the bounded quantity is not yet a machine's expected regret (the unbiasedness step is left downstream). The Lean statements are unchanged and were correct.
Reviewer C (round 1): resolved — Conceded and documented. The module docstring (lines ~28–30) and the docstrings of expected_bound_FO and expected_regret_FO now say that A must be read as the ESTIMATED loss (Bep ≥ s) and that the unbiasedness step is not done here. The statements are unchanged, and that is the right fix for a scope point.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean
Problem: No positive control instantiates the main theorems (expected_bound_FO, expected_regret_FO), whose hypothesis lists are long. I checked joint satisfiability myself (ι = Fin 2, NE = 2, D = 1, Lv = 2, K = 20, s = 53, θ = 106, s0 = 2, δs = 0, L = g = A = 0; compiles with no sorry), so this is documentation only; adding such an instance would record it.
Author (round 1): [fixed] Added the positive control Pool.P0126.Tests.expected_regret_FO_instance, close to the instance you compiled (same NE, D, Lv, K, s, θ, s0, δs, L = g = A = 0, uniform ν; S' = 16, M0 = 16, R = 1, ps = 1, q = 0).
Reviewer A (round 1): resolved — Positive control expected_regret_FO_instance added and checked.
Reviewer B (round 1): resolved — expected_regret_FO_instance is the positive control I asked for (essentially my scratch instance, with ps = 1 instead of 1/2).
Reviewer C (round 1): resolved — The positive control expected_regret_FO_instance was added (see A1).

### Issue B3 (reviewer B, severity minor)
Location: FOExp.lean module docstring / expected_bound_FO docstring (hA)
Problem: Carried over from step 1, now documentation-only: the PR.md limitations correctly say that A must be the estimated loss (with Bep ≥ s in hBep) and that the estimated-to-true step is not done; the Lean docstrings say only 'realized estimates' and could state the same consequence for readers of the module.
Author (round 1): [fixed] The Lean docstrings (module, expected_bound_FO, expected_regret_FO) now state the consequence: A must be read as the ESTIMATED loss (Bep ≥ s), and the estimated-to-true step is left downstream.
Reviewer A (round 1): resolved — Docstrings now state the estimated-loss reading and the missing estimated-to-true step.
Reviewer B (round 1): resolved — The Lean docstrings now state the estimated-loss reading and the downstream estimated-to-true step, matching PR.md.
Reviewer C (round 1): resolved — The Lean docstrings now state the estimated-loss reading and the downstream estimated-to-true step (checked in FOExp.lean).

### Issue B4 (reviewer B, severity minor)
Location: Tests.lean
Problem: Carried over from step 1: no positive control instantiates expected_bound_FO/expected_regret_FO jointly. I compiled one myself (ι = Fin 2, NE = 2, D = 1, Lv = 2, K = 20, s = 53, θ = 106, s0 = 2, δs = 0, L = g = A = 0, uniform ν; no sorry), so the hypotheses are satisfiable; adding it would document this.
Author (round 1): [fixed] Same as B2: expected_regret_FO_instance in Tests.lean.
Reviewer A (round 1): resolved — Same instance as B2.
Reviewer B (round 1): resolved — Same as B2: the joint positive control is in Tests.lean.
Reviewer C (round 1): resolved — Same as B2.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0126.expected_regret_FO (and expected_bound_FO)
Problem: No test instantiates the main theorems. Joint satisfiability of expected_regret_FO's hypothesis list is not shown on any instance, as P0116 did for its K-query analogue with prm1: BtHyp, comparator copies cstar at every grid point, the binomial tail hs, hρS, the slot condition hsl together with hTθ, and hp/hk/hM0. These are many interacting numeric constraints (hsl forces s ≥ D(s0+D·Lv·S'+(Lv−1)S')+D·s0+1, while hTθ forces 2^{R−1}θ ≥ s·NE), so a positive control would be valuable.
Author (round 1): [fixed] Pool.P0126.Tests.expected_regret_FO_instance discharges BtHyp, comparator copies cstar j a = a % 2 at every grid point (with E, thr0 matching), the binomial tail hs (δs = 0 since every F has card ≤ 2 = s0), hρS ((3/4)^20·50 ≤ 16), hsl (exactly 53 = s) together with hTθ (53·2 = 106 = 2^0·θ), and hp/hk/hM0 (q = 0, kk = 0, M0 = 16R).
Reviewer A (round 1): resolved — The instance discharges BtHyp, cstar at every grid point, hs (δs = 0), hρS, hsl with hTθ (53·2 = 106), hp/hk/hM0; it compiles in the gate.
Reviewer B (round 1): resolved — The instance discharges the interacting numeric constraints together (hsl with s = 53 exactly, hTθ with 53·2 = 106 = 2^0·θ, hρS with (3/4)^20·50 ≤ 16, hs with δs = 0, hp/hk/hM0 with q = 0, kk = 0, M0 = 16).
Reviewer C (round 1): resolved — My issue. The instance discharges BtHyp, the comparator copies at every grid point, hs (δs = 0), hρS, hsl with hTθ (53 slots, 53·2 = 106 = θ), and hp/hk/hM0. These are exactly the interacting constraints I asked to see met jointly. expected_bound_FO and run_bound_FO_count are applied inside it on the same instance.

### Issue C2 (reviewer C, severity minor)
Location: FOExp.lean module docstring / expected_bound_FO (hA)
Problem: The learner hypothesis compares the learner's per-unit quantity A with the REALIZED ESTIMATES Chat pathwise, for every (ω, yy) and every presence interval. A real learner (Hedge on the estimates) satisfies this only with A = its estimated loss, not its true expected loss. The bound is therefore on E[Σ(Â − g)], and turning it into a regret bound for a machine needs an unbiasedness step under the actual (adapted) law that is not here. A may also depend on future coins. The docstring calls the result 'expected regret'. It should say that the bounded quantity is Σ(A − g) for an abstract A, with the estimated-vs-true step left downstream (to be checked against PR.md in step 2).
Author (round 1): [concede] Conceded and documented. The module docstring and both theorem docstrings now say that the bounded quantity is E[Σ(A − g)] for an abstract A compared with realized estimates pathwise (to be read as the learner's estimated loss), that A may depend on all coins including future ones, and that the unbiasedness step under the actual adapted law needed for a machine's expected regret is not done here. PR.md says the same in its first limitation. The statements are unchanged.
Reviewer A (round 1): resolved — Documented in module and theorem docstrings and PR.md limitations (abstract A, may depend on future coins, unbiasedness step not done); the Lean statement itself was never wrong.
Reviewer B (round 1): resolved — Conceded and documented in the module docstring and both theorem docstrings (abstract A compared pathwise with realized estimates, may depend on future coins, unbiasedness step not done). The scope is now stated accurately.
Reviewer C (round 1): resolved — My issue. The docstrings now say that the bounded quantity is E[Σ(A − g)] for an abstract A compared pathwise with realized estimates (the learner's estimated loss), that A may depend on future coins, and that the unbiasedness step for a machine's expected regret is left downstream. PR.md's first limitation already said this.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0126.expected_regret_FO
Problem: (Carried from step 1, still open.) No test instantiates run_bound_FO_count, expected_bound_FO or expected_regret_FO, so joint satisfiability of the main theorem's numeric hypotheses (hs, hρS, hsl with hTθ, hp/hk/hM0, comparator copies at every grid point) is not exhibited on any instance, unlike P0116's prm1 control for the K-query analogue. PR.md's Tests section lists only GoodA controls and should say that the main theorems are not instantiated.
Author (round 1): [fixed] The main theorem is now instantiated (expected_regret_FO_instance; expected_bound_FO is applied within it on the same instance). run_bound_FO_count is used inside expected_bound_FO, so its hypotheses are met there as well. The PR.md Tests section lists the new control and says it is a degenerate instance showing non-vacuity only.
Reviewer A (round 1): resolved — Main theorem instantiated; run_bound_FO_count and expected_bound_FO are exercised through it; tests section marks it as degenerate (non-vacuity only).
Reviewer B (round 1): resolved — The main theorem is instantiated, and run_bound_FO_count and expected_bound_FO are used within it on the same instance; the Tests description is updated.
Reviewer C (round 1): resolved — My issue. The main theorem is now instantiated, and the author reports that the PR.md Tests section describes the control as degenerate (non-vacuity only).


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are correct assemblies of merged FO results; all issues were documentation/test gaps and are fixed: a kernel-checked instance discharges the full hypothesis list of expected_regret_FO, and the docstrings and PR.md state that A is to be read as the estimated loss with the unbiasedness step left downstream.
- Reviewer B: accept — The Lean correctly assembles P0112/P0119/P0120/P0109/P0091 into the closed-form expected bound stated in the title; the statements were correct from the start. All issues were documentation or test-coverage points and are fixed: the docstrings now state the estimated-loss reading of A and the missing estimated-to-true step, and Tests.expected_regret_FO_instance discharges the full hypothesis list (matching my own scratch instance). No evidence of a defect exists.
- Reviewer C: accept — The Lean statements are correct, faithfully assembled from P0112/P0119/P0120/P0109/P0091, and not trivially true. All issues were minor and are resolved. A kernel-checked positive control now instantiates expected_regret_FO with every hypothesis discharged. The docstrings and PR.md state the abstract-learner scope: A is the estimated loss, and the estimated-to-true step is left downstream. No evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands