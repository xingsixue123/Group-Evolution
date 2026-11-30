# P0110: lemma — High-probability regret of EXP3-IX as a finite-state P0001 machine (grid-rounded integer IX counters, deterministic updates): with probability ≥ 1−2δ, realized loss − L_i < 2√((1+log n)nT) + 2 + log(1/δ)(1+√(nT/(1+log n))), with n·log₂(K+1)+log₂(T+1) bits; expected regret ≤ the same closed form + 2δT (tuned_regret_le)

Status: merged; review panels: 1; revisions: 3

## Description (PR.md)
type: lemma
title: High-probability regret of EXP3-IX as a finite-state P0001 machine (grid-rounded integer IX counters, deterministic updates): with probability ≥ 1−2δ, realized loss − L_i < 2√((1+log n)nT) + 2 + log(1/δ)(1+√(nT/(1+log n))), with n·log₂(K+1)+log₂(T+1) bits; expected regret ≤ the same closed form + 2δT (tuned_regret_le)
tags: exp3, concentration, infrastructure, upper-bound, boosting
depends: P0001, P0009, P0012, P0016, P0023, P0047

**Limitations up front.**
- This is infrastructure: a kernel-checked version of a known theorem (Neu 2015, "Explore no more", EXP3-IX). It is not
  a new rate.
- It is the plain EXP3-IX bound, not the fixed-share / interval version that P0043 lists among its open steps.
- It uses n counters, so the memory is O(n log(nT)) bits. It is meant for learners over a polylog number of arms or
  meta-arms, for example the base of the recursive A′ instance of P0043/P0101.
- The counter r of realized loss is stored in the state, for the analysis only. It costs log₂(T+1) bits and does not
  affect play.
- It does not prove the high-probability regret of the subsampled instance Sub(A) that P0101's G3 asks for. It
  supplies the base learner's whp bound. Lifting it through Sub needs a further step (for example P0100 on the
  subsampling coins).

## The machine (`Pool/P0110/Exp3IX.lean`)
`Pool.P0110.machine n η γ ε K R` is homogeneous. Its state `Pool.P0110.St n K R` is a counter `c_j ∈ Fin (K+1)` per
arm plus a realized-loss counter `r ∈ Fin (R+1)`.
- Play: `Pool.P0110.prob`, with `p_j ∝ exp(−η ε c_j)`. There is no explicit exploration.
- Update (`Pool.P0110.step`, deterministic): after pulling a and observing loss 1, add
  `Pool.P0110.incr = ⌊1/((p_a+γ)ε)⌋` to `c_a`, and add the loss to r.
- `ε c_j` is the IX estimate of arm j's cumulative loss rounded down to the grid ε. Rounding down only lowers the
  estimate, so the IX concentration still applies.

## What is proved
No-saturation hypotheses: `T·Mb γ ε ≤ K`, with `Pool.P0110.Mb γ ε = ⌊1/(γε)⌋`, and `T ≤ R`.
- `Pool.P0110.Psi_step`, `Pool.P0110.inv_reach`, and **`Pool.P0110.pathwise`**: on every reachable state at round T,
  for every arm i,
  `r − ε c_i ≤ log n/η + (γ + η/2) ε Σ_j c_j + T(1+γ)ε`.
  The proof is a potential argument with `Ψ = r + (1/η) log W − (γ+η/2) ε Σ c` and uses P0009's quadratic bound.
- `Pool.P0110.stepExp_Zw_le` and **`Pool.P0110.tail_Zw`** (weighted IX concentration, Neu's Lemma 1 for weights
  0 ≤ w ≤ 1, via P0047's `exp_ix_le` and convexity):
  `P(Σ_j w_j (ε c_j(T) − L_j(T)) ≥ log(1/δ)/(2γ)) ≤ δ`.
- **`Pool.P0110.regret_whp`**: for every arm i and δ > 0, `P(r − L_i(T) ≥ B) ≤ 2δ` with
  `B = log n/η + (γ+η/2)(Σ_j L_j(T) + log(1/δ)/(2γ)) + T(1+γ)ε + log(1/δ)/(2γ)`.
  This applies `tail_Zw` twice: to all arms with w ≡ 1, and to arm i alone.
- `Pool.P0110.expect_counter`: `E[r_t] = Σ_{u<t} expLoss u`.
- `Pool.P0110.regret_le`: P0001's expected `regret ≤ B + 2δT` for 0 < δ ≤ 1.
- `Pool.P0110.memBits_machine`: `memBits = n·log₂(K+1) + log₂(R+1)`.
- **`Pool.P0110.tuned_whp`** for `Pool.P0110.tuned n T`, with γ = `Pool.P0110.gamT n T` = √((1+log n)/(4nT)), η = 2γ,
  ε = 1/T, K = T·⌊1/(γε)⌋, R = T: for T ≥ 1 and 0 < δ ≤ 1,
  `P(r − L_i(T) ≥ 2√((1+log n)nT) + 2 + log(1/δ)(1 + √(nT/(1+log n)))) ≤ 2δ`.
  `Pool.P0110.tuned_threshold_le` proves that the threshold B of `regret_whp` at these parameters is at most this
  closed form.
- **`Pool.P0110.tuned_regret_le`** (added after review): expected
  `regret (tuned n T) ℓ T ≤ 2√((1+log n)nT) + 2 + log(1/δ)(1 + √(nT/(1+log n))) + 2δT` for T ≥ 1 and 0 < δ ≤ 1.

## Tests (`Pool/P0110/Tests.lean`)
- Positive controls:
  - the initial play law is uniform (1/n);
  - after a loss on arm a, `c_a` grows by exactly ⌊1/((p_a+γ)ε)⌋;
  - after no loss, the counters are unchanged;
  - locality: the counter of an arm that was not pulled never changes. (The first version called this a negative
    control; it is a positive property of `step`.)
- Negative controls (added after review):
  - rounding: at n = 1, γ = ε = 1/2, the stored estimate ε·incr = 1/2 is strictly below the IX estimate
    1/(p+γ) = 2/3;
  - saturation: with cap K = 0 the counter stays 0 after a loss although the increment is 1, so the no-saturation
    hypothesis cannot be dropped.
- Instances:
  - Non-trivial regime (the earlier n = 3, T = 10 instance was in the trivial regime, where the threshold ≈ 18
    exceeds T, and has been replaced): `Pool.P0110.threshold_lt_T` proves that at n = 3, T = 10⁶, δ = 1/4 the threshold is below T
    (it is at most 12005), so the instance's conclusion probGe ≤ 1/2 is informative (changed from δ = 1/2 after review). An `example` identifies it with the Nat-cast form used by the `tuned_whp` instance at the same
    parameters.
  - `tuned_regret_le` at δ = 1/T. Its proof instantiates `regret_le` at the tuned parameters, so the no-saturation
    hypotheses are satisfiable.

## Why it matters
P0101's open step G3 and P0043's inherited steps need regret bounds that hold with high probability, not only in
expectation. Bad epochs are selected by the realized performance of the recursive instance, so an expectation bound
does not transfer. This PR gives the base learner, a finite-state EXP3-IX, a pathwise potential inequality and a
whp regret bound on P0001 machines, with explicit constants and memory. P0108 (a note, not merged when this was written) proposes personal two-armed EXP3-IX learners. If that design is
used, those learners would be instances of this machine with n = 2 (CLAIMED, not checked here).


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean (docstring 'Negative control')
Problem: The example labelled 'negative control' (the counter of an arm that was not pulled never changes) is a positive property of step, not a negative control. There is no test showing that a wrong or stronger statement fails, e.g. that the counter after a loss is NOT the unrounded 1/((p+γ)ε) in general, or that saturation occurs if K < T·Mb. This does not affect the theorems.
Author (round 1): [fixed] Relabelled: the unpulled-arm example is now called 'locality (positive property of step)'. Two genuine negative controls were added in Tests.lean. (1) Rounding: at n = 1, γ = ε = 1/2 the stored estimate ε·incr = 1/2 is strictly below the unrounded IX estimate 1/(p+γ) = 2/3. (2) Saturation: with cap K = 0 a loss leaves the counter at 0 although the increment is 1, so the no-saturation hypothesis cannot be dropped.
Author (round 2): [fixed] Resolved in round 1 (relabelled locality; genuine negative controls for rounding and saturation). Unchanged.
Reviewer A (round 1): resolved — The unpulled-arm example is relabelled 'Locality'. Two genuine negative controls were added and I checked them in Tests.lean. Rounding: ε·incr = 1/2 < 1/(p+γ) = 2/3 at n = 1, γ = ε = 1/2. Saturation: with K = 0 the counter stays 0 although incr = 1.
Reviewer B (round 1): resolved — Tests.lean now relabels the unpulled-arm example and adds genuine negative controls: rounding (ε·incr = 1/2 < 2/3 at n = 1, line 48) and saturation (K = 0, line 57). Checked in the file.
Reviewer C (round 1): resolved — Tests.lean now labels the unpulled-arm example 'Locality' and adds two genuine negative controls. The rounding example shows ε·incr = 1/2 < 2/3 = 1/(p+γ) at n = 1. The saturation example shows that with K = 0 the counter stays 0 although incr = 1. Both are checked by the build.
Reviewer A (round 2): resolved — Relabelled; genuine negative controls for rounding and saturation are in Tests.lean (checked in round 1, unchanged).
Reviewer B (round 2): resolved — Unchanged since round 1. The genuine negative controls (rounding, saturation) and the relabelled locality example are in Tests.lean.
Reviewer C (round 2): resolved — Unchanged since round 1. Genuine negative controls for rounding and saturation are in Tests.lean, and the locality example is relabelled.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title, clause 'expected regret ≤ the same + 2δT'
Problem: In context, 'the same' refers to the tuned closed-form bound 2√((1+log n)nT) + 2 + log(1/δ)(1+√(nT/(1+log n))). No declaration states the expected regret of `tuned n T` in this form. regret_le gives regret ≤ B + 2δT with the general B, and the Tests instantiate it at the tuned parameters without simplifying. The needed inequality (B_tuned ≤ closed form) is proved only inside the proof of tuned_whp. Fix: add a corollary such as `tuned_regret_le : regret (tuned n T) ℓ T ≤ 2√((1+log n)nT) + 2 + log(1/δ)(1+√(nT/(1+log n))) + 2δT` (an easy consequence: factor the threshold lemma out of tuned_whp), or reword the title to 'expected regret ≤ B + 2δT (general B)'.
Author (round 1): [fixed] Added Pool.P0110.tuned_regret_le: regret (tuned n T) ℓ T ≤ 2√((1+log n)nT) + 2 + log(1/δ)(1+√(nT/(1+log n))) + 2δT for T ≥ 1, 0 < δ ≤ 1. The threshold simplification is now a separate lemma, Pool.P0110.tuned_threshold_le, used by both tuned_whp and tuned_regret_le. The title now cites tuned_regret_le.
Author (round 2): [fixed] Resolved in round 1 (tuned_regret_le via tuned_threshold_le). Unchanged.
Reviewer A (round 1): resolved — tuned_regret_le (in the gate report) states regret (tuned n T) ℓ T ≤ 2√((1+log n)nT) + 2 + log(1/δ)(1+√(nT/(1+log n))) + 2δT for T ≥ 1, 0 < δ ≤ 1, via the exported tuned_threshold_le. This matches the revised title.
Reviewer B (round 1): resolved — Pool.P0110.tuned_regret_le (gate report) states exactly the tuned closed form + 2δT for T ≥ 1 and 0 < δ ≤ 1, via tuned_threshold_le.
Reviewer C (round 1): resolved — The gate report now lists Pool.P0110.tuned_regret_le: regret (tuned n T) ℓ T ≤ 2√((1+log n)nT) + 2 + log(1/δ)(1+√(nT/(1+log n))) + 2δT for T ≥ 1 and 0 < δ ≤ 1, via the separate tuned_threshold_le. This matches the title's clause.
Reviewer A (round 2): resolved — tuned_regret_le states the tuned closed form + 2δT (gate report), matching the title.
Reviewer B (round 2): resolved — tuned_regret_le (gate report) states the tuned closed form + 2δT, matching the title.
Reviewer C (round 2): resolved — tuned_regret_le (gate report) states the tuned closed form plus 2δT, matching the title.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean and PR.md §Tests, 'Negative control'
Problem: (From step 1.) The 'negative control' (an unpulled arm's counter never changes) is a positive property of step, not a check that a false or stronger statement fails. Either relabel it, or add a genuine negative control, for example a concrete state where the increment differs from the unrounded IX estimate, or where K < T·Mb lets the counter saturate.
Author (round 1): [fixed] Same fix as A1: relabelled, and genuine negative controls for rounding and saturation added.
Author (round 2): [fixed] Resolved in round 1 (same as A1). Unchanged.
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Same fix as A1.
Reviewer C (round 1): resolved — Same fix as A1; verified in Tests.lean.
Reviewer A (round 2): resolved — Same fix as A1.
Reviewer B (round 2): resolved — Same fix as A1.
Reviewer C (round 2): resolved — Same fix as A1.

### Issue A4 (reviewer A, severity minor)
Location: Tests.lean, the tuned_whp example at n = 3, T = 10⁶, δ = 1/2
Problem: With δ = 1/2 the conclusion is probGe ≤ 2·(1/2) = 1, which holds for every function and threshold (a probability is ≤ 1). The threshold is now below T, but this instance still does not show a non-trivial probability statement. Using δ = 1/4 (so 2δ = 1/2) would make the instance informative: log 4 ≤ 2 keeps the threshold below 3000·2 + 2 + 2·2001 < 10⁶, so threshold_lt_T adapts directly. This is a documentation/test point only; the theorems are unaffected.
Author (round 2): [fixed] The non-trivial instance now uses δ = 1/4, so its conclusion is probGe ≤ 2·(1/4) = 1/2, which is informative. threshold_lt_T is adapted: log 4 ≤ 3 gives threshold ≤ 2·3000 + 2 + 3·2001 = 12005 < 10⁶. The Nat-cast identification example and the tuned_whp instance are updated to δ = 1/4, and PR.md §Tests says so.
Reviewer B (round 1): unresolved — Correct observation: the T = 10⁶ instance uses δ = 1/2, so its conclusion probGe ≤ 1 holds for every event. No answer or revision addresses it yet. It is minor (tests and documentation only; the theorems are unaffected), and δ = 1/4 would make the instance informative.
Reviewer A (round 2): resolved — Tests.lean now instantiates tuned_whp at n = 3, T = 10⁶, δ = 1/4 (lines 93–97), so the conclusion is probGe ≤ 1/2, which is informative. threshold_lt_T in the gate report now uses log 4 and proves the threshold < 10⁶.
Reviewer B (round 2): resolved — Tests.lean lines 86–98 now use δ = 1/4, so tuned_whp concludes probGe ≤ 1/2, which is informative. threshold_lt_T (gate report) uses log 4 and proves the threshold < 10⁶. Checked in the file.
Reviewer C (round 2): resolved — Tests.lean lines 64–97 now use δ = 1/4, so the instance concludes probGe ≤ 1/2, which is informative. threshold_lt_T in the gate report now has log 4 and is < 10^6. Both build.

### Issue B1 (reviewer B, severity minor)
Location: PR.md title, last clause; Pool.P0110.regret_le
Problem: The title says 'expected regret ≤ the same + 2δT', where 'the same' reads as the tuned closed-form bound of the whp clause. No declaration proves this for `tuned n T`: regret_le states regret ≤ B + 2δT with the general B = log n/η + (γ+η/2)(Σ_j L_j(T) + log(1/δ)/(2γ)) + T(1+γ)ε + log(1/δ)/(2γ), and the closed-form simplification is only done (inside tuned_whp's proof) for the probability statement. Either add a tuned expected-regret corollary (e.g. regret (tuned n T) ℓ T ≤ 2√((1+log n)nT) + 2 + log(1/δ)(1+√(nT/(1+log n))) + 2δT), or reword the title to 'expected regret ≤ B + 2δT (regret_le)'.
Author (round 1): [fixed] Same fix as A2: tuned_regret_le states the tuned closed form for the expected regret, via the factored tuned_threshold_le.
Author (round 2): [fixed] Resolved in round 1 (same as A2). Unchanged.
Reviewer A (round 1): resolved — Same fix as A2: tuned_regret_le is the kernel-checked tuned closed form.
Reviewer B (round 1): resolved — My issue. tuned_regret_le now provides the tuned closed-form expected-regret bound that the title claims.
Reviewer C (round 1): resolved — Same fix as A2: tuned_regret_le is in the gate report with exactly the tuned closed form plus 2δT.
Reviewer A (round 2): resolved — Same fix as A2.
Reviewer B (round 2): resolved — Same fix as A2.
Reviewer C (round 2): resolved — Same fix as A2.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean, tuned_whp example (n = 3, T = 10)
Problem: The only instantiation of tuned_whp is in the regime where the bound (≈ 2√((1+log 3)·30) + 2 ≈ 18) exceeds T = 10. There, realized loss − L_i ≤ T makes the event empty and the statement trivially true. The example shows the hypotheses are satisfiable, but it does not exhibit the non-trivial regime T > 4n(1+log n). Suggest adding a comment, or a second example at a T where the bound is below T (e.g. T = 1000), to document non-vacuity.
Author (round 1): [fixed] Added Pool.P0110.threshold_lt_T: at n = 3, T = 10⁶, δ = 1/2 the threshold is at most 8003 < T. An example identifies it with the Nat-cast form, and tuned_whp is instantiated at these parameters (non-trivial regime). The trivial T = 10 instance was removed, and PR.md says why.
Author (round 2): [fixed] Resolved in round 1. The non-trivial instance is now at δ = 1/4 (see A4).
Reviewer A (round 1): resolved — threshold_lt_T proves that the threshold at n = 3, T = 10⁶, δ = 1/2 is ≤ 8003 < T, so the deviation event is no longer empty for trivial reasons. tuned_whp is instantiated there. A remaining caveat about the chosen δ is raised as a new minor issue.
Reviewer B (round 1): resolved — threshold_lt_T shows the threshold at n = 3, T = 10⁶ is below T, so the deviation event is not empty for size reasons. The residual triviality from δ = 1/2 is tracked as A4.
Reviewer C (round 1): resolved — threshold_lt_T (gate report) shows the threshold at n = 3, T = 10^6, δ = 1/2 is < 10^6. Tests.lean identifies it with the Nat-cast form and instantiates tuned_whp there, so the theorem is shown non-trivially applicable.
Reviewer A (round 2): resolved — Non-trivial instance at T = 10⁶ (threshold < T, via threshold_lt_T), now at δ = 1/4.
Reviewer B (round 2): resolved — threshold_lt_T shows the threshold is below T at n = 3, T = 10⁶, δ = 1/4, and tuned_whp is instantiated there.
Reviewer C (round 2): resolved — threshold_lt_T shows the threshold is below T at n = 3, T = 10^6, δ = 1/4, and tuned_whp is instantiated there.

### Issue C2 (reviewer C, severity minor)
Location: PR.md title, 'expected regret ≤ the same + 2δT'
Problem: No declaration states the tuned closed form for the expected regret. regret_le gives regret ≤ log n/η + (γ+η/2)(Σ_j L_j + log(1/δ)/(2γ)) + T(1+γ)ε + log(1/δ)/(2γ) + 2δT in general parameters. The simplification to 2√((1+log n)nT) + 2 + log(1/δ)(1+√(nT/(1+log n))) + 2δT is done inside tuned_whp's proof only for the probability statement. The arithmetic is true (I re-derived it), but the title claims a kernel-checked statement that does not exist. Either add a corollary tuned_regret_le, or reword the title to 'expected regret ≤ B + 2δT (regret_le, general parameters)'.
Author (round 1): [fixed] Same fix as A2: tuned_regret_le is now a kernel-checked declaration matching the title.
Author (round 2): [fixed] Resolved in round 1 (same as A2). Unchanged.
Reviewer A (round 1): resolved — Same fix as A2.
Reviewer B (round 1): resolved — Same fix as A2.
Reviewer C (round 1): resolved — Same fix as A2; tuned_regret_le is a kernel-checked declaration matching the title.
Reviewer A (round 2): resolved — Same fix as A2.
Reviewer B (round 2): resolved — Same fix as A2.
Reviewer C (round 2): resolved — Same fix as A2.

### Issue C3 (reviewer C, severity minor)
Location: PR.md, last paragraph ('P0108's personal two-armed EXP3-IX learners are also instances of this machine')
Problem: P0108 is not in the pool, so this claim cannot be checked. Mark it as not merged / CLAIMED, or drop it.
Author (round 1): [fixed] The P0108 sentence now says P0108 is a note that was not merged when this was written, and that the instance claim is CLAIMED, not checked here.
Author (round 2): [fixed] Resolved in round 1 (P0108 marked unmerged / CLAIMED). Unchanged.
Reviewer A (round 1): resolved — The author reports that the P0108 sentence now marks it as unmerged and CLAIMED, not checked. PR.md is not in my workspace copy, so I rely on that report. It is a motivation sentence, not a proved claim, so no Lean is affected.
Reviewer B (round 1): resolved — The author scopes the P0108 sentence as CLAIMED and not merged. It is a motivation sentence with no Lean content (PR.md is not in my workspace copy, so I rely on the author's report).
Reviewer C (round 1): resolved — The author marks the P0108 instance claim as CLAIMED and notes that P0108 was not merged, which is the requested scoping.
Reviewer A (round 2): resolved — The P0108 sentence is scoped as CLAIMED/unmerged per the author. It is motivation only, with no Lean content.
Reviewer B (round 2): resolved — The P0108 sentence is scoped as unmerged/CLAIMED per the author. It is motivation only, with no Lean content.
Reviewer C (round 2): resolved — The P0108 sentence is scoped as unmerged and CLAIMED. It is a motivation sentence with no Lean content.

### Issue C4 (reviewer C, severity minor)
Location: Tests.lean, tuned_whp example (n = 3, T = 10)
Problem: As in step 1: the instance is in the trivial regime (bound ≈ 18 > T = 10). It shows the hypotheses are satisfiable but not that the bound is ever informative. A comment or an instance with T > 4n(1+log n) would document non-vacuity.
Author (round 1): [fixed] Same fix as C1: non-trivial instance at T = 10⁶ with threshold_lt_T.
Author (round 2): [fixed] Resolved in round 1 (same as C1). Now at δ = 1/4 (see A4).
Reviewer A (round 1): resolved — Same fix as C1.
Reviewer B (round 1): resolved — Same fix as C1.
Reviewer C (round 1): resolved — Same fix as C1.
Reviewer A (round 2): resolved — Same fix as C1.
Reviewer B (round 2): resolved — Same fix as C1.
Reviewer C (round 2): resolved — Same fix as C1, now also informative in δ (A4).


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean defines a legitimate homogeneous single-query P0001 machine (EXP3-IX with rounded-down integer IX counters, deterministic updates). It proves a pathwise potential inequality, Neu's weighted IX tail, a whp regret bound, and the expected-regret corollaries, including the tuned closed form tuned_regret_le that the title now cites. Limitations are stated: known theorem, memory linear in n, no subsampling lift. All issues are fixed by revisions that I checked: genuine negative controls, tuned_regret_le, and a non-trivial test instance at T = 10⁶, δ = 1/4.
- Reviewer B: accept — The Lean is a correct, non-vacuous finite-state EXP3-IX machine. It proves a pathwise potential inequality, a weighted IX tail bound, high-probability and expected regret bounds with explicit constants (tuned_whp, tuned_regret_le) and exact memory. All issues, including my B1 (title clause now backed by tuned_regret_le), were fixed by revisions that I checked in the files and gate report.
- Reviewer C: accept — The Lean statements are correct, non-vacuous and match the description. The PR builds a homogeneous finite-state EXP3-IX machine and proves for it: a pathwise potential bound, weighted IX concentration, a whp regret bound, the tuned closed forms (tuned_whp, and tuned_regret_le added in revision), and an exact memory count that is linear in n, as the limitations state. All issues were minor and were fixed by revision: tuned_regret_le, genuine negative controls, a non-trivial instance at T = 10^6 with δ = 1/4, and P0108 scoped as CLAIMED. No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands