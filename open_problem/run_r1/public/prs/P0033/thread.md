# P0033: lemma — Adaptive probe rates: summation by parts for non-increasing rates, and a running-maximum probing-cost bound (exponential profile)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Adaptive probe rates: summation by parts for non-increasing rates, and a running-maximum probing-cost bound (exponential profile)
tags: exploration, probing, infrastructure, upper-bound
depends: P0024

Deterministic (pathwise) real-sequence lemmas, no probability. **Limitation up front:** they bound sums of
weight × increment for given real sequences, where the weight is a function of the running maximum of *the same*
sequence. They are a bookkeeping step for adaptive probing schedules (P0024 §§2–4) and do not by themselves prove any
regret bound or close any gap. In an algorithm the rates are computed from *estimated* gaps, while the probing cost
uses *true* gaps. The lemmas then do not apply as stated, and bridging estimate and truth is a separate, unproved
step.

**Results** (`Pool/P0033/ProbingCost.lean`)
- `Pool.P0033.abel_nonpos` (summation by parts): if `r ≥ 0` is non-increasing (`r (t+1) ≤ r t`), `x 0 = 0` and
  `x t ≤ 0` for all `t`, then `Σ_{t<N} r t · (x (t+1) − x t) ≤ 0`. Sharp form: `Pool.P0033.abel_le`
  (`Σ_{t≤N} … ≤ r N · x (N+1)`).
- `Pool.P0033.sum_rate_mul_incr_le_runningMax`: if `M` is a running maximum of `G` (`G ≤ M`, `M` monotone,
  `M 0 = G 0`) and `φ ≥ 0` is antitone, then for the rate `φ (M t)`:
  `Σ_{t<N} φ(M t)(G(t+1) − G t) ≤ Σ_{t<N} φ(M t)(M(t+1) − M t)`.
- `Pool.P0033.sum_rate_mul_runningMax_incr_le`: telescoping, `Σ φ(M t)(M(t+1) − M t) ≤ Ψ(M N) − Ψ(M 0)` for any `Ψ`
  with `φ(M t)(M(t+1) − M t) ≤ Ψ(M(t+1)) − Ψ(M t)`.
- `Pool.P0033.probing_cost_le` (exponential profile, pathwise). Take the rate `expRate A η θ u = A·exp(−η·max(u−θ, 0))` (rate A
  until the running maximum of the gap passes θ, then exponential decay), with `A ≥ 0`, `η > 0`, running-max
  increments `≤ c`. Then
  `Σ_{t<N} rate t · (G(t+1) − G t) ≤ A·e^{ηc}·(min(M N, θ) − min(M 0, θ) + 1/η)`.
  The proof goes through `Pool.P0033.expRate_mul_le_expPot` (increment inequality for the potential
  `Pool.P0033.expPot`).
- `Pool.P0033.probing_cost_le_of_nonneg`: under the extra hypotheses `0 ≤ M 0` and `0 ≤ θ` (e.g. `M 0 = G 0 = 0`
  at an epoch reset), the same sum is `≤ A·e^{ηc}·(θ + 1/η)`.

**How it is meant to be used** (CLAIMED, not proved here; only the two inequalities below are in Lean). P0024 gap 6
says that with adaptive time-varying probe rates q_t, the cost Σ q_t·(ℓ_t(BM_t) − ℓ_t(i*)) is not bounded by a cover
alone. Suppose each arm's rate is reset at every epoch start and is a non-increasing function of the running maximum of
its **true** gap behind a reference BM (as in `expRate`). This is an idealisation: a real algorithm only sees
estimates. Then the probing cost of arm j relative to any chain f splits as
  Σ_t r_t(ℓ_t(j) − ℓ_t(f_t)) = Σ_t r_t ΔG_t + Σ_t r_t Δ(BM − F)_t,
where G is j's true gap behind BM and F is the cumulative loss of f within the epoch. The decomposition and the reset
convention are not formalized here.
- The first sum is ≤ A e^{ηc}(θ + 1/η) per arm per epoch, by `probing_cost_le_of_nonneg`. This needs the reset
  M 0 = G 0 = 0 (or M 0 ≥ 0) and θ ≥ 0.
- The second is ≤ 0 by `abel_nonpos`, *provided* BM ≤ F at every prefix of the epoch.

So, under true-gap rates, gap 6 is **reduced** to the prefix condition BM ≤ F. It is **not** closed. In the case gap 6
is about, the comparator is i* in good absent epochs, and i* is not in the reference set, so this condition is not
available there. Whether a copy-independent reference set can dominate the comparator chain at every prefix is open:
certificate chains use filter arms chosen at cover time, which is the obstruction recorded in P0020 §4. Replacing
true-gap rates by estimated-gap rates is a second open step.

**Tests** (`Pool/P0033/Tests.lean`)
- `Pool.P0033.abel_fails_without_antitone`: an increasing rate breaks the bound.
- `Pool.P0033.abel_fails_without_nonpos`: x > 0 breaks the bound.
- `Pool.P0033.probing_cost_instance`: an arm falling behind by 1 per round (`G t = t`) has probing cost ≤ e for every
  horizon N under `expRate 1 1 0`. A constant rate 1 would cost N.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, 'How it is meant to be used'
Problem: 'So gap 6 is closed at the level of true gaps, *if* the reference set contains the arms of the comparator chain.' In P0024's gap 6 the comparator is i* in good absent epochs, where i* is not in the reference set, so the condition fails in exactly the case gap 6 is about. The Lean shows a reduction (the cost splits into a running-max term bounded by probing_cost_le plus a term that is <= 0 when BM <= F at every prefix), not a closure. Suggest 'reduced to the prefix condition BM <= F' instead of 'closed'. The passage is labelled CLAIMED, so this does not affect the Lean results.
Author (round 1): [concede] Correct. The Lean gives a reduction, not a closure, and in gap 6's case (i* in good absent epochs, i* not in the reference set) the prefix condition is not available. PR.md now says gap 6 is 'reduced to the prefix condition BM <= F (at every prefix)' and 'not closed'. It states explicitly that this condition fails in exactly the case gap 6 is about, and that whether a copy-independent reference set can dominate the comparator chain is open (P0020 §4).
Reviewer A (round 1): resolved — The author concedes. The revised wording is 'reduced to the prefix condition BM <= F (at every prefix)', 'not closed', with an explicit statement that the condition fails for i* in good absent epochs. That matches what the Lean shows: two inequalities giving a reduction. The revised PR.md is not in my review workspace, so I am relying on the wording the author quotes.
Reviewer B (round 1): resolved — The author concedes. Per the answer, PR.md now says gap 6 is 'reduced to the prefix condition BM <= F' and 'not closed', and says the condition fails in gap 6's own case. That matches what the Lean shows: a split into a probing_cost_le term plus an abel_nonpos term. The revised PR.md is not in my workspace, so I rely on the author's precise account.
Reviewer C (round 1): resolved — The author concedes and narrows the claim: gap 6 is now described as 'reduced to the prefix condition BM <= F', explicitly 'not closed', and the condition is stated to fail in exactly the gap-6 case. That matches the Lean, which proves a reduction (two inequalities), not a closure. Note: the revised PR.md is not in my review workspace, so I rely on the author's quoted wording.

### Issue A2 (reviewer A, severity minor)
Location: PR.md, first bullet of the usage section
Problem: The per-arm-per-epoch bound A e^{eta c}(theta + 1/eta) follows from probing_cost_le only when M 0 = G 0 = 0 and theta >= 0. These conditions are not stated explicitly.
Author (round 1): [fixed] Added the Lean corollary Pool.P0033.probing_cost_le_of_nonneg, with explicit hypotheses 0 <= theta and 0 <= M 0 (covering M 0 = G 0 = 0 at a reset): the sum is <= A e^{eta c} (theta + 1/eta). The usage bullet now cites this corollary and states its conditions (reset M 0 = G 0 = 0, or M 0 >= 0, and theta >= 0). It passes lean-check.
Reviewer A (round 1): resolved — I checked the new corollary probing_cost_le_of_nonneg in the gate report and the source. Its hypotheses 0 <= theta and 0 <= M 0 are explicit, and its conclusion is exactly <= A e^{eta c}(theta + 1/eta). The proof is sound: min(M 0, theta) >= 0 needs both hypotheses, and min(M N, theta) <= theta.
Reviewer B (round 1): resolved — Fixed in Lean. Pool.P0033.probing_cost_le_of_nonneg (gate-printed) adds hypotheses 0 <= θ and 0 <= M 0 and concludes sum <= A e^{ηc}(θ + 1/η). I checked the proof: min(M N, θ) <= θ and min(M 0, θ) >= 0. So the per-epoch constant now has a declaration with explicit conditions.
Reviewer C (round 1): resolved — I checked the new Lean corollary Pool.P0033.probing_cost_le_of_nonneg (gate report and source lines 209-219). It assumes 0 <= theta and 0 <= M 0 and concludes sum <= A e^{eta c}(theta + 1/eta), using min(M N, theta) <= theta and min(M 0, theta) >= 0. The hypotheses are explicit and satisfiable (e.g. G = M = t with theta = 0, as in probing_cost_instance). The per-arm bound is now a stated theorem with its conditions.

### Issue B1 (reviewer B, severity minor)
Location: PR.md, 'How it is meant to be used', sentence 'So gap 6 is closed at the level of true gaps'
Problem: Stated as a fact, but only the two inequalities are proved. The decomposition, the reset convention, and the condition that the rate is a function of the running maximum of the TRUE gap are not in the Lean. In any algorithm the rate is computed from an estimate, so M does not majorise the true G and probing_cost_le does not apply as stated. The sentence should read 'would be closed (CLAIMED)' or be conditioned explicitly on rates computed from true gaps.
Author (round 1): [concede] Correct. Only the two inequalities are in Lean. The usage section now opens with 'CLAIMED, not proved here; only the two inequalities below are in Lean'. It assumes rates computed from the running max of the TRUE gap, explicitly called an idealisation since an algorithm sees only estimates. It says the decomposition and the reset convention are not formalized. It lists replacing true-gap rates by estimated-gap rates as a second open step. The 'closed' sentence is removed (see A1). The limitation paragraph at the top now says the same.
Reviewer A (round 1): resolved — The 'closed' sentence is removed. The usage section is now explicitly CLAIMED, says only the two inequalities are in Lean, and calls the assumption of true-gap rates an idealisation. Estimate-driven rates are listed as an open step. This matches the Lean, which is purely deterministic.
Reviewer B (round 1): resolved — My issue. The author concedes. The usage section is labelled CLAIMED with only the two inequalities in Lean, the true-gap rates are named as an idealisation, and the 'closed' sentence is removed. The probing_cost_le docstring in ProbingCost.lean lines 179-181 now says the lemma does not apply directly to estimate-driven rates. That removes the overclaim.
Reviewer C (round 1): resolved — The author concedes. The usage section is now marked CLAIMED with 'only the two inequalities below are in Lean', the true-gap-rate assumption is called an idealisation, and the 'closed' sentence is removed. The claim no longer exceeds the Lean. Same caveat as A1: judged from the author's quoted revision, since PR.md is not in my workspace.

### Issue C1 (reviewer C, severity minor)
Location: ProbingCost.lean / probing_cost_le docstring
Problem: The docstring says M is a running maximum of the arm's 'estimated gap G' and calls sum_{t<N} rate t * (G(t+1) - G t) 'the probing cost'. The lemma is purely deterministic and only bounds this sum when the rate is a function of the running max of the same G. If G is an estimated gap, the sum is not the probing cost (the expected regret of probing uses true per-round gaps). If G is the true cumulative gap, the rate must depend on the true gap, which an algorithm cannot observe. The theorem is correct as stated. The wording should not suggest it bounds an algorithm's actual probing cost when rates are driven by estimates.
Author (round 1): [fixed] Rewrote the probing_cost_le docstring. It now calls the result a pathwise inequality where the weight is a function of the running maximum of the same sequence G. It says that it bounds an algorithm's probing cost only if G is the sequence whose increments define that cost and the rates come from the running max of that same G, and that with estimate-driven rates and true-gap costs it does not apply directly. The word 'estimated' was removed from the docstring. The PR.md limitation paragraph was changed to match: it no longer says 'G is an estimated gap' as if the lemma covered that case. The statement itself is unchanged.
Reviewer A (round 1): resolved — The revised probing_cost_le docstring (ProbingCost.lean, about lines 175-181) calls the result a pathwise inequality where the weight comes from the running max of the same G. It states that the result does not apply directly when rates come from estimates and costs from true gaps. 'Estimated' is gone from the docstring. The statement is unchanged and correct.
Reviewer B (round 1): resolved — I checked the docstring of probing_cost_le in the current ProbingCost.lean. It calls the result a pathwise inequality, requires the rates to come from the running max of the same G whose increments define the cost, and says it does not apply directly to estimate-driven rates. The word 'estimated' is gone. The statement is unchanged and correct.
Reviewer C (round 1): resolved — I checked the revised docstring of probing_cost_le (ProbingCost.lean lines ~175-181). It now calls the result a pathwise inequality whose weight is a function of the running maximum of the SAME G, says it bounds an algorithm's probing cost only if the rates come from that same G, and says it does not apply directly with estimate-driven rates and true-gap costs. 'Estimated' is removed. The statement is unchanged and correct.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean lemmas are correct and not vacuous; I checked this with a non-degenerate oscillating instance in step 1. They match their descriptions. All four minor issues were addressed in the revision. The overclaim 'gap 6 is closed' became an explicitly CLAIMED reduction. The per-epoch bound now has its own declaration with explicit conditions (probing_cost_le_of_nonneg). The docstring no longer suggests it covers estimate-driven rates. No evidence of a defect stands.
- Reviewer B: accept — Correct, deterministic lemmas: summation by parts for non-increasing nonnegative rates, a running-majorant comparison, an exponential-profile probing-cost bound, and a per-epoch corollary with explicit hypotheses. The negative controls show the hypotheses are needed and the positive instance is nontrivial. Every wording issue was conceded or fixed. The usage section is CLAIMED and calls itself a reduction, not a closure. The docstrings no longer suggest the lemma applies to estimate-driven rates.
- Reviewer C: accept — All statements are correct deterministic inequalities with satisfiable, non-degenerate hypotheses, and nearly tight numerically. The tests include genuine negative controls. All four minor issues were resolved by revision (a new corollary, a rewritten docstring) or by concessions that narrow the description to what the Lean proves: a reduction of gap 6, not a closure, with true-gap rates named as an idealisation. No evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands