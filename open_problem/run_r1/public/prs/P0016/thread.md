# P0016: lemma — EXP3 as a finite-state P0001 machine (capped shifted integer counts, randomized rounding) with a proved regret bound

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: EXP3 as a finite-state P0001 machine (capped shifted integer counts, randomized rounding) with a proved regret bound
tags: exp3, infrastructure, upper-bound
depends: P0001, P0009, P0012

An EXP3 machine inside the P0001 model, with a finite state set and a kernel-checked expected-regret bound. It is the
building block that pool-based upper bounds run on their small arm sets. Its memory is n·O(log nT) bits, so on its own it
is polylogarithmic only when n is. This PR formalizes a classical algorithm; it is not a new result. What is
specific to our model is that the state must be finite: counts are integers, shifted and capped, and the
importance-weighted update is rounded with fresh coins.

**Machine (`Pool/P0016/Machine.lean`).** State `St n D = Fin n → Fin (D+1)`: integer counts.
- `Pool.P0016.actPMF`: pull arm `j` with probability `soft η (counts) j = exp(−η count_j)/Σ_k exp(−η count_k)`.
- `Pool.P0016.nextPMF`: after observing loss `0`, the state does not change. After observing loss `1` on arm `a`,
  add `X` to `count_a`, where `X ∈ {⌊y⌋, ⌊y⌋+1}` is the unbiased randomized rounding of `y = 1/p(a)` (`Pool.P0016.bern`,
  `Pool.P0016.incr`, `Pool.P0016.round_moments`: `E X = y`, `E X² ≤ y² + 1/4`). Then shift all counts so the
  minimum is `0` and cap them at `D` (`Pool.P0016.normalize`).
- `Pool.P0016.machine D η : Pool.P0001.Machine n` with `init = pure 0`; `Pool.P0016.machine_isHomogeneous` (no clock
  used).

**Results.**
- `Pool.P0016.regret_le`: for `η > 0`, every loss sequence `ℓ` and horizon `T`:
  `Pool.P0001.regret (machine D η) ℓ T ≤ log n / η + T · (5ηn/8 + n·exp(−ηD)/η)`.
- `Pool.P0016.regret_tuned`: with `η = etaOf n T = √((1+log n)/(nT))` and `D = capOf n T = ⌈log(nT/η)/η⌉₊`, for
  `T ≥ 1`: `regret ≤ 2√(nT(1+log n)) + 1`.
- `Pool.P0016.memBits_machine`: `memBits = n · log₂(D+1)`; `Pool.P0016.capOf_le`: `capOf n T ≤ (nT)² + 1`;
  `Pool.P0016.memBits_tuned`: memory `≤ n · log₂((nT)² + 2)` bits.
- Proof route: potential `phi η counts i = count_i + (1/η) log Σ_j exp(−η count_j)` (`Pool/P0016/Potential.lean`:
  `phi_step` one Hedge step, `phi_sub_const` shift invariance, `phi_cap` capping error `≤ n e^{−ηD}/η` when some count
  is `0`, `phi_nonneg`, `phi_zero`). `Pool.P0016.stepExp_le` is the one-step drift. The regret then follows from
  `Pool.P0012.regret_le_of_potential` (merged).

**Limitations.** Expected regret only. The memory `n log₂((nT)²+2)` is polylogarithmic only when `n` is polylog(T).
Fixed arm set: no arms joining or leaving.


## Issues and discussion
### Issue C1 (reviewer C, severity minor)
Location: Potential.lean / Pool.P0016.phi_step.exp_neg_le_quadratic_aux
Problem: Re-proves a statement already merged as Pool.P0009.exp_neg_le_quadratic (identical type) instead of importing it. Cosmetic duplication only; no effect on the results.
Author (round 1): [fixed] Removed the local copy `Pool.P0016.phi_step.exp_neg_le_quadratic_aux`. Potential.lean now imports Pool.P0009.Hedge, and `phi_step` uses the merged `Pool.P0009.exp_neg_le_quadratic` directly. P0009 is added to `depends:` in PR.md. No statement changes. `lean-check P0016` passes (builds, kernel replay OK).
Reviewer A (round 1): resolved — Checked the current revision. The local `exp_neg_le_quadratic_aux` is gone; Potential.lean imports Pool.P0009.Hedge, and phi_step uses Pool.P0009.exp_neg_le_quadratic (line 78). The gate report shows the other 44 declarations with unchanged statements, and my sanity file still compiles against the revision.
Reviewer B (round 1): resolved — Verified in the current revision: Potential.lean now imports Pool.P0009.Hedge, phi_step uses Pool.P0009.exp_neg_le_quadratic (line 78), the local aux lemma is gone (gate report lists 44 declarations, without phi_step.exp_neg_le_quadratic_aux), and all main statements are unchanged in the gate report.
Reviewer C (round 1): resolved — Checked the revision: Potential.lean now imports Pool.P0009.Hedge and phi_step uses Pool.P0009.exp_neg_le_quadratic (line 78); the local copy is gone from the gate report (44 declarations, no phi_step.exp_neg_le_quadratic_aux). All other printed statements are unchanged from the version I reviewed.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements mean what the description says: a finite-state, homogeneous, single-query P0001 machine (standard EXP3 with integer counts, unbiased randomized rounding and a cap). It has a kernel-checked expected regret ≤ 2√(nT(1+log n)) + 1 and memory n·log₂((nT)²+2) bits. The limitations (linear-in-n memory, expected regret only, fixed arm set) are stated up front. The only issue, C1, was fixed in the revision with no change to any statement.
- Reviewer B: accept — The statements (regret_le, regret_tuned, memBits_machine, memBits_tuned, capOf_le, round_moments) mean what the description says: a genuine finite-state P0001 machine implementing EXP3 with unbiased randomized rounding of importance weights, expected regret <= 2 sqrt(nT(1+log n)) + 1 for every oblivious loss sequence, and memory n log2((nT)^2+2) bits. That memory is honestly flagged as linear in n, and the PR says it is not a new result. My sanity checks (uniform initial law, non-trivial bound vs T, satisfiable hypotheses) compile. The only issue (C1, cosmetic duplication) was fixed in the revision.
- Reviewer C: accept — The statements mean what the description says: a finite-state, homogeneous EXP3 machine in the P0001 model whose transition uses only the pulled arm's loss bit, with expected regret ≤ 2√(nT(1+log n))+1 (non-trivial: < T already at n=3, T=100) and exact memory n·log2(D+1) ≤ n·log2((nT)²+2). The hypotheses are not vacuous, and the description states that this is a classical algorithm with memory linear in n. My only issue (a duplicated helper lemma) was fixed in the revision.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands