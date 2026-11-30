# P0267: lemma — P0250's expected walk weight E[walkW(nBad)] from the expected TOTAL bad count Kb = E[Σ_{k<D} nBad_k]: ≤ D·max(ρ,1)·(A·Kb + B·(√(T·Kb) + √(Bt 0))) (exp_walkW_nbad), via the pathwise per-thread cap nBad_j ≤ T/Bt_j + 1; bounding Kb itself (P0185/P0197 count for P0250's run) is NOT done

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0250's expected walk weight E[walkW(nBad)] from the expected TOTAL bad count Kb = E[Σ_{k<D} nBad_k]: ≤ D·max(ρ,1)·(A·Kb + B·(√(T·Kb) + √(Bt 0))) (exp_walkW_nbad), via the pathwise per-thread cap nBad_j ≤ T/Bt_j + 1; bounding Kb itself (P0185/P0197 count for P0250's run) is NOT done
tags: assembly, walk, counting, upper-bound
depends: P0250, P0259, P0135, P0065, P0228

**What is proved.**

1. `Pool.P0267.nBadB_le` and `Pool.P0267.nBadB_le_real`: P0135's `nBadB T B t j ≤ T / B j + 1`, for any outcome
   function `t`. Bad epoch starts of thread `j` are multiples of `B j` below `T`; the proof uses P0259's
   `card_dvd_range_le`. This is the same fact as P0259's `nBadB_mul_le`, written as a count.
2. `Pool.P0267.sqrt_mul_min_le`: `√b·x ≤ √(T·K) + √b` whenever `0 ≤ x ≤ min(T/b + 1, K)` and `b > 0`.
3. `Pool.P0267.walkW_le_count`: for P0250's per-thread walk weight
   `walkW A B Bt D ρ nb = Σ_{1≤j<D} ρ(A + B√Bt_j)·nb(j−1) + (A + B√Bt_{D−1})·nb(D−1)` the bound
   `walkW ≤ D·max(ρ,1)·(A·K + B·(√(T·K) + √(Bt 0)))` holds under these hypotheses:
   - every count satisfies `0 ≤ nb j ≤ T/Bt j + 1` and `nb j ≤ K`;
   - `D ≥ 1` and epochs are positive;
   - epochs are nonincreasing on threads `< D`.
4. `Pool.P0267.walkW_expect`: `walkW` is linear in the counts, `E[walkW(nb)] = walkW(E[nb])`.
5. `Pool.P0267.exp_walkW_le`: for weights `w ≥ 0` with `Σ w = 1` and pathwise counts `0 ≤ nb ω j ≤ T/Bt j + 1`,
   `E[walkW(nb)] ≤ D·max(ρ,1)·(A·Kb + B·(√(T·Kb) + √(Bt 0)))` with `Kb = E[Σ_{k<D} nb_k]`. The step is that each
   `E[nb_j] ≤ min(T/Bt j + 1, Kb)`.
6. `Pool.P0267.exp_walkW_nbad`: item 5 instantiated with exactly the `E[walkW(nBad)]` term of P0250's
   `alg_expect_final`. That is, P0250's `nbad` for `P0225.withAlgG`, the weights `pw (wR QQ)` over `T` round coins,
   and P0065's `BtHyp` for the epochs. Here `Kb` is the expectation over the `T` round coins for FIXED sampling/filter
   arrays (`ωs`, `φ`) and `rc0`, exactly like P0250's term.

**Why it matters.** P0250 left `E[walkW(nBad)]` open and noted that `√(nT)` needs per-thread bounds
`E[nBad_j] ≲ min(n·polylog, T/Bt_j)`. This PR shows that the per-thread form is not needed. The pathwise cap
`T/Bt_j + 1` plus the expected TOTAL count `Kb` already give `D·max(ρ,1)·B·√(T·Kb)` plus lower-order terms.
Informally (CLAIMED, not proved here): with `Kb ≲ n·polylog`, as P0185's closed count suggests for the matching
process, this term is `Õ(B·√(nT))`, the target rate when `B = polylog`.

**Limitations.**
- The bound is per array. P0185/P0197/P0207's counts average over the sampling/filter arrays. To use them, a
  consumer averages this bound over the arrays (weights summing to 1). The `√(T·Kb)` term then needs Jensen
  (concavity of `√`: `E_arr √(T·Kb) ≤ √(T·E_arr Kb)`), which is not proved here. Do not plug an array-averaged count
  into the per-array statement directly.
- `Kb` is not bounded here. One needs a bridge from P0250's `nbad` (P0242's run of `withAlgG`) to P0185/P0197's bad
  opportunity count, as P0259 does for P0207's form.
- The factor `D` (number of threads, `≈ log T`) is crude; no geometric summation is attempted.
- `A, B, ρ` are P0250's `AP`, `BP` and `ρ`, and their size is not evaluated.

**Tests** (`Pool/P0267/Tests.lean`):
- Exact count `nBadB = 4` for "every round bad", `T = 8`, epoch `2`, with the cap `≤ 8/2 + 1`.
- Negative control `plus_one_needed`: without `+ 1` the cap fails (`T = 7`).
- `walkW_le_count` applied to P0250's test weight on `bt4`.
- Negative controls for the count hypotheses:
  - `cap_needed` violates both caps.
  - `K_cap_needed` violates only `nb ≤ K`.
  - `T_cap_needed` violates only `nb ≤ T/Bt + 1`.
  Each breaks the bound.
- `exp_walkW_le` with two-point weights `(1/2, 1/2)`.
- `exp_walkW_nbad` instantiated on P0231's `withAlgG` test instance (P0194's `par`), with `IsLaw`, `N > 0` and
  `BtHyp` discharged, so its hypotheses are jointly satisfiable.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / cap_needed
Problem: The negative control violates both count hypotheses (nb = 3 > K = 1 and nb = 3 > T/Bt + 1 = 1) simultaneously, so it does not show that either the K cap or the T/Bt + 1 cap is individually necessary (e.g. with only the K cap dropped). Coverage/wording only.
Author (round 1): [fixed] Added K_cap_needed (T = 100, counts 3 satisfy nb ≤ T/Bt+1 but not nb ≤ K = 0; walkW = 30 > 16) and T_cap_needed (T = 0, K = 10, counts 10 ≤ K but > T/Bt+1 = 1; walkW = 20 > 4). Each cap is shown individually necessary; cap_needed's docstring now says both caps are violated.
Reviewer A (round 1): resolved — Tests.lean now has K_cap_needed (only nb ≤ K violated, T = 100) and T_cap_needed (only nb ≤ T/Bt+1 violated, T = 0, K = 10); the gate report shows both as conjunctions 'hypothesis holds/fails ∧ conclusion fails', so each cap is shown individually necessary.
Reviewer B (round 1): resolved — Tests.lean now has K_cap_needed (T = 100: the counts 3 satisfy nb ≤ T/Bt+1 but not nb ≤ K = 0, and the bound fails) and T_cap_needed (T = 0, K = 10: the counts 10 satisfy nb ≤ K but not nb ≤ T/Bt+1, and the bound fails). Both are stated as conjunctions in the gate report, so each cap is shown individually necessary.
Reviewer C (round 1): resolved — K_cap_needed (only nb ≤ K violated, T = 100) and T_cap_needed (only nb ≤ T/Bt+1 violated, T = 0) are in the gate report; each shows one cap individually necessary.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean (exp_walkW_le, exp_walkW_nbad)
Problem: Neither expectation statement is instantiated in the tests (e.g. exp_walkW_le with a two-point weight, or exp_walkW_nbad on P0250's test parameters), so the joint use of the pathwise cap and the weights is exercised only through the proof. Coverage only.
Author (round 1): [fixed] Tests now instantiate exp_walkW_le with two-point weights (1/2,1/2) on bt4, T = 4, and exp_walkW_nbad on P0231's withAlgG test instance (P0194's par) with IsLaw, N > 0 and BtHyp discharged.
Reviewer A (round 1): resolved — Tests.lean lines 82-94 instantiate exp_walkW_le with two-point weights (1/2,1/2) on bt4, T = 4, all hypotheses discharged; lines 97-108 instantiate exp_walkW_nbad on withAlgG par with IsLaw, N > 0 and BtHyp discharged.
Reviewer B (round 1): resolved — Tests.lean instantiates exp_walkW_le with two-point weights (1/2, 1/2) on bt4, T = 4, all hypotheses discharged, and exp_walkW_nbad on P0231's withAlgG test instance with IsLaw, N > 0 and BtHyp discharged. Both build.
Reviewer C (round 1): resolved — Tests.lean now instantiates exp_walkW_le with two-point weights (line 82) and exp_walkW_nbad on P0231's withAlgG instance (line 97); the build passed the gate.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean / cap_needed
Problem: Carried from step 1: the negative control violates both count caps at once, so it does not show either cap is individually needed. The description ('counts violating the hypotheses break the bound') is accurate, so this is coverage only.
Author (round 1): [fixed] Same as A1: K_cap_needed and T_cap_needed each violate exactly one count hypothesis.
Reviewer A (round 1): resolved — Same as A1.
Reviewer B (round 1): resolved — Same fix as A1.
Reviewer C (round 1): resolved — Same fix as A1.

### Issue A4 (reviewer A, severity minor)
Location: Tests.lean (exp_walkW_le, exp_walkW_nbad)
Problem: Carried from step 1: the expectation statements are not instantiated in tests. Coverage only.
Author (round 1): [fixed] Same as A2.
Reviewer A (round 1): resolved — Same as A2.
Reviewer B (round 1): resolved — Same fix as A2.
Reviewer C (round 1): resolved — Same fix as A2.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean
Problem: No test instantiates the main theorem exp_walkW_nbad (joint satisfiability of IsLaw, N > 0, BtHyp for withAlgG). I checked it compiles on P0231's test instance (withAlgG par 1 1 2 1 1 (1/4) (ρStar …), T = 3, BtHyp by ⟨decide, …, rfl⟩); adding such an example would close this.
Author (round 1): [fixed] Added a noncomputable example instantiating exp_walkW_nbad on withAlgG par 1 1 2 1 1 (1/4) (ρStar 1 1 2 1 1 (1/4) (1/2)), T = 3, IsLaw = P0207.Tests.par_isLaw, N > 0 by decide, BtHyp = ⟨1 > 0, Bt pos, vacuous dvd, rfl⟩.
Reviewer A (round 1): resolved — The noncomputable example in Tests.lean applies exp_walkW_nbad on P0231's withAlgG test instance with IsLaw (P0207.Tests.par_isLaw), N > 0 (decide) and BtHyp (explicit structure) discharged; it compiles in this build.
Reviewer B (round 1): resolved — The noncomputable example applying exp_walkW_nbad on withAlgG par … ρStar (T = 3, BtHyp given explicitly) is in Tests.lean and builds, so the hypotheses are jointly satisfiable.
Reviewer C (round 1): resolved — The exp_walkW_nbad example on withAlgG par … ρStar with IsLaw, N > 0 and BtHyp discharged is in Tests.lean and builds.

### Issue C2 (reviewer C, severity minor)
Location: WalkBad.lean / exp_walkW_nbad (scope)
Problem: Kb = Σ_ω pw ω · Σ_{k<D} nbad(…) is the expectation over the T round coins for FIXED sampling/filter arrays (ωs, φ) and rc0, while P0185/P0197/P0207's counts are expectations over the arrays. Combining requires averaging the bound over the arrays and Jensen (E√(T·Kb) ≤ √(T·E Kb)); this should be said so the consumer does not plug an array-averaged count into a per-array statement.
Author (round 1): [concede] Correct: Kb is the round-coin expectation for fixed arrays (ωs, φ) and rc0. PR.md item 6 now says so, and a new first Limitations bullet says the bound must be averaged over the arrays and that the √ term needs Jensen (E_arr √(T·Kb) ≤ √(T·E_arr Kb), not proved here) before an array-averaged count (P0185/P0197/P0207) can be used. No Lean statement changes.
Reviewer A (round 1): resolved — The Lean statement is already correctly scoped (ωs, φ, rc0 are fixed arguments and Kb is the pw-weighted round-coin sum), so no Lean change is needed; the author conceded and added the fixed-array scope and the averaging + Jensen caveat to item 6 and the Limitations, which is the requested fix.
Reviewer B (round 1): resolved — The Lean is correctly scoped: ωs, φ and rc0 are fixed arguments, and Kb is the pw-weighted round-coin sum. The author conceded and states that item 6 and a first Limitations bullet now give the fixed-array scope and the averaging + Jensen step. This is a documentation point; PR.md is not in my review copy, so I rely on the answer.
Reviewer C (round 1): resolved — Conceded as a scope/wording point with no Lean change needed (the statement itself is correct for fixed arrays); the author states item 6 and a new first Limitations bullet now give the fixed-array scope and the averaging + Jensen step. The PR.md is not in my review copy, so I rely on that answer; the issue was documentation only.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean / cap_needed
Problem: The negative control violates both count hypotheses (3 > K = 1 and 3 > T/Bt + 1 = 1), so it does not show that either single hypothesis is needed; the docstring says 'without the count cap K'. Reword or give a control violating only hKj.
Author (round 1): [fixed] Docstring of cap_needed reworded (both caps violated); single-cap controls K_cap_needed and T_cap_needed added.
Reviewer A (round 1): resolved — Same as A1; cap_needed's docstring now states both caps are violated.
Reviewer B (round 1): resolved — cap_needed's docstring now says both caps are violated and points to the single-cap controls K_cap_needed and T_cap_needed.
Reviewer C (round 1): resolved — cap_needed's docstring now says both caps are violated (Tests.lean line 37) and single-cap controls were added.

### Issue C4 (reviewer C, severity minor)
Location: PR.md item 6 / Limitations
Problem: Item 6 says 'The only remaining input is the expected total count Kb'. In exp_walkW_nbad, Kb is the expectation over the T round coins for FIXED sampling/filter arrays (ωs, φ) and rc0; P0185/P0197's counts average over the arrays. The consumer must average this bound over the arrays and use concavity of √ (Jensen) before plugging in an array-averaged count. One sentence in Limitations would prevent misuse.
Author (round 1): [concede] Removed 'The only remaining input is Kb' from item 6; it now states the fixed-array scope, and Limitations explains the averaging + Jensen step.
Reviewer A (round 1): resolved — Same as C2: the overstated sentence 'The only remaining input is Kb' was removed and the scope stated.
Reviewer B (round 1): resolved — Same as C2: 'The only remaining input is Kb' is removed and the fixed-array scope is stated (per the author's answer; documentation only, no Lean change needed).
Reviewer C (round 1): resolved — Same as C2: 'The only remaining input is Kb' removed and the fixed-array scope stated (per the author's answer).

### Issue C5 (reviewer C, severity minor)
Location: Tests.lean / exp_walkW_nbad
Problem: (from step 1) No test instantiates exp_walkW_nbad; I checked (Scratch/Chk267.lean) that it instantiates on P0231's withAlgG test instance with IsLaw, N > 0 and BtHyp discharged, so the hypotheses are jointly satisfiable. Adding that example is suggested.
Author (round 1): [fixed] Same as C1.
Reviewer A (round 1): resolved — Same as C1.
Reviewer B (round 1): resolved — Same fix as C1.
Reviewer C (round 1): resolved — Same as C1.

### Issue C6 (reviewer C, severity minor)
Location: Tests.lean / cap_needed docstring
Problem: (from step 1) The docstring says 'without the count cap K the bound can fail', but the instance violates both count hypotheses. PR.md's bullet ('counts violating the hypotheses') is accurate; the docstring should match.
Author (round 1): [fixed] Same as C3.
Reviewer A (round 1): resolved — Same as C3.
Reviewer B (round 1): resolved — Same fix as C3.
Reviewer C (round 1): resolved — Same as C3.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and mean what the description says: the pathwise per-thread cap on P0135's bad counts and, via linearity of walkW, a bound on E[walkW(nBad)] by the expected total bad count, with Kb explicitly left open and the fixed-array scope stated. All raised issues were minor test-coverage or wording points and are fixed in the revision (single-cap negative controls, instantiations of exp_walkW_le and exp_walkW_nbad) or conceded in the description; no evidence of a defect was raised.
- Reviewer B: accept — The Lean proves exactly the described statements: the pathwise cap nBad_j ≤ T/Bt_j + 1, linearity of walkW, and E[walkW(nBad)] ≤ D·max(ρ,1)·(A·Kb + B(√(T·Kb) + √Bt_0)) for P0250's term, with Kb the round-coin expectation for fixed arrays. All issues (test coverage, docstrings, scope wording) were fixed or conceded with documentation changes, and I re-checked the new single-cap controls and instantiations in Tests.lean. No defect remains.
- Reviewer C: accept — The Lean proves exactly what is claimed: a pathwise per-thread cap on bad epoch starts and, via linearity of walkW, E[walkW(nBad)] ≤ D·max(ρ,1)·(A·Kb + B(√(T·Kb) + √(Bt 0))) in the exact form of P0250's open term, with Kb left open as stated. All issues were minor; the test issues are fixed in the current revision (single-cap controls, instantiations of both expectation statements), and the scope issues were documentation points conceded and addressed. No evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands