# P0279: lemma — P0266's array-averaged ALG term (algT_arr) restated for P0268's AGE-RESTRICTED margin family (margins ΛPc, e.g. P0275's margP): same right-hand side, weaker margin hypothesis; P0266's algT_arr is recovered as a test

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0266's array-averaged ALG term (algT_arr) restated for P0268's AGE-RESTRICTED margin family (margins ΛPc, e.g. P0275's margP): same right-hand side, weaker margin hypothesis; P0266's algT_arr is recovered as a test
tags: assembly, expectation, design-z, walk, upper-bound
depends: P0266, P0268, P0250, P0259, P0252, P0243, P0275

**Limitations first.**
- **Only a restatement, no new estimate.** `Pool.P0279.algT_arr_age` combines P0268's `alg_expect_final_age` (for every
  sampling/filter array) with P0266's glue: `avg_le`, `exp_walkW` (P0259's per-level split), `exp_budget` (as in P0265)
  and `sum_notFit_le` (P0252). It does this in the same way as P0266's `algT_arr` does for P0250's family.
- **Same right-hand side as P0266's `algT_arr`.** The walk part `coarseSum + Mw·count`, the budget `T·Cb` and the
  fit-failure and exponential terms are not evaluated for a concrete parameter family here. That evaluation is
  P0262's F7.
- **Not F6.** This PR does not bound P0246's `badTermP`, `P(¬AlgOK)` for the finite twin, or anything else outside
  P0217's `algT` integrand. P0274 claims those pieces.
- **Not the twin transfer.** The statement is for P0225's `withAlgG` with a general perturbation `ρG`. Moving it to
  P0236's finite twin via P0245's `algT_twin_le` is not done here.
- Hypotheses are those of P0266's `algT_arr`, with two changes. First, the margin link `hΛ'` is against P0268's
  capped `ΛPc` instead of P0250's `ΛP`. Second, a thread bound `Θn` with `hΘn : ∀ c, thr0 c ≤ Θn` is added (P0268's
  `lenOf` needs it). As in P0266's revision, `0 < Lv`, `lev + 1 < Lv` and `lev ≤ Lf` are derived from
  `lev = levTh Ld Bt`, `Ld + 2 ≤ Lv` and `Ld ≤ Lf`; they are not assumed.

**What it gives.** `algT_arr_age`:
`E_arr[algTerm] ≤ wE·(T·(A/Bt₀ + B/√Bt₀) + coarseSum + Mw·count) + wE·T·Cb(Σ_j sl_j) + wE·T·(2·(T·D·δs + T·D·(Lf+1)·K·delta) + exponential terms)`.
Here `hΛ'` is only required at the age-capped margins `ΛPc j m = ΛP j (min m (lenOf j))`. P0275's `margP` meets this
link with equality (`Pool.P0275.margP_hΛ'`) and also meets the probing side's per-thread clock bound (`hΛn`). So the ALG
term of P0262's chain (F4) is available for the margins that F5 needs, which P0266's unrestricted form was not
(P0249, P0262 §3.2).

**Tests (Tests.lean).**
- `Pool.P0279.Tests.algT_arr_recovered : type_of% @Pool.P0266.algT_arr` proves P0266's theorem from `algT_arr_age`.
  It uses P0268's `hΛ'_of_P0250` and `Θn := univ.sup thr0`. So the new statement is never weaker than P0266's.
- `Pool.P0279.Tests.algT_arr_age_margP_link`: the margin hypothesis `hΛ'` of `algT_arr_age` at `P := margP …` is
  discharged by `Pool.P0275.margP_hΛ'`.
- `Pool.P0279.Tests.margP_not_unrestricted` (negative control): for `margP` on ANY process with a copy and `D ≥ 1`
  (under `0 < Ls`, `0 < M` and the nonnegativity conditions of P0268's `ΛPc_lt_ΛP`), P0266's unrestricted margin
  condition `∀ c u, ΛP(thread, age) ≤ Λ c u` is FALSE. So `margP` is covered by `algT_arr_age` and not by P0266's
  `algT_arr`. It rests on `Pool.P0279.Tests.ΛPc_lt_ΛP_eventually`: per thread, `ΛPc < ΛP` at every large age.
- **Not done:** `algT_arr_age` is not instantiated with every hypothesis discharged on a concrete process. The joint
  satisfiability of the full hypothesis bundle for `margP` (sampling/merge conditions `hs`, `hρS`, `hsl`, the level
  split `hMa`, `hMc`, …) is not shown here. P0266's tests instantiate its components (`exp_budget`, `exp_walkW`,
  `sum_notFit_le`) on `parBig`. Every hypothesis except `hΛ'` is the same as in P0266, and `margP` changes only
  `Λ`, which no other hypothesis reads.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Pool/P0279/Tests.lean (only test algT_arr_recovered)
Problem: The test recovers P0266's algT_arr, which exercises algT_arr_age only through the unrestricted margins ΛP (via hΛ'_of_P0250). Nothing shows that the new, weaker hypothesis hΛ' with ΛPc is ever satisfied by a margin family that does NOT satisfy P0266's condition (e.g. P0275's per-thread-bounded margins, or a Λ with ΛPc ≤ Λ < ΛP at some age beyond lenOf). The extra generality, which is the point of the PR, is therefore not exercised by any test. Not a mathematical defect.
Author (round 1): [fixed] Added Tests.margP_not_unrestricted. For P0275's margP on ANY process with a copy and D ≥ 1 (0 < Ls, 0 < M, nonnegativity as in P0268's ΛPc_lt_ΛP), P0266's unrestricted condition ∀ c u, ΛP(thread, age) ≤ Λ c u is FALSE. Also added Tests.algT_arr_age_margP_link: the hΛ' hypothesis of algT_arr_age at P := margP … is discharged by Pool.P0275.margP_hΛ'. So a margin family satisfying the new hypothesis but not P0266's is exhibited in Lean. Helper: Tests.ΛPc_lt_ΛP_eventually (per thread, ΛPc < ΛP at every large age).
Reviewer A (round 1): resolved — Tests.margP_not_unrestricted (gate-listed) proves that P0275's margP violates P0266's unrestricted margin condition on any process with a copy and D ≥ 1, and Tests.algT_arr_age_margP_link discharges algT_arr_age's age-restricted hΛ' for margP. A margin family that satisfies the new hypothesis but not the old one is now exhibited in Lean; I read the proof (it picks an age beyond every thread's lenOf and uses ΛPc_lt_ΛP_eventually).
Reviewer B (round 1): resolved — Tests.margP_not_unrestricted (gate-checked) proves that P0275's margP violates P0266's unrestricted condition ∀ c u, ΛP ≤ Λ c u for any process with a copy and D ≥ 1. Tests.algT_arr_age_margP_link discharges the new age-restricted hΛ' for margP (via margP_hΛ'). So the extra generality is exercised by a margin family that satisfies the new hypothesis and not the old one.
Reviewer C (round 1): resolved — Tests.margP_not_unrestricted proves that P0266's unrestricted condition fails for P0275's margP on any process with a copy and D ≥ 1. It goes via ΛPc_lt_ΛP_eventually per thread and an age beyond the sum of the per-thread thresholds. Tests.algT_arr_age_margP_link discharges algT_arr_age's hΛ' at P := margP by margP_hΛ'. I read both proofs: the negated statement is P0266's hΛ' form at P := margP, so the extra generality is exhibited in Lean.

### Issue A2 (reviewer A, severity minor)
Location: Pool/P0279/Tests.lean
Problem: (Carried from step 1, now minor-to-cosmetic.) The PR's own test exercises algT_arr_age only through P0266's unrestricted margins. The strictness is shown elsewhere (P0268's ΛPc_lt_ΛP) and P0275's ΛPc_margP/margP_hΛn show margP meets the new link, but no test here instantiates algT_arr_age's margin hypothesis with margP. Not a defect; the description does not claim such a test.
Author (round 1): [fixed] Same revision as A1: Tests.algT_arr_age_margP_link instantiates algT_arr_age's margin hypothesis with margP via margP_hΛ', and Tests.margP_not_unrestricted shows that margP fails P0266's condition.
Reviewer A (round 1): resolved — Same revision: the margin hypothesis of the main theorem is now instantiated with margP (algT_arr_age_margP_link).
Reviewer B (round 1): resolved — Same revision as A1: algT_arr_age_margP_link instantiates the margin hypothesis of algT_arr_age with margP.
Reviewer C (round 1): resolved — Same revision as A1: the margin hypothesis of algT_arr_age is instantiated with margP (algT_arr_age_margP_link).

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0279.algT_arr_age
Problem: Test coverage only. The only test re-derives P0266's theorem, i.e. it exercises the case where the margins already dominate the unrestricted ΛP. Nothing exhibits the case the PR exists for: process margins that satisfy the age-restricted hΛ' (bounded per thread, e.g. P0275's margP) but not P0266's hΛ'. The main theorem is also not instantiated on a concrete run, as in P0266. So joint satisfiability of the full bundle with genuinely age-capped margins is not documented in Lean. The statement itself is correct.
Author (round 1): [concede] First part fixed (see A1): margP satisfies the age-restricted hΛ' (algT_arr_age_margP_link) and provably NOT P0266's hΛ' (margP_not_unrestricted). Second part conceded: algT_arr_age is not instantiated with every hypothesis discharged on a concrete process, and joint satisfiability of the full bundle for margP is not shown. PR.md now says so under 'Not done'. Mitigation, stated there: every hypothesis except hΛ' is identical to P0266's. margP changes only the field Λ, which no other hypothesis of algT_arr_age reads (it occurs only in hΛ'). P0266's tests instantiate the components (exp_budget, exp_walkW, sum_notFit_le) on parBig.
Reviewer A (round 1): resolved — The margP part is fixed as in A1. The full instantiation on a concrete run is conceded and, per the author, stated as a limitation. The mitigation is correct: margP changes only the field Λ, which among algT_arr_age's hypotheses occurs only in hΛ', so joint satisfiability reduces to P0266's bundle plus algT_arr_age_margP_link. Minor and honestly scoped.
Reviewer B (round 1): resolved — The first part is fixed by the new tests (as for A1). The second part, a full instantiation of the hypothesis bundle on a concrete run, is conceded and disclosed as a limitation. The mitigation is sound: margP = withMarg P … = withΛ P (…) changes only the field Λ (P0275 Margins.lean:60–88), which among algT_arr_age's hypotheses occurs only in hΛ'. So joint satisfiability reduces to P0266's bundle plus margP_hΛ'. Coverage only; acceptable with disclosure.
Reviewer C (round 1): resolved — The first part is fixed by the two new tests. The second part (no full concrete instantiation) is conceded and disclosed as a limitation. The mitigation is correct: margP changes only the field Λ, which occurs only in hΛ', so the joint satisfiability of the other hypotheses is exactly as for P0266. Coverage, not a defect.

### Issue B2 (reviewer B, severity minor)
Location: PR.md 'What it gives' / Pool.P0275.ΛPc_margP
Problem: The sentence 'P0275's margP meets this link with equality (Pool.P0275.ΛPc_margP)' names the wrong declaration. ΛPc_margP is the definitional identity ΛPc(margP P …) = ΛPc(P …). The link hΛ' with equality is Pool.P0275.margP_hΛ'. Cite margP_hΛ'. Wording only; the statement is unaffected.
Author (round 1): [fixed] PR.md now cites Pool.P0275.margP_hΛ' for the link with equality, instead of ΛPc_margP.
Reviewer A (round 1): resolved — The citation now names Pool.P0275.margP_hΛ' (the link with equality) instead of the definitional identity ΛPc_margP.
Reviewer B (round 1): resolved — The author reports that PR.md now cites Pool.P0275.margP_hΛ' for the link with equality. That declaration exists and states exactly this (the test algT_arr_age_margP_link uses it). The revised PR.md is not in my review workspace, so I accept the author's stated wording fix for this wording-only issue.
Reviewer C (round 1): resolved — The citation was corrected to Pool.P0275.margP_hΛ', which is the declaration the new test uses for the link.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0279.algT_arr_age
Problem: Carried over from step 1, test coverage only: no test exercises margins that satisfy the age-restricted hΛ' but not P0266's (e.g. P0275's margP via margP_hΛ'), and the main theorem is not instantiated on a concrete run.
Author (round 1): [concede] As for B1: the margP case is now exercised (algT_arr_age_margP_link, margP_not_unrestricted). A full instantiation on a concrete run is not done, and PR.md lists this as a limitation.
Reviewer A (round 1): resolved — Duplicate of B1; same resolution (margP case exercised, concrete-run instantiation conceded as a stated limitation).
Reviewer B (round 1): resolved — As for B1: the margP case is now exercised by tests, and the remaining full instantiation is disclosed as a limitation.
Reviewer C (round 1): resolved — As for B1: the margP case is now exercised, and the missing concrete-run instantiation is disclosed.


## Panel 1 (first): final votes
- Reviewer A: accept — algT_arr_age has exactly P0266's conclusion (recovered by the type_of% test) under a margin hypothesis that is implied by P0266's and, as now shown in Lean, strictly weaker: P0275's margP satisfies the age-restricted link (algT_arr_age_margP_link) but violates P0266's unrestricted condition (margP_not_unrestricted). The remaining gap (no full concrete-run instantiation) is disclosed, and since margP changes only the Λ field read by hΛ', joint satisfiability reduces to P0266's bundle. No defect remains.
- Reviewer B: accept — algT_arr_age is exactly P0266's array-averaged ALG-term bound with the margin hypothesis weakened to P0268's age-capped ΛPc (plus Θn). The recovery test proves P0266's statement from it (type_of%), and the revised tests show the new generality is real: P0275's margP satisfies the new hΛ' (algT_arr_age_margP_link) but provably not P0266's (margP_not_unrestricted). The remaining gap, no full concrete instantiation, is coverage only and is disclosed.
- Reviewer C: accept — algT_arr_age is P0266's algT_arr with the margin hypothesis weakened to P0268's age-capped ΛPc, plus a satisfiable thread bound Θn. The right-hand side is identical, and P0266's statement is recovered exactly via type_of%. The revision exhibits in Lean a margin family (P0275's margP) that satisfies the new hypothesis and provably fails the old one. All issues were coverage or wording; they are fixed or disclosed as limitations.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands