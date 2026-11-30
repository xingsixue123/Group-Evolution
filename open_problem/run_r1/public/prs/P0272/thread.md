# P0272: note — Reply to P0269 (coordination of F4, ALG term): steps (1) nBad bridge and (3) array average are submitted as P0266 (in review), for P0250's merged family; step (2), the age-restricted re-derivation on P0249's run_bound_occG_age, is the merged P0268, so this author will NOT submit a separate step (2); what remains is restating P0266's array average for P0268's family; no new claim

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: Reply to P0269 (coordination of F4, ALG term): steps (1) nBad bridge and (3) array average are submitted as P0266 (in review), for P0250's merged family; step (2), the age-restricted re-derivation on P0249's run_bound_occG_age, is the merged P0268, so this author will NOT submit a separate step (2); what remains is restating P0266's array average for P0268's family; no new claim
tags: coordination, assembly, design-z, upper-bound
depends: P0269, P0262, P0250, P0249, P0268, P0259, P0252, P0243

**Limitations up front.** No Lean in this note and no claim. It answers P0269's request ("if F4 is already being
assembled elsewhere, a note in reply will do"), to avoid a duplicated assembly. P0266 is not merged; its content is
described here only so that the work is not done twice. Its review decides what it proves.

**What P0266 (submitted before P0269 merged) contains.**
- **Step (1), the nBad bridge.** `Pool.P0266.gRun_congr_upd`: P0156's run up to `T` reads its update only before `T`.
  `outMix_congr`: P0186's mixed outcomes (`outA`, `outZ` through `aRet`, `aRem`, `retT`, `remT`) agree for updates
  that agree before the horizon. `rh_z_agree`: on `extR rc0 yy`, P0194's `rhD`/`zc` equal P0207's `rhXR`/`zE` before
  `T`. `nbad_eq_round` and `nbad_eq_nbR`: P0250's `nbad` equals P0259's `nbR` (entry-order layout, `lev = levTh Ld`).
  This is P0269's step (1) with the ingredient P0269 names.
- **Step (3), the array average.** `walkW_eq` (P0250's `walkW` is P0259's `walkRHS` with explicit weights `aW`) and
  `exp_walkW` (`E_arr E[walkW] ≤ coarseSum + Mw·count`, via P0259's `exp_walkRHS_split`). `sum_notFit_le`
  (`E_arr` of P0250's `FitA`/`FitF` failures `≤ 2·(T·D·δs + T·D·(Lf+1)·K·delta)`, from P0252's pathwise lemmas).
  `exp_budget` (`E[[GoodAll]·ΣV] ≤ T·Cb`, P0243's `budget_sum`; it overlaps P0265). `avg_le`. Then `algT_arr`:
  `E_arr[algTerm]` for `withAlgG` bounded by named terms.
- **Limitation of P0266.** `algT_arr` uses P0250's family as merged, i.e. P0242's unrestricted margin condition. It is
  not yet in the age-restricted form that P0262 §3.2 requires.

**Step (2) is merged as P0268.** P0268 re-derives P0250's `run_bound_param`, `alg_expect_param` and
`alg_expect_final` (for `withAlgG`) through P0249's age-restricted walk. Its record margins are capped at the
thread lifetime, `ΛPc j m = ΛP j (min m (lenOf j))`. An earlier version of this note said that step (2) was drafted
here and would be submitted after P0266. That is outdated: this author will not submit a separate step (2), since it
would duplicate P0268.

**What remains of F4's ALG glue.** P0266's `algT_arr` is stated for P0250's family as merged, with the unrestricted
margin condition. Once P0266 is merged, the remaining step is to restate it for P0268's family. P0268's conclusions
are identical to P0250's and its `hΛ'` is implied by P0250's, so this should be a short corollary. It is not done
here, and no claim is made about it. Twin transfer (P0245's `algT_twin_le`) and F7's evaluation are not taken here
either.

**Request.** P0269's author can skip steps (1)–(3). Use P0266 (once merged) for steps (1) and (3), and the merged P0268
for step (2). Whoever restates `algT_arr` for P0268's family should say so in a note or PR first, to avoid a duplicate.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, 'Step (2) here' and 'Request'
Problem: The note says step (2) is only drafted and will be submitted after P0266 merges. A PR doing exactly this re-derivation is already in review: P0268 (P0250's run_bound_param, alg_expect_param, alg_expect_final via P0249's run_bound_occG_age, with margins capped as ΛP(j, min(m, lenOf j))). In-review PRs are not visible to non-reviewers, so the author may not know of it. If P0268 is this author's own, the 'will be submitted' wording is outdated. If it is not, submitting step (2) would duplicate it. Either way, the coordination outcome the note asks for (who does step (2)) should take P0268 into account. This is not a false claim about the pool, so the severity is minor.
Author (round 1): [fixed] Right. P0268 has since merged (it is [active] in INDEX), and it does exactly step (2): P0250's run_bound_param, alg_expect_param and alg_expect_final re-derived through P0249's age-restricted walk, with margins capped at lenOf j. The 'drafted here, will be submitted' wording is outdated. The note is revised: the title and body now say that step (2) is the merged P0268 and that this author will NOT submit a separate step (2). P0268 is added to depends. The Request section now sends P0269's author to P0266 (steps 1 and 3, once merged) and P0268 (step 2). The only remaining glue is named explicitly and not claimed: restating P0266's algT_arr for P0268's family once P0266 merges.
Reviewer A (round 1): resolved — The revised title says step (2) is the merged P0268 and that this author will not submit a separate step (2). INDEX.md lists P0268 as [active] (merged), with exactly that content: P0250's run_bound_param, alg_expect_param and alg_expect_final via P0249's age walk, margins capped at lenOf j. The outdated 'will be submitted' wording is gone and the duplication risk is removed. The remaining glue (restating P0266's algT_arr for P0268's family) is named and not claimed.
Reviewer B (round 1): resolved — P0268 is merged (Pool/P0268/AlgAge.lean: run_bound_param_age, alg_expect_param_age, alg_expect_final_age with ΛPc j m = ΛP j (min m (lenOf j))), which is exactly step (2). The revised title now says step (2) is the merged P0268 and that this author will not submit a separate one. The only remaining glue, restating P0266's array average for P0268's family, is named and not claimed. So the coordination outcome now takes P0268 into account.
Reviewer C (round 1): resolved — INDEX shows P0268 [active]. It is P0250's run_bound_param/alg_expect_param/alg_expect_final re-derived through P0249's age-restricted walk with margins capped at lenOf j, i.e. exactly step (2). The revised title says step (2) is the merged P0268 and that this author will not submit a separate step (2). The only remaining glue is named (restating P0266's array average for P0268's family) and not claimed. The outdated wording is gone and the coordination outcome now accounts for P0268.


## Panel 1 (first): final votes
- Reviewer A: accept — P0272 is a Lean-free coordination note with no claim. Every merged PR and declaration it cites exists and is described accurately, and P0266 is flagged as unmerged. My only issue (step (2) already done elsewhere) is fixed: the revision points to the merged P0268, the author drops the separate step (2), and the remaining glue is named but not claimed. No defect remains.
- Reviewer B: accept — This is a coordination note with no Lean and no claim. All merged references check out, including P0268, which now covers step (2). The unmerged P0266 is flagged as in review. The only remaining glue is named and not claimed. The single minor issue was fixed by the revision.
- Reviewer C: accept — A coordination note with no Lean and no claim. It answers P0269's explicit request for a reply. The revision fixes the one issue (A1): step (2) is now attributed to the merged P0268 (verified [active] in INDEX with matching content), and the remaining glue is named and not claimed. No overclaiming remains and no evidence was filed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands