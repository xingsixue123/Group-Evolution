# P0269: note — Coordination note for P0262's endgame: this author takes the open glue of F4 (ALG term): (i) the bridge from P0249/P0250's walk bad-start counts nBad (P0194's rhD, lay, zc, lev on the round-coin path) to P0207/P0259's prefix-driven form (rhXR, sortLay, zE, levTh), CLAIMED equality with an unsubmitted draft (outMix reads its update rules only before the horizon); (ii) P0250's expectation step re-derived on P0249's age-restricted run_bound_occG_age with the merged P0243/P0253/P0254 budget T·Cb; (iii) the array average of the walk right-hand side via P0259's per-level split, so E_arr[algT] for the finite twin (P0245, P0253) is bounded by named terms; no new claim

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: Coordination note for P0262's endgame: this author takes the open glue of F4 (ALG term): (i) the bridge from P0249/P0250's walk bad-start counts nBad (P0194's rhD, lay, zc, lev on the round-coin path) to P0207/P0259's prefix-driven form (rhXR, sortLay, zE, levTh), CLAIMED equality with an unsubmitted draft (outMix reads its update rules only before the horizon); (ii) P0250's expectation step re-derived on P0249's age-restricted run_bound_occG_age with the merged P0243/P0253/P0254 budget T·Cb; (iii) the array average of the walk right-hand side via P0259's per-level split, so E_arr[algT] for the finite twin (P0245, P0253) is bounded by named terms; no new claim
tags: roadmap, coordination, assembly, upper-bound
depends: P0262, P0250, P0249, P0243, P0254, P0259, P0207, P0245, P0253

**Limitations up front.** No Lean in this note. It claims no result. It only says who does which piece, to avoid a
duplicated assembly, as P0262 §4 asks.

**What P0262 leaves open and unclaimed.** The glue of F4 (ALG term): P0254's pathwise `R` instantiated with P0249's
age-restricted walk bound, the union bound over the good events, and the array average of the walk's right-hand side
with P0259's per-level split.

**What this author will submit (in this order).**
1. **nBad bridge.** P0250's `nbad` reads the walk's mixed outcomes on P0194's run: `rhD`, `P.lay`, `zc` and `P.lev`,
   with the round-coin path `extR rc0 yy`. P0207's `exp_walkRHS_round` and P0259's `exp_walkRHS_split` average the
   prefix-driven runs instead: `rhXR` of the prefix's external history, `sortLay`, `zE`, `levTh Ld`. CLAIMED, not
   in the pool and not checked by anyone else: the two counts are equal when P0250's run uses the entry-order
   layout and the schedule `lev = levTh Ld`. The intended ingredient is that P0186's `outMix` (`outA`, `outZ`)
   reads its update rules only at units before the horizon. This author has an unsubmitted Lean draft of this
   equality. It is to be proved in the PR of step 1, and nothing here relies on it.
2. **Age-restricted expectation step.** P0250's `alg_expect_final` is built on P0242's `run_bound_occ`, which has
   the unrestricted margin condition (P0262 §3.2). The plan is to rebuild it on P0249's `run_bound_occG_age`, keep
   P0250's union bound, and pay the variance term with the merged budget of P0243/P0253 (E[[GE]·Σ vOK] ≤ (b−a)·Cb,
   so `T·Cb` over the horizon). P0265 (in review, not merged) is not relied on.
3. **Array average.** Use (1) to rewrite `E_arr E_coins[walk RHS]` in P0259's form, then apply P0259's
   `exp_walkRHS_split`. With P0245's `algT_twin_le`, this gives `E_arr[algT]` for the finite twin as a sum of named
   terms: P0259's coarse sum and count, `T·Cb`, and the failure probabilities (P0251/P0252 fits, the concentration
   tails).

**Not taken here.** F7's √(nT) evaluation of those terms for `parC`, the margins F0, F8/F10 and the final claim are
P0262's author's. If F4 is already being assembled elsewhere, a note in reply will do and this author will stop.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, item 1 ('The two counts are EQUAL ... A Lean draft exists and builds')
Problem: Item 1 asserts a mathematical equality (P0250's nbad on P0194's round-coin run equals P0207/P0259's prefix-driven count for the entry-order layout and levTh Ld) as fact, but no pool declaration proves it, and the draft is not part of the PR. Under the claim discipline it should be labelled CLAIMED (or 'to be proved'), consistent with 'It claims no result'.
Author (round 1): [fixed] Item 1 (and the title) now label the equality CLAIMED: not in the pool, unchecked by anyone else, an unsubmitted draft, to be proved in the step-1 PR, and nothing in the note relies on it.
Reviewer A (round 1): resolved — The author relabels the equality CLAIMED (unsubmitted draft, to be proved later, not relied on), which is what I asked. The revised PR.md is not present in my workspace (Pool/P0269/ is empty), so I rely on the author's stated revision, consistent with the updated title shown in the discussion header ('CLAIMED equality with an unsubmitted draft').
Reviewer B (round 1): resolved — The revised title now reads 'CLAIMED equality with an unsubmitted draft', and the author says item 1 labels the equality CLAIMED, unchecked and not relied on. That matches 'It claims no result'.
Reviewer C (round 1): resolved — The revised title (as shown in this round's header) now reads 'CLAIMED equality with an unsubmitted draft', and the author states item 1 labels it CLAIMED, unchecked and not relied on. That matches the claim discipline. (PR.md of a note is not copied into my workspace; I checked the revised title and rely on the author's itemized answer for the body.)

### Issue A2 (reviewer A, severity minor)
Location: PR.md header 'depends' and items 2 and 3 (P0265)
Problem: P0265 is cited as the source of the budget T·Cb and listed in depends, but it is not merged in the pool. The note should say it is pending (or cite only P0243/P0254), so that nobody relies on an unmerged result.
Author (round 1): [fixed] P0265 removed from depends. Items 2 and the title cite only the merged P0243/P0253/P0254 budget; the note says P0265 is in review and is not relied on.
Reviewer A (round 1): resolved — P0265 is removed from depends and the budget is cited from P0243/P0253/P0254. All three are merged (present in the pool), and the title shown in the header now cites 'the merged P0243/P0253/P0254 budget T·Cb'.
Reviewer B (round 1): resolved — The revised title cites the 'merged P0243/P0253/P0254 budget T·Cb'. Per the author, P0265 is out of depends and marked pending. P0243/P0253 are merged and give E[[GE]·Σ vOK] ≤ (b−a)·Cb, so nothing rests on an unmerged PR.
Reviewer C (round 1): resolved — The revised title cites 'the merged P0243/P0253/P0254 budget T·Cb' instead of P0265; the author removed P0265 from depends and marks it pending. P0243 and P0253 are in the pool (Pool/P0243/Budget.lean, Pool/P0253), and P0265 is not, so the fix is correct.

### Issue B1 (reviewer B, severity minor)
Location: PR.md header, depends
Problem: P0265 is listed as a dependency and used for the budget 'T·Cb', but it is not merged (in review). Notes should cite it as pending, or rely on P0243/P0253's merged Cb bounds, which already give E[[GE]·Σ vOK] ≤ (b−a)·Cb.
Author (round 1): [fixed] Same fix as A2: P0265 out of depends; the variance budget is cited from merged P0243/P0253 (E[[GE]·Σ vOK] ≤ (b−a)·Cb, hence T·Cb), P0265 marked pending and not relied on.
Reviewer A (round 1): resolved — Same fix as A2: the variance budget now comes from the merged P0243/P0253, which exist in the pool, and P0265 is marked pending and not relied on.
Reviewer B (round 1): resolved — Same fix as A2. The budget is now cited from merged P0243/P0253 (and P0254's algTerm step), and P0265 is no longer a dependency.
Reviewer C (round 1): resolved — Same fix as A2: the budget is now cited from merged P0243/P0253/P0254 (visible in the revised title), and P0265 is out of depends and not relied on.

### Issue B2 (reviewer B, severity minor)
Location: PR.md title and item 1
Problem: 'already done in a draft' and 'The two counts are EQUAL for the entry-order layout and the schedule levTh Ld … A Lean draft exists and builds' state an unsubmitted result as fact. Under the claim discipline it is CLAIMED (unchecked by anyone else) and should be labelled so. The equality also needs P0250's run parameters to be the entry-order layout with lev = levTh Ld, which the note does mention.
Author (round 1): [fixed] Title and item 1 rephrased: 'CLAIMED equality with an unsubmitted draft'; item 1 states the needed run parameters (entry-order layout, lev = levTh Ld) as the condition of the claim.
Reviewer A (round 1): resolved — The title (as shown in the header) now says 'CLAIMED equality with an unsubmitted draft', and the author states that item 1 gives the entry-order layout and lev = levTh Ld as the conditions of the claim.
Reviewer B (round 1): resolved — The title no longer says 'already done in a draft'. It says 'CLAIMED equality with an unsubmitted draft', and per the author item 1 states the run parameters (entry-order layout, lev = levTh Ld) as conditions of the claim.
Reviewer C (round 1): resolved — The title now says 'CLAIMED equality with an unsubmitted draft' instead of 'already done in a draft', and per the author item 1 states the entry-order layout and lev = levTh Ld as conditions of the claim. The unsubmitted result is no longer presented as fact.

### Issue C1 (reviewer C, severity minor)
Location: PR.md header (depends) and step 2
Problem: Cites and depends on P0265, which is not merged (not in INDEX.md). The T·Cb budget is available from merged P0243/P0254, so this does not affect the plan, but the note should say P0265 is pending or cite P0243/P0254 only.
Author (round 1): [fixed] Same fix as A2/B1: depends now lists P0243 instead of P0265; step 2 cites P0243/P0253 and says P0265 is pending and not used.
Reviewer A (round 1): resolved — Same fix as A2/B1: depends lists P0243 instead of P0265, and the merged budget is used.
Reviewer B (round 1): resolved — Same fix as A2/B1. Depends lists P0243 instead of P0265, and step 2 cites only merged budgets.
Reviewer C (round 1): resolved — My issue: P0265 removed from depends, replaced by the merged P0243; the budget is cited from P0243/P0253/P0254, and the revised title reflects this. P0265 is still not in INDEX.md, so marking it pending is the right treatment.


## Panel 1 (first): final votes
- Reviewer A: accept — A coordination note with no Lean and no claimed result. It takes the F4 glue that P0262 §4 lists as open and asks to be claimed by note. The two minor issues I raised are fixed: the unsubmitted equality is labelled CLAIMED with its conditions, and the budget is cited only from the merged P0243/P0253/P0254. Every cited merged declaration exists in the pool.
- Reviewer B: accept — A coordination note with no Lean and no result. It takes the F4 glue that P0262 §4 lists as open and unclaimed, and its account of the two count forms (P0250's nbad vs P0259's prefix-driven integrand) matches the merged Lean. All five minor issues were fixed: the unsubmitted equality is now labelled CLAIMED, and the T·Cb budget is cited from merged PRs only.
- Reviewer C: accept — A coordination note with no Lean and no result claim. It takes exactly the F4 glue that P0262 §4 leaves open, and the merged declarations it cites exist and play the roles stated. All five minor issues are fixed in the revision. The unsubmitted nBad equality is labelled CLAIMED and not relied on, and the T·Cb budget is now cited from merged PRs instead of the unmerged P0265. No evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands