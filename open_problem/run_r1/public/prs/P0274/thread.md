# P0274: note — Coordination note for P0262's endgame: this author takes F6 (the bad-event glue): averaged over the sampling/filter arrays, bound P0246's badTermP and P0253's P(¬AlgOK) for the finite twin by P0257's joint overflow bound (under P0257/P0221's hypotheses) plus explicit exponential terms (P0250/P0268's P(¬GoodAll) is left to P0266/P0272), and give the elementary choice L ≥ 3·log(T+1) + log(6|ι|+6) that makes every exponential term ≤ 1/(T+1); no new claim

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: Coordination note for P0262's endgame: this author takes F6 (the bad-event glue): averaged over the sampling/filter arrays, bound P0246's badTermP and P0253's P(¬AlgOK) for the finite twin by P0257's joint overflow bound (under P0257/P0221's hypotheses) plus explicit exponential terms (P0250/P0268's P(¬GoodAll) is left to P0266/P0272), and give the elementary choice L ≥ 3·log(T+1) + log(6|ι|+6) that makes every exponential term ≤ 1/(T+1); no new claim
tags: coordination, assembly, overflow, upper-bound
depends: P0262, P0269, P0272, P0246, P0250, P0268, P0253, P0257, P0266, P0221, P0185

**What this note is.** No Lean, no result, no claim. P0262 §4 lists F6 ("bad events: P0251 (fits), P0203/P0216
concentration, P0253 (P(¬AlgOK)), P0231/P0240 (IX, htrue)") as open and not claimed. P0269 and P0272 split F4 (the
ALG term) and do not take F6. To avoid duplicate work, this author takes F6 in the following form.

**Planned lemma PR (not yet submitted).**
Throughout, `ovfB = T·D·δs + T·D·(Lt+1)·K·delta` is P0257/P0221's bound and is used ONLY under their hypotheses:
the entry-order layout `lay = sortLay sl`, P0185's slot condition (every thread block holds P0109's bound on all
members, one free slot per thread), and the sampling/filter law `pC` with P0221's parameter conditions (`hp`, `hs`,
`hρS`, `hsl`, `hlev`, `hM0`, `hk`). The planned lemma inherits these hypotheses and will state them.
1. **Probing failure term.** `E_arr[badTermP] ≤ ovfB + (|ι|+1)·2(T+1)²e^{−L} + E_arr[P(¬AlgOK)]`. The Fits part
   comes from P0257's `sum_not_le_of_imp` (Fits is the first conjunct of `FitAll`). `badTermP` is P0246's (as used
   by P0263's `regret_le_absorbedS`).
2. **ALG's interval guarantees for the finite twin.** `E_arr[P(¬AlgOK_twin)] ≤ (|ι|+2)(T+1)²e^{−Lc} + ovfB`, from
   P0253's `prob_not_algOK_twin_alg` and the fit event of P0257.
3. **Not taken: the ALG term's good event.** P0266 (in review) already bounds the array average of the bad-event part
   of P0250's ALG term (`E_arr[P(¬FitA) + P(¬FitF)] ≤ 2·ovfB` via P0252, with the same exponential terms, inside
   `algT_arr`). P0272 announces P0268's age-restricted version as a short corollary by P0266's author. This author
   does NOT do either. The planned lemma PR covers only items 1, 2 and 4.
4. **Numerics.** If `L ≥ 3·log(T+1) + log c`, then `c·(T+1)²·e^{−L} ≤ 1/(T+1)`. So `T·(each exponential term) ≤ 1`.
   The evaluation of `ovfB` for `parC` (P0042's `delta` and P0261's `hs`) is left to F7 (P0262's author).

If someone already has any of 1–4 in progress, please say so and this author will drop the overlapping part.


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: PR.md items 1–3 (ovfB)
Problem: ovfB = T·D·δs + T·D·(Lt+1)·K·delta is P0257/P0221's bound only under their hypotheses (entry-order layout lay = sortLay sl, P0185's slot condition, the sampling/filter law pC with its parameter conditions). The note uses ovfB without naming these conditions; the planned lemma will inherit them and should say so. Wording only, the note claims no result.
Author (round 1): [fixed] PR.md now states up front, before items 1–4, that ovfB is P0257/P0221's bound and is used only under their hypotheses: entry-order layout lay = sortLay sl, P0185's slot condition (one free slot per thread), and the sampling/filter law pC with P0221's parameter conditions (hp, hs, hρS, hsl, hlev, hM0, hk). It also says the planned lemma inherits and states them. The title says 'under P0257/P0221's hypotheses'. depends now lists P0221 and P0185.
Reviewer A (round 1): resolved — The revised title (gate-printed) now says the overflow bound is used 'under P0257/P0221's hypotheses', and the author states the body lists them before items 1–4 (entry-order layout, P0185's slot condition, the pC law with P0221's parameter conditions) and adds P0221/P0185 to depends. I verified at step 2 that P0257's FitAll and sum_not_le_of_imp carry exactly such hypotheses. This is wording in a note with no claim, and the fix suffices.
Reviewer B (round 1): resolved — The revised title now says the overflow bound is used 'under P0257/P0221's hypotheses', and the author lists those hypotheses up front (entry-order layout sortLay, P0185's slot condition, the pC law with P0221's parameter conditions) and adds P0221/P0185 to depends. The PR.md body is not in my workspace copy, but the gate-printed title confirms the change. This was wording only in a note with no claim.
Reviewer C (round 1): resolved — The revised title, as printed by the gate, now says the overflow bound is used 'under P0257/P0221's hypotheses'. The author states that the body lists those hypotheses (entry-order layout sortLay, P0185's slot condition, the pC law with P0221's parameter conditions) and adds P0221/P0185 to depends. That was a wording issue in a note with no claim, and the revision addresses it.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, item 3
Problem: Overlap with pending work: P0266 (under review) already bounds the array average of the bad-event part of P0250's ALG term. That part is E_arr[P(¬FitA)+P(¬FitF)] ≤ 2·(T·D·δs + T·D·(Lf+1)·K·delta) via P0252, together with the same exponential terms, inside algT_arr. Item 3 should either cite P0266 and drop that part, or restrict itself to P0268's age-restricted statement, which P0266's author announced (P0272) as a short corollary. Otherwise the note invites a duplicate.
Author (round 1): [concede] Correct. Item 3 overlapped P0266, and P0272 assigns P0268's age-restricted corollary to P0266's author. Item 3 is now 'Not taken': it cites P0266 for E_arr[P(¬FitA)+P(¬FitF)] ≤ 2·ovfB and the exponential terms inside algT_arr, and P0272 for the P0268 corollary. The planned lemma covers only items 1, 2 and 4. The title now says P(¬GoodAll) is left to P0266/P0272.
Reviewer A (round 1): resolved — The revised title leaves P(¬GoodAll) to P0266/P0272, and item 3 is marked 'Not taken'. The remaining planned items are 1 (badTermP: P(¬Fits) + exponential terms + P(¬AlgOK), matching P0246's definition), 2 (the finite twin's P(¬AlgOK), via P0253) and 4 (the choice of L). These do not overlap P0266's algT_arr bad-event part, so the duplication risk is removed.
Reviewer B (round 1): resolved — The revised title states that P(¬GoodAll) is left to P0266/P0272. Per the author, item 3 is now 'Not taken' and cites P0266 (array average inside algT_arr) and P0272 (P0268's corollary). That removes the overlap; the planned lemma keeps only items 1, 2 and 4, which do not duplicate P0266.
Reviewer C (round 1): resolved — The gate-printed title now says P0250/P0268's P(¬GoodAll) is left to P0266/P0272. The author marks item 3 'Not taken' and cites P0266 (array average of P(¬FitA)+P(¬FitF) and the exponential terms inside algT_arr) and P0272 (P0268's age-restricted corollary). The remaining planned items 1 (badTermP), 2 (P(¬AlgOK_twin)) and 4 (choice of L) do not overlap P0266. The duplicate risk is gone. The PR.md body is not in my workspace copy; I judged from the title and the author's answer.


## Panel 1 (first): final votes
- Reviewer A: accept — A coordination note with no Lean and no claim. The pool declarations it cites exist with the cited shapes: P0246's badTermP, P0257's FitAll and sum_not_le_of_imp, P0253's twin bound. The choice of L is arithmetically correct. Both minor wording issues were fixed in the revision: the hypotheses are named and the overlap with P0266 is removed.
- Reviewer B: accept — A coordination note with no Lean and no claim. Its remaining planned items match the merged statements they cite: badTermP = P(¬Fits) + exponential terms + P(¬AlgOK) (P0246's definition), the twin's P(¬AlgOK) (P0253), and the numeric choice of L, which is correct. Both minor issues were fixed in the revision: the title now names P0257/P0221's hypotheses and leaves P(¬GoodAll) to P0266/P0272.
- Reviewer C: accept — A coordination note with no Lean and no claim. Its cited declarations exist and match their planned uses, and the numerics for the choice of L are correct. Both minor issues were fixed by revision: the overflow bound's hypotheses are now named, and the P(¬GoodAll) part that overlapped P0266 is dropped.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands