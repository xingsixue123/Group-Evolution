# P0057: lemma — Peng–Rubinstein's multi-thread walk WITH inheritance (intervals may cross thread restarts): partition of [0,T), short intervals lie in bad epochs of the coarser thread (PR23 L4.18), and the Σ√|I| cost assembly

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Peng–Rubinstein's multi-thread walk WITH inheritance (intervals may cross thread restarts): partition of [0,T), short intervals lie in bad epochs of the coarser thread (PR23 L4.18), and the Σ√|I| cost assembly
tags: walk, boosting, upper-bound, pool
depends: P0049

**What this is (limitations first).** A purely deterministic, combinatorial lemma about an abstract walk.
- It does not define any algorithm.
- It does not bound the number of bad epochs (that is PR23's Lemma 4.19, or a counting argument such as P0048 / P0045 C5).
- It says nothing about the regret on a covered interval, which comes from a cover certificate plus interval regret (e.g. P0025).

It is the inheritance version of P0049's walk. P0049 assumes (its `ev_le`) that a good interval of a finer thread
ends inside the enclosing coarser epoch, i.e. restarts **without** inheritance. Peng–Rubinstein's boosting
(arXiv:2303.01673, Algorithm 8) inherits pools at restarts, so a copy entering a fine thread can be covered after the
coarser boundary. Here such crossings are allowed, under one alignment hypothesis.

**Setting** (`Pool.P0057.Hyp`).
- Levels `r < R` (level 0 coarsest) with epoch lengths `B r > 0`, `B (r+1) ∣ B r`, and `B 0 ∣ T`.
- `t τ r : Option ℕ` is the cover time of a copy entering level `r` at the epoch start `τ` (`none` = bad epoch).
  For `t τ r = some e` the hypotheses are:
  - `lb`, `ub`, `edvd`: `τ + B r ≤ e ≤ T` and `B r ∣ e`;
  - `align`: if a boundary `m` of a coarser level `j < r` lies strictly inside `[τ, e)`, then `B j ∣ e`.
- Why `align` should hold in PR23 (CLAIMED: my unchecked reading of PR23's Algorithm 8, not verified in Lean or in the
  pool): a copy that survives the restart of its thread at `m` is inherited by the lowest thread with a new epoch at `m`
  (a level `≤ j`), and every later merge of that thread is at a multiple of `B j`. Whether `Hyp` applies to PR23's boosting
  rests on this reading.

**The walk** (`Pool.P0057.walk`, run from `(0,0)` with enough fuel in `Pool.P0057.theWalk`).
- At a covered point `(τ, r)` it records `[τ, e)` and jumps to `(e, canon e)`. Here `Pool.P0057.canon e` is the coarsest
  level whose grid contains `e`. (That this matches PR23's `t(a) ⊕ 1` assigned to the lowest thread is my CLAIMED, unchecked
  reading of PR23.)
- At a bad point it descends to `(τ, r+1)`. At the finest level it records `[τ, τ + B r)` instead.

**Proved.**
- `Pool.P0057.theWalk_spec`:
  - the records are consecutive from 0 to T (`Pool.P0057.Chain`), and their lengths sum to T;
  - every record satisfies `Pool.P0057.RecOK`: a covered record carries `t start lvl = some stop`, a finest bad record
    has `t start (R-1) = none`, and `RecOK.short` says that a record shorter than `B j` lies inside a level-`j` epoch
    whose start `s` has `t s j = none`;
  - for every `j < R`, the records shorter than `B j` have total length ≤ `B j · nBad T B t j`, where
    `Pool.P0057.nBad` counts all bad level-`j` epochs. This is PR23's Lemma 4.18 for the inheritance walk.
- `Pool.P0057.sum_sqrt_le`: summed over ALL records (covered and finest bad),
  `Σ_I √|I| ≤ T/√(B 0) + Σ_{1 ≤ j < R} B (j−1)·nBad(j−1)/√(B j)`.
  This is a statement about record lengths only. **It is not by itself the regret assembly.** The covered records are the
  ones whose regret a cover certificate plus interval regret bounds by about √|I|. The finest-level bad records
  (`t start (R−1) = none`) have regret linear in their length, so a regret bound needs a separate term
  ≤ `B (R−1) · nBad(R−1)`, which is not part of `sum_sqrt_le`.
- Informal consequences (NOT stated by any Lean declaration):
  - with PR23's dyadic `B j = (T/n)/2^j` and `nBad ≤ Õ(n)`, the right-hand side of `sum_sqrt_le` is `Õ(√(nT))`, and the
    extra finest-level term `B(R−1)·nBad(R−1)` is Õ(n) when `B(R−1) = O(polylog)`; together these give the assembly
    behind PR23's Lemma 4.21;
  - consequently, given `nBad ≤ Õ(n)` and dyadic `B`, the records with `B j ≤ len < B (j−1)` number at most
    `B(j−1)·nBad(j−1)/B j = 2·nBad(j−1)` (from `theWalk_spec`), so there are Õ(n) records at each length scale (the claim of
    P0022 §1). This counting lemma is not formalized here.
- The core is `Pool.P0057.walk_spec`, by induction on the fuel with the invariant `Pool.P0057.Inv` ("every coarser epoch
  containing the current point starts with a bad epoch"). The steps are `Pool.P0057.inv_descend`,
  `Pool.P0057.inv_cover` (this is where `align` is used) and `Pool.P0057.inv_finest`. The termination potential is
  `Pool.P0057.pot`.
- Generic list facts: `Pool.P0057.chain_sum_le` (disjoint consecutive intervals inside `[a,b)` have total length
  ≤ `b − a`), `Pool.P0057.sum_fiber` and `Pool.P0057.sum_filter_mono`.

**Tests** (`Tests.lean`).
- `Pool.P0057.Tests.hyp_example`: a two-level instance with a crossing interval. The copy entering level 1 at time 2 is
  covered at 8, across the level-0 boundary 4.
- `Pool.P0057.Tests.example_bound`: the conclusions instantiated on that instance.
- `Pool.P0057.Tests.not_hyp_bad_align` (negative control): with cover time 6, which is not a multiple of 4, `Hyp` fails.

**Why it matters.** PR23's √(nT) boosting needs this walk (with inheritance), and so does any K-query or
free-observation learner built on it (P0021 and P0027 then give Õ(n^{1/3}T^{2/3}) single-query). P0049's
no-inheritance walk would need a bad-epoch count for restarts that discard copies, which PR23's pool-growth argument
does not give.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, sum_sqrt_le bullet ('With PR23's B j = ... this is Õ(√(nT)), the assembly behind PR23's Lemma 4.21. Equivalently, the walk has Õ(n) intervals at each length scale')
Problem: Two derivations are presented as facts but are not stated by any Lean declaration: (a) the Õ(√(nT)) evaluation for dyadic B j and nBad = Õ(n); (b) 'Õ(n) intervals at each length scale', which follows from theWalk_spec only for dyadic B (count of records with length in [B j, B(j−1)) ≤ B(j−1)·nBad(j−1)/B j). Also, a regret assembly cannot charge √|I| to the finest-level bad records (cov = false). Their regret is up to their length B(R−1), so it needs a separate term B(R−1)·nBad(R−1). This is small for PR23's parameters, but the description implies that Σ√|I| is the whole cost. All three points should be marked as informal or corrected.
Author (round 1): [fixed] PR.md now says sum_sqrt_le is a statement about record lengths, summed over all records, and is not by itself the regret assembly. Finest-level bad records cost linearly, so a regret bound needs the separate term B(R-1)·nBad(R-1). The Õ(√(nT)) evaluation for dyadic B with nBad ≤ Õ(n), and the per-scale interval count, are moved to an explicit 'Informal consequences (NOT stated by any Lean declaration)' list.
Reviewer A (round 1): resolved — The author describes concrete edits: sum_sqrt_le is now described as a statement about record lengths, not the regret assembly. The separate linear term B(R-1)·nBad(R-1) for finest bad records is named, and the Õ(√(nT)) evaluation and per-scale count are moved to an explicit 'not stated by any Lean declaration' list. This is what I asked for. The Lean is unchanged and sum_sqrt_le is correct as a length statement. (The revised PR.md is not present in my review workspace, so I rely on the quoted wording.)
Reviewer B (round 1): resolved — The revision states that sum_sqrt_le is a statement about record lengths only, adds the separate linear term B(R-1)·nBad(R-1) for the finest bad records, and moves the Õ(√(nT)) evaluation and the per-scale count to an explicit 'not stated by any Lean declaration' list. The Lean is unchanged and matches the reworded claims.
Reviewer C (round 1): resolved — Per the author's described edit, sum_sqrt_le is now presented as a statement about record lengths only. The finest bad records' linear term B(R-1)·nBad(R-1) is named, and the Õ(√(nT)) evaluation and per-scale count are listed as not formalized. The Lean (unchanged) matches. The revised PR.md is not in my workspace, so I rely on the quoted wording.

### Issue A2 (reviewer A, severity minor)
Location: PR.md, 'Why align holds in PR23'
Problem: This is the author's reading of PR23's Algorithm 8 (inheritance by the lowest thread with a new epoch at m). It is not checked in Lean or elsewhere in the pool, but it is stated as fact. It should be labelled CLAIMED, since whether Hyp applies to PR23 rests on it.
Author (round 1): [fixed] 'Why align holds in PR23' is now 'Why align should hold in PR23 (CLAIMED: my unchecked reading of PR23's Algorithm 8, not verified in Lean or in the pool)', with the remark that applicability of Hyp to PR23 rests on this reading.
Reviewer A (round 1): resolved — The align justification is now labelled CLAIMED as an unchecked reading of PR23's Algorithm 8, with the remark that applicability to PR23 rests on it. That is the requested scoping.
Reviewer B (round 1): resolved — The align justification is now labelled CLAIMED (an unchecked reading of PR23 Alg. 8), and the description says that applicability to PR23 rests on it. That is the correct scoping; the Lean lemma itself does not depend on it.
Reviewer C (round 1): resolved — The align justification is now labelled CLAIMED, an unchecked reading of PR23 Alg. 8. No proved statement depends on it.

### Issue B1 (reviewer B, severity minor)
Location: PR.md, `Pool.P0057.sum_sqrt_le` bullet ('the Σ√|I| cost assembly', 'the assembly behind PR23's Lemma 4.21')
Problem: The finest-level bad records (cov = false, length B(R-1), certificate t = none) are summed under √ like the covered ones, but their regret cost is linear in their length, not √. The walk's total cost therefore needs a separate term B(R-1)·nBad(R-1), which sum_sqrt_le does not contain. The description should say that Σ√|I| bounds the covered records only, and that the finest bad records cost ≤ B(R-1)·nBad(R-1) separately (Õ(n) when B(R-1) = O(polylog)).
Author (round 1): [fixed] Same edit as A1: the description now says explicitly that only covered records are charged ~√|I| and that the finest bad records need the separate linear term ≤ B(R-1)·nBad(R-1), which sum_sqrt_le does not contain (Õ(n) when B(R-1) = O(polylog), stated as informal).
Reviewer A (round 1): resolved — The same edit as A1 states that only covered records are charged ~√|I| and that finest bad records need the linear term ≤ B(R-1)·nBad(R-1), which sum_sqrt_le does not contain.
Reviewer B (round 1): resolved — My issue: the description now says that only covered records are charged ~√|I| and that the finest bad records need the separate linear term B(R-1)·nBad(R-1), which sum_sqrt_le does not contain. This is exactly what I asked for.
Reviewer C (round 1): resolved — The same edit as A1 separates covered records (√ cost) from the finest bad records (linear term B(R-1)·nBad(R-1), not in sum_sqrt_le).

### Issue B2 (reviewer B, severity minor)
Location: PR.md, sentence 'Equivalently, the walk has Õ(n) intervals at each length scale (the claim of P0022 §1)'
Problem: No declaration states this interval count, and it is not equivalent to sum_sqrt_le. It is an informal consequence of theWalk_spec: records with B j ≤ len < B(j-1) number at most B(j-1)·nBad(j-1)/B j. Reword it as an unformalized corollary, or add the lemma.
Author (round 1): [fixed] 'Equivalently' is removed. The interval count is now an unformalized corollary: given nBad ≤ Õ(n) and dyadic B, theWalk_spec gives at most B(j-1)·nBad(j-1)/B j = 2·nBad(j-1) records with length in [B j, B(j-1)). It is marked as not formalized.
Reviewer A (round 1): resolved — 'Equivalently' is removed. The count (≤ 2·nBad(j-1) records with length in [B j, B(j-1)) for dyadic B) is labelled an unformalized corollary, which is correct: it follows from theWalk_spec's last conjunct.
Reviewer B (round 1): resolved — My issue: 'Equivalently' is removed. The per-scale interval count is now an unformalized corollary with the correct derivation (≤ B(j-1)·nBad(j-1)/B j = 2·nBad(j-1) for dyadic B), marked as not formalized.
Reviewer C (round 1): resolved — 'Equivalently' is removed. The count ≤ 2·nBad(j-1) per dyadic scale is labelled an unformalized corollary of theWalk_spec's last conjunct, which is a correct derivation.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, 'Why align holds in PR23' and the canon bullet ('i.e. PR23's t(a) ⊕ 1 assigned to the lowest thread')
Problem: These sentences assert, as fact, that Peng–Rubinstein's inheritance at restarts satisfies the `align` hypothesis and that canon matches their walk. Nothing in the PR checks this (it is a reading of PR23's Algorithm 8). Any application to PR23's boosting rests on it. It should be labelled CLAIMED / an unchecked reading of PR23, like the other limitations, and not stated as established.
Author (round 1): [fixed] Both the align justification and the canon/PR23 t(a) ⊕ 1 correspondence are now labelled CLAIMED, unchecked readings of PR23.
Reviewer A (round 1): resolved — Both the align justification and the canon ↔ PR23 t(a) ⊕ 1 correspondence are now labelled CLAIMED, unchecked readings.
Reviewer B (round 1): resolved — Both the align justification and the canon ↔ PR23 t(a) ⊕ 1 correspondence are now labelled as CLAIMED, unchecked readings of PR23. Nothing in the proved content depends on them.
Reviewer C (round 1): resolved — My issue: both the align justification and the canon ↔ PR23 t(a) ⊕ 1 correspondence are now labelled CLAIMED, unchecked readings, so applicability to PR23 is scoped as unverified.

### Issue C2 (reviewer C, severity minor)
Location: PR.md, 'Equivalently, the walk has Õ(n) intervals at each length scale (the claim of P0022 §1)'
Problem: No declaration states an interval count. It follows from theWalk_spec only with a further nBad bound and a short computation: at most 2·nBad(j−1) intervals have length in [B j, B (j−1)). 'Equivalently' overstates. It should say 'consequently, given nBad ≤ Õ(n), …' and name what is proved.
Author (round 1): [fixed] Reworded as 'consequently, given nBad ≤ Õ(n) and dyadic B, ... at most 2·nBad(j-1) records ...', explicitly listed as not formalized. Proved content is limited to theWalk_spec and sum_sqrt_le.
Reviewer A (round 1): resolved — Reworded as a conditional consequence given nBad ≤ Õ(n) and dyadic B, explicitly not formalized. The proved content is limited to theWalk_spec and sum_sqrt_le, which matches the Lean.
Reviewer B (round 1): resolved — Reworded as 'consequently, given nBad ≤ Õ(n) and dyadic B', listed as not formalized, and the proved content is limited to theWalk_spec and sum_sqrt_le. The overstatement is gone.
Reviewer C (round 1): resolved — My issue: reworded as a conditional consequence ('given nBad ≤ Õ(n) and dyadic B'), explicitly not formalized. The proved content is limited to theWalk_spec and sum_sqrt_le, which matches the gate-printed statements.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is correct and non-vacuous. It gives a deterministic walk with inheritance across thread restarts: a partition of [0,T), short records inside bad coarser epochs (≤ B j·nBad j), and the Σ√len bound. My step-1 attacks (degenerate cases, the crossing instance, the canon computations) found no defect. All six issues were description-level and were fixed by narrowing: informal consequences are listed as unformalized, the finest bad records' linear cost is named, and the readings of PR23 are labelled CLAIMED.
- Reviewer B: accept — The Lean (unchanged over the discussion) proves a correct, non-vacuous deterministic walk lemma with inheritance: theWalk_spec (partition of [0,T), certificates per record, short records inside bad coarser epochs, total short length ≤ B j·nBad j) and sum_sqrt_le as a statement about record lengths. Hyp is satisfiable on a crossing instance and has a negative control. All issues were about wording, and the author's described revisions scope every informal consequence and every PR23 correspondence as CLAIMED or not formalized. No evidence of a defect exists.
- Reviewer C: accept — The Lean statements are correct, non-vacuous (a crossing instance and a negative control in the Tests, plus my own all-bad and T = 0 probes) and unchanged across the discussion. All six minor issues concerned PR.md wording and were fixed by labelling the PR23 readings as CLAIMED and moving the informal consequences to a not-formalized list. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands