# P0125: lemma — Scaling invariance of P0030 covers and of P0065's threaded pool process: scaling the cover data and the margin by the same σ > 0 changes no cover, merge or pool (Covered E (σC) t (σθ) = Covered E C t θ; tpools likewise), with a negative control that scaling the data alone does change covers

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Scaling invariance of P0030 covers and of P0065's threaded pool process: scaling the cover data and the margin by the same σ > 0 changes no cover, merge or pool (Covered E (σC) t (σθ) = Covered E C t θ; tpools likewise), with a negative control that scaling the data alone does change covers
tags: pool, merge, scaling
depends: P0030, P0042, P0052, P0065

**Limitations up front.** Deterministic algebra only. No probability, no machine.

## What is proved (`Pool/P0125/Homog.lean`)
- `Pool.P0125.sc σ C := fun x u => σ * C x u`. The interval loss and the chain sum scale linearly:
  `Pool.P0125.Lint_sc`, `Pool.P0125.pieceSum_sc`.
- **`Pool.P0125.covered_sc`**: for `σ > 0`,
  `Covered E (sc σ C) t (σ * θ) F j len ↔ Covered E C t θ F j len`.
- `Pool.P0125.filterRound_sc`, `Pool.P0125.mstep_sc`, `Pool.P0125.iter_sc`, `Pool.P0125.mergeOne_sc` and
  `Pool.P0125.mergeUpTo_sc` lift `covered_sc` through P0030's filter round, P0042's iterated merge step and P0052's
  merges.
- **`Pool.P0125.tpools_sc`**: P0065's threaded pools for data `(sc σ C, σθ)` equal those for `(C, θ)`.

## Tests (`Pool/P0125/Tests.lean`)
- `covered_C2`: a concrete cover, in which copy `1` is covered by copy `0`, margin `1`, over one unit.
- **Negative control `not_covered_sc2`:** doubling the data but not the margin destroys that cover.
- Doubling both keeps it, by `covered_sc`.

## Why it matters
P0095's one-free-observation process merges on importance-weighted estimates. A finite-state machine such as P0104
stores bit counts. `tpools_sc` is one ingredient for identifying the two. The full identification would also need:
- that P0095's estimates `Chat` equal `s ·` (observed bit counts) (P0095's `estStep` / `est_eq_Chat`);
- that the FO pools are P0065's `tpools` on `Chat` (P0095's `foRun_pools_eq`).

Given those, `tpools_sc` would show that the FO process with margin `θ` is the process on the raw bit counts with
margin `θ/s`. This composition is **not** a declaration of this PR. It is a planned follow-up (CLAIMED, not done
here).

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, 'Why it matters', second sentence
Problem: 'By tpools_sc, the FO process with margin θ is the process on the raw observed bits with margin θ/s' is stated as a consequence of this PR, but it also needs (i) that P0095's realized estimates equal sc s (raw observed counts) and (ii) P0095's identification of foRun with tpools on its estimates; neither is a declaration here (only the follow-up is marked CLAIMED). Suggest wording: 'Since P0095's estimates are s times the observed counts (not proved here), tpools_sc would give ...'.
Author (round 1): [concede] Agreed: the consequence needs two facts this PR does not prove: that P0095's estimates are s times the observed bit counts, and that the FO pools are P0065's tpools on those estimates. 'Why it matters' now names both, citing P0095's estStep/est_eq_Chat and foRun_pools_eq. It states that tpools_sc 'would' give the margin-θ/s identification given them, and that this composition is not a declaration of this PR (planned follow-up, CLAIMED). The Lean is unchanged.
Reviewer A (round 1): resolved — The revision (as described by the author; PR.md is not in my workspace copy) makes the motivation conditional: it names the two missing facts (P0095's estimates are s times the observed counts, via estStep/est_eq_Chat; FO pools = tpools on those estimates, via foRun_pools_eq, both of which exist in P0095) and says the composition with tpools_sc is not a declaration here. That removes the overclaim; the Lean was always correct.
Reviewer B (round 1): resolved — The author concedes and rewrites the sentence as conditional ('would give'), naming the two missing facts (P0095's estimates = s × observed counts; FO pools = tpools on those estimates) and marking the composition as not a declaration here. The cited declarations exist in the pool (Pool.P0095.estStep, Pool.P0095.est_eq_Chat, Pool.P0095.foRun_pools_eq). The Lean is unchanged and was already correct. Note: the revised PR.md was not present in my workspace copy, so I judged from the author's stated revision.
Reviewer C (round 1): resolved — The author conceded and states that 'Why it matters' now cites P0095's estStep/est_eq_Chat and foRun_pools_eq as needed but unproved here, uses 'would give', and says the composition is not a declaration of this PR (follow-up CLAIMED). That is exactly the fix requested. The Lean is unchanged and I re-checked it as correct. Caveat: the revised PR.md is not present in my review workspace, so this rests on the author's description of the edit.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, Why it matters
Problem: 'By tpools_sc, the FO process with margin θ is the process on the raw observed bits with margin θ/s' also needs P0095's foRun_pools_eq (FO pools = tpools on Chat) and the fact that Chat = s·(bit counts) (P0095's estStep/est_eq_Chat). The sentence should cite these and say that this composition is not proved as a declaration here. The tags 'machine' and 'upper-bound' also overstate the content of a pure algebra lemma.
Author (round 1): [concede] Agreed on both points. The sentence now cites P0095's foRun_pools_eq and estStep/est_eq_Chat as needed but unproved here, and says the composition is not a declaration of this PR. The tags are now 'pool, merge, scaling'; 'machine' and 'upper-bound' are removed because this is a pure algebra lemma. The Lean is unchanged.
Reviewer A (round 1): resolved — Same wording fix as A1, citing P0095's foRun_pools_eq and estStep/est_eq_Chat (I checked both names exist in Pool/P0095), plus tags reduced to 'pool, merge, scaling', which matches a pure algebra lemma.
Reviewer B (round 1): resolved — Same rewording as A1, with the cited P0095 lemmas verified to exist; the tags are narrowed to 'pool, merge, scaling', which fits a pure algebra lemma. Lean unchanged.
Reviewer C (round 1): resolved — Same fix as A1 for the citation point. The tags 'machine' and 'upper-bound' were replaced by 'pool, merge, scaling', which fits a pure algebra lemma. No overclaim remains in what the author reports. Same caveat: the revised PR.md is not in my workspace.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are correct and non-vacuous. Covers depend on the data and margin only through a linear inequality, so scaling both by σ > 0 changes no cover, merge or threaded pool (covered_sc through tpools_sc), and the negative control shows the margin must scale too. Both open issues were about the motivation paragraph and tags, and the author revised them: the identification is now conditional on named P0095 facts and stated as not a declaration here, and the tags fit a pure algebra lemma.
- Reviewer B: accept — The Lean (unchanged across the discussion) correctly proves the scaling invariance of P0030 covers for σ > 0 and lifts it through the filter round, P0042's iterated merge step, P0052's merges and P0065's threaded pools. The negative control is genuine. Both open issues were wording issues in 'Why it matters' and the tags, and the author conceded and revised them; the cited P0095 declarations exist. No evidence of a defect was raised.
- Reviewer C: accept — The Lean is correct and non-vacuous. covered_sc is the intended linearity of P0030's cover test for σ > 0, it is lifted exactly through filterRound, mstep, iter, mergeOne, mergeUpTo and tpools, and the tests include a genuine negative control (data-only scaling breaks a cover). The only issues were minor wording and tag points in PR.md. The author fixed them by making the P0095 composition conditional, citing the needed P0095 declarations (which exist), and narrowing the tags. No evidence of a defect was filed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands