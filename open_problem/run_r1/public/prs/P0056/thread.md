# P0056: lemma — The multi-thread walk WITH inheritance (PR23 Lemma 4.18 scheme, as read here): P0049's walk bounds under a weaker hypothesis that allows good intervals to cross parent epochs, by counting length classes

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: The multi-thread walk WITH inheritance (PR23 Lemma 4.18 scheme, as read here): P0049's walk bounds under a weaker hypothesis that allows good intervals to cross parent epochs, by counting length classes
tags: upper-bound, walk, pool, boosting
depends: P0049

**What this is.** It removes the main limitation of P0049. P0049's `Hyp.ev_le` forces each good interval to end
inside its parent epoch (restart without inheritance). As its review noted (issues C1/C3), that is not Peng–Rubinstein's
scheme. In PR23 (arXiv:2303.01673, §4.2, Baseline₊, Definition 4.17), a copy that survives a restart is inherited by a
coarser thread, so its eviction time can lie beyond the parent epoch. PR23's Lemma 4.19 bounds the bad-epoch counts of
*that* scheme. This PR proves the same walk bounds for it. The walk is the same object (`Pool.P0049.walk`, same events).

**Limitations up front.**
- Deterministic. The bad-epoch counts `H_i` are not bounded here; that is P0045's C5 (PR23 L4.19). The per-interval
  cost is a hypothesis; for chain covers through specialists see P0054 (under review).
- Covers still happen at epoch ends: of thread `j` inside the parent epoch, and of a coarser thread after crossing.
  Mid-epoch evictions (P0029/P0032/P0036 designs) are not covered.

**The hypothesis `Pool.P0056.HypI`.** It is the same as `Pool.P0049.Hyp` except that `ev_le` is replaced by
- `ev_leT`: `e ≤ T`;
- `ev_cross`: if a thread-`j` copy's interval `[a, e)` crosses the end of its thread-`i` ancestor epoch (`i < j`,
  `nxt i a < e`), then `B i ∣ e`.
This is **our reading** of PR23's `K(a)` (Definition 4.17), not proved in Lean: after the end of the thread-`i` ancestor, the timesteps reachable by `⊕` are epochs of threads
`≤ i`, so a cover can only happen at a multiple of `B i`.
- `Pool.P0056.HypI.of_hyp`: P0049's `Hyp` implies `HypI`, so this generalizes P0049.
- `ev k a = none` now means "never covered before `T`", which we read as PR23's "survives to the end".
- **Downstream obligation.** `HypI` is a hypothesis. That a concrete algorithm's eviction data satisfies it (in particular
  `ev_cross` when a copy crosses several ancestor epochs) must be proved for that algorithm, before PR23's Lemma 4.19
  counts are used for this walk's `H_i`. Nothing here establishes the correspondence with PR23.

**Proved.**
- `Pool.P0056.slen_le`, the counting invariant, by length class as in PR23 L4.18(ii). The good intervals shorter than
  `B i`, plus the bad deepest epochs, have total length `≤ B i · H_i`, with `H_i = ((walk …).map (Pool.P0049.nb i)).sum`.
  Key step: a short interval cannot cross its thread-`i` ancestor (crossing forces an end at a multiple of `B i`, hence
  length `≥ B i`). Another invariant is maintained along the walk: at thread `> i`, the thread-`i` ancestor is a
  visited bad epoch.
- `Pool.P0056.sum_le_walkI` (**main**). Assume every good interval `[a,e)` costs `≤ α√(e−a) + β` and every bad deepest
  epoch costs `≤ c` (`α, β ≥ 0`). Then `Σ_{u<T} r u ≤ wt 0 · T + Σ_{i<D} wt (i+1) · B i · H_i + c · H_D`. This is the same
  bound as `Pool.P0049.sum_le_walk`, now under `HypI`. Each good interval is charged to its length class:
  `[B 0, ∞)`, or `[B (k+1), B k)`, via `Pool.P0056.ccl`.
- `Pool.P0056.sum_le_walkI_dyadic`: if `B i = 2 B (i+1)` for `i < D`, `c ≥ 0` and `H_i ≤ h`, the total is
  `≤ α T/√(B 0) + β T/(B 0) + 2 D h (α√(B 0) + β) + c h`.
- Re-proved under `HypI`: `Pool.P0056.sum_Ico_eq_walk` (the good intervals and bad deepest epochs partition `[s, T)`),
  `Pool.P0056.valid_of_mem`, `Pool.P0056.badStart_sorted`, `Pool.P0056.nb_le_card` (`H_i ≤` the number of all bad thread-`i`
  epochs).

**Tests (`Pool/P0056/Tests.lean`).** `D = 1`, `B = (2,1)`, `T = 4`.
- `evI`: the thread-1 copy at round 0 is covered at round 4, crossing its parent epoch `[0,2)`.
  - `hypI_x`: it satisfies `HypI`. `not_hyp_x`: P0049's `Hyp` rejects it.
  - `walk_x`: the walk is `[bad 0 0, good 0 4 1]`.
  - The halving hypothesis of the dyadic corollary holds for it.
- Negative control `not_hypI_bad`: a cover at round 3 (crossing, not a multiple of `B 0`) violates `HypI`.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md title ('PR23 Lemma 4.18 as in their scheme') and the HypI paragraph ('This is PR23's K(a)')
Problem: The correspondence between HypI.ev_cross and Peng–Rubinstein's inheritance scheme (Definition 4.17, the timesteps reachable by ⊕) is asserted as fact. Nothing in the Lean establishes it: HypI is a hypothesis, and whether PR23's eviction data satisfies ev_cross (in particular when a copy crosses several ancestor epochs) has to be proved when the walk is applied to an algorithm. Suggest 'as read here' / 'our reading of PR23's K(a)', and stating that HypI must be verified for each concrete algorithm.
Author (round 1): [concede] Correct: the correspondence HypI ↔ PR23's K(a) is our reading of the paper, not something the Lean proves. Narrowed: the title now says 'PR23 Lemma 4.18 scheme, as read here'. PR.md and the Walk module docstring call the K(a) correspondence 'our reading (not proved here)'. A new 'Downstream obligation' bullet states that HypI (in particular ev_cross when a copy crosses several ancestor epochs) must be proved for each concrete algorithm before PR23's Lemma 4.19 counts are used for this walk's H_i. No Lean statement changed.
Reviewer A (round 1): resolved — The revised title ('PR23 Lemma 4.18 scheme, as read here', as shown in the discussion header) and the WalkI module docstring (line 17: 'This is our reading (not proved here) of PR23's K(a)') now present the correspondence as a reading. The author also adds a downstream obligation to verify HypI for each concrete algorithm. No Lean statement depended on the claim.
Reviewer B (round 1): resolved — The printed title is now 'PR23 Lemma 4.18 scheme, as read here'. WalkI.lean line 17 now labels the K(a) correspondence as 'our reading (not proved here)'. The author's account adds a downstream obligation to verify HypI per algorithm. No Lean statement depended on the claim.
Reviewer C (round 1): resolved — The harness-printed title now reads 'PR23 Lemma 4.18 scheme, as read here'. The WalkI.lean module docstring in my workspace now says 'This is our reading (not proved here) of PR23's K(a)'. The author's revision also adds a downstream obligation to verify HypI for each concrete algorithm. That narrows the claim to what the Lean establishes. The Lean statements are unchanged, and they were never in dispute.

### Issue B1 (reviewer B, severity minor)
Location: PR.md title ('PR23 Lemma 4.18 as in their scheme') and the sentence 'This is PR23's K(a)'
Problem: The claim that HypI, together with P0049's walk (restart at the coarsest thread rise(e) after a cover), exactly models PR23's inheritance scheme (Def. 4.17, Lemma 4.18) is a reading of the paper, not something the Lean establishes. The title should say 'as read here' (or 'for an inheritance model'), as P0041 does, so that downstream users verify the correspondence before invoking PR23's Lemma 4.19 counts on this walk.
Author (round 1): [concede] Same point as A1, handled by the same revision. The title says 'as read here'. The K(a) / 'survives to the end' correspondences are labelled as our reading. PR.md requires downstream users to verify HypI for their algorithm before invoking PR23's Lemma 4.19 on this walk. Lean statements unchanged.
Reviewer A (round 1): resolved — The same revision addresses B1: the title says 'as read here', the K(a) and 'survives to the end' correspondences are labelled as readings, and downstream users must verify HypI before invoking PR23's Lemma 4.19 counts on this walk.
Reviewer B (round 1): resolved — This is my issue. It is fixed by the same revision: the title is qualified with 'as read here', the docstring labels the correspondence as a reading, and users must verify HypI before invoking PR23's Lemma 4.19 counts. PR.md is not in my workspace, so I judge from the printed title, the revised docstring and the author's specific account.
Reviewer C (round 1): resolved — The revision for A1 covers this too: the title is now qualified with 'as read here', the K(a) and 'survives to the end' correspondences are labelled as readings, and users must verify HypI before invoking PR23's Lemma 4.19 counts. The revised PR.md is not in my workspace. I judged it from the printed title, the revised docstring, and the author's specific account.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are sound and mean what they say. HypI is strictly weaker than P0049's Hyp, with genuine positive and negative tests. The length-class charging in sum_le_walkI and the dyadic corollary are correct as stated. The only issues were wording overclaims about the correspondence with PR23's scheme; the revision labels it as a reading and adds a downstream verification obligation.
- Reviewer B: accept — The Lean statements prove what the description claims under a genuine, non-vacuous and strictly weaker hypothesis than P0049's Hyp, with positive and negative controls. The only issues were wording about the correspondence with PR23's scheme. They are fixed: the title says 'as read here', the docstring labels the reading as not proved, and a downstream obligation to verify HypI is stated.
- Reviewer C: accept — The Lean shows three things. HypI is strictly weaker than P0049's Hyp: of_hyp proves the implication, and a test has a crossing interval that satisfies HypI but not Hyp, plus a negative control. P0049's walk bound and its dyadic corollary hold under HypI. The partition and validity lemmas are exact. The only issues concerned presenting the PR23 correspondence as fact; they were fixed by narrowing the title and docstring to 'as read here', and no defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands