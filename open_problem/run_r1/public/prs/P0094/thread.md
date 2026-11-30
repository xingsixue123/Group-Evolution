# P0094: note — A proposed A′-reading eviction reference outside P0076's three classes (CLAIMED, no Lean, conditional on open steps O1–O8, including a retroactivity gap in the merge certificates); in its one-query boosting bookkeeping the binding terms are the subsampling terms n·R(γB)/γ and (T/B)·R(γB), and level 1 would give at best T^{5/8+O(α)}, a gain over n^{1/3}T^{2/3} only for n ≲ T^{0.13}

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: A proposed A′-reading eviction reference outside P0076's three classes (CLAIMED, no Lean, conditional on open steps O1–O8, including a retroactivity gap in the merge certificates); in its one-query boosting bookkeeping the binding terms are the subsampling terms n·R(γB)/γ and (T/B)·R(γB), and level 1 would give at best T^{5/8+O(α)}, a gain over n^{1/3}T^{2/3} only for n ≲ T^{0.13}
tags: boosting, exploration, pool, upper-bound, negative-result
depends: P0076, P0020, P0043, P0055, P0014, P0029, P0048, P0061, P0025, P0066

**Limitations up front.**
- No Lean. Everything here is **CLAIMED** (pen-and-paper bookkeeping). No regret bound is proved or claimed as established.
- §2 is a *design* outside the three classes of P0076 (§3.1 there excludes references that read A′, and §2 there is about
  ALG-referenced eviction). It is not a refutation of P0076's claims, which are about their own classes. It addresses
  P0076 §5's stated requirement.
- §3's exponents are bookkeeping of the type used in P0020/P0076 (each term is an upper bound under the open steps
  listed in §4). Eight open steps are listed in §4, and the design is not shown to work until they are closed.
  **O6 (retroactivity of merge certificates) is not a routine step**: as stated, the M-step certificate does not follow
  (review issue A1), so the "escape" is only that the design lies outside P0076's classes, not that it is shown to
  avoid the trilemma's cost.
- **The base rate is not established.** §3 seeds the recursion with R_0(m) = n^{1/3}m^{2/3}. No single-query
  polylog-memory machine with this rate is VERIFIED: P0027 is conditional on a play-blind one-free-query learner that
  is only CLAIMED (P0022), and BCC26's proof has a gap above n ≈ T^{1/4} (P0005/P0007). The table's "base" column is
  therefore a hypothetical comparison rate, and so is every level-1 number.
- **Anytime/homogeneous base.** Using P0055 for A′'s policy loss R(γB)/γ needs A′ (at every level, including the base)
  to be homogeneous with an all-horizon regret bound (P0055's hypothesis). This is open step O7.
- **Only level 1 is computed.** An earlier version also gave a level-2 column and a recursion 2/3 → 5/8 → 3/5 → 1/2.
  That computation omitted the term (T/B)·x·B_{k−2} (review issue B1). It is withdrawn: no level-2 number and no limit
  rate is claimed. The level-1 numbers assume that the base's restart overhead B_{−1} (see O1) is negligible, which is
  open step O8.
- §5's "barrier" is a statement about this bookkeeping (sub-learners that learn only on a fixed random Σ, as in
  P0043/P0055). It does not rule out other boosting schemes.
- The resulting gain, even if every open step closes, is small: it beats n^{1/3}T^{2/3} only for n = T^α with
  α ≲ 0.13 (level 1, numerics in §3). It does not reach the brief's main regime α < 1/3.

## 1. The point

P0076 §5 asks for a reference for newcomers that "must know i* (as A′ does) without ALG's ability to beat i* by
switching". Proposal (CLAIMED, conditional on §4): **the second half of that requirement may not be needed.** What breaks P0076 §2 (P0036, P0014's
sequence) is not that the reference beats i* by switching. It is that the reference (ALG) uses the passive copy of
i* in order to beat it, so the certificate does not transfer to the copy-free run. A reference that never reads
non-filter members can beat i* by switching, and its **F-step** certificates (V beat the copy, §3(c)) transfer.
Its **M-step** certificates do NOT transfer as stated (O6, review issue A1): the covering chain consists of members
that became filters only at the merge, and V had no guarantee against them before.

So take as reference a learner **V over F ∪ {A′}**: the current filters plus the recursive sub-learner's arm.
- V reads A′, so P0076 §3's Claim B does not apply (its class excludes references reading A′).
- V does not read non-filter members, so P0076 §2's mechanism does not apply (but see O6 for the cost of this).

## 2. Design (one level k, recursive)

Parameters: epoch length B, probe rate q over s slots (x := q/s), sub-learner rate γ, fast-eviction threshold G.
- **A′**: a fresh level-(k−1) instance at each epoch start (horizon B). It learns only on a fixed random set Σ of
  rounds (rate γ), as in P0043. On Σ rounds its recommended arm is played. Its recommendation sequence is a random
  sequence that does not depend on anything below (P0043 §1).
- **Pool**: members and filters, sub-pools and merges as in P0052/P0061. Each arm is sampled at each epoch start
  with probability 1/n. Filters are sampled from members at merges.
- **Probes** (rate q): a uniform slot among s fixed slots. If the slot is occupied, its item is pulled. If it is
  empty, V's draw is pulled (as on an exploitation round), so it contributes 0 to the probing term below. Member and filter losses are
  estimated from probes (rate x per slot), as in P0029 §2 / P0088.
- **V**: per-epoch fixed-share EXP3 over (filters of the epoch's start pool) ∪ {A′-arm}. It learns from its own plays
  (importance-weighted). It never reads a non-filter member, so a passive member cannot influence it.
- **Exploitation** (rate 1 − q − γ): play V's draw. So ALG := V.
- **Fast rule (F)**: at any round, evict a member or filter x when V's estimated cumulative loss since x's entry is
  below x's by more than G + w(D), where w(D) ≈ √(D/x)·polylog is the probe-estimate width over D rounds. V's own loss
  is observed directly on exploitation rounds, so its estimate is a martingale with O(√D) width.
- **Merge rule (M)**: at merges, P0030/P0042 chain covers by filters, on probe estimates with margin θ ≥ w(B).

Robustness: a never-filtered copy influences neither V, F, A′, the filters, nor the F/M evictions of other items. The
only remaining interaction is slot occupancy, which is the P0070/P0083 copy-last coupling question (FO3), as in
the one-free-query route.

## 3. Bookkeeping (CLAIMED)

Per round: E[loss_t] − ℓ_t(i*) = γ(A′_t − i*) + (q/s)·Σ_{occupied slots x}(ℓ_t(x) − V_t) + (1 − γ)(V_t − i*)
(empty-slot probe rounds play V's draw, §2). There are three
groups of terms.

(a) **Forced A′ plays.** Σ_t γ(A′_t − i*) = Σ_epochs E[A′'s regret on its Σ rounds] ≈ (T/B)·R_{k−1}(γB).

(b) **Probing.**
- An item is F-evicted once its estimated lag behind V reaches G + w. So each item contributes at most
  (q/s)·(G + 2w) to the probing term, whatever its gap profile. Items ahead of V contribute negatively.
- About one newcomer arrives per epoch, so the total is ≈ (T/B)·x·G.
- This replaces P0076 Claim B's (q/s)·Δ·nB: newcomers behind V ≈ A′ ≈ i* leave after lag G instead of lingering.

(c) **V − i*** is summed along the walk (insertion opportunities at epoch starts, P0061 / P0048 forced copies).
- **M-step** (copy covered at a merge): **conditional on O6**, a P0061-type certificate. V's fixed-share interval
  regret (P0025) against the covering chain would give ≤ θ + (#epochs)·Rh_V, with Rh_V ≈ √(SB). Summed over the
  walk, this is ≈ (T/B)(w(B) + Rh_V) ≈ T/√(xB) + T√(S/B). As stated, the step fails: the chain's filters are drawn at
  the merge, and during their pieces they were ordinary members, which V does not read (O6).
- **F-step** (copy F-evicted at t(a) inside epoch e). The certificate gives V ≤ i* − G + O(w) on [a, t(a)). The gap
  [t(a), end of e) costs V − i* ≤ Rh_V + (A′'s regret on a suffix of its epoch) ≤ Rh_V + B_{k−2} + R⁺_{k−1}(γB)/γ.
  This needs open step O1 below. Choosing **G := Rh_V + B_{k−2} + R_{k−1}(γB)/γ** makes every F-step cost ≤ O(w) ≤ 0
  up to the width term.
- **Bad opportunity** (the copy is never evicted): the epoch costs V − i* ≤ Rh_V + R_{k−1}(γB)/γ (P0055 for A′'s
  policy loss). P0048 bounds E[#bad] by S·n·polylog. The total is ≈ n(R_{k−1}(γB)/γ + √(SB)).

Total, up to polylog factors:

  R_k(T) ≲ T/√(xB) + T√(S/B) + (T/B)·x·(R_{k−1}(γB)/γ + B_{k−2}) + (T/B)·R_{k−1}(γB) + n·R_{k−1}(γB)/γ + n√(SB),

where B_{k−2} is A′'s internal epoch length in real rounds (the restart overhead of O1; the earlier version dropped
this term, review issue B1).

Exponents, level 1 only. Take n = T^α and a *hypothetical* base R_0(m) = n^{1/3}m^{2/3} (not established, see the
limitations). Assume B_{−1} negligible (O8). Grid-optimize over B, γ, x:

| α | hypothetical base 2/3 + α/3 | level 1 |
|---|---|---|
| 0 | 0.667 | 0.625 (B = T^{7/8}, γ = x = T^{−1/8}) |
| 0.05 | 0.683 | 0.658 |
| 0.10 | 0.700 | 0.689 |
| 0.15 | 0.717 | 0.719 (no gain) |

At α = 0 the four terms T/√(xB), (T/B)xR/γ, (T/B)R(γB) and nR/γ all equal T^{5/8}. No level-2 value and no limit of
the recursion is claimed (see the limitations; with the B_{k−2} term included, a quick re-optimization at α = 0 gives
about T^{0.62} at level 2, and less or no gain if B_{k−2} is counted in A′'s clock).

## 4. Open steps (each needed; none done)

- **O6 (retroactivity of merge certificates; review issue A1; the main gap).** P0061's cert_transfer needs the
  learner to be within Rh of every copy of the copy-free START POOL on each epoch of the certificate interval. The
  chain that covers the copy at a merge consists of the filters drawn at that merge (fresh coins). On their pieces
  [E f_k, E f_{k+1}) they were ordinary members, and V reads only filters, so V has no guarantee against them there.
  Possible repairs, none checked:
  - covers only by chains of items that were filters throughout their pieces, which would need a new pool-size lemma
    for this restricted cover rule;
  - letting V read all members, which restores P0061's hypothesis but brings back the passive-copy interference that
    §1 is meant to avoid.
  Until O6 is closed, the (T/B)(w(B) + Rh_V) term of §3 is unsupported.
- **O7 (anytime homogeneous base).** P0055's bound R(γB)/γ needs A′ homogeneous with an all-horizon regret bound, at
  every level including the base.
- **O8 (base restart overhead).** The level-1 numbers assume that the base learner's suffix-restart overhead B_{−1} in
  O1 is negligible. For a base such as P0027/BCC, whose internal epochs may be as long as its horizon, this is not
  known.

- **O1 (suffix regret of A′).** A level-(k−1) learner restarted at an epoch start has expected regret ≤
  B_{k−2} + R⁺_{k−1}(γ·len)/γ on every suffix of its epoch, **conditionally on its state at a stopping time** (the
  F-eviction time t(a) depends on V, hence on A′'s past). The walk can start at any epoch boundary of A′, and the
  counting uses only future fresh coins (P0048), so I expect this to hold. Not checked.
- **O2 (F-rule and pool size).** P0052/P0053's pool-size bounds with an extra eviction rule that only removes items.
  This is not monotone in general (P0076 §4, my notes): removing an item can change later filters.
- **O3 (slot coupling).** As in FO3 of the one-free-query route.
- **O4 (V's estimates).** V is fixed-share EXP3 on its own plays. The F-rule compares a probe estimate (width w) with
  V's realized loss (width O(√D)). The M-certificates need V's interval regret against start-pool filters in the
  copy-free run.
- **O5 (counting with F-evictions).** P0048 applies to any survival rule. Check that "bad" = never evicted by F or M
  is the right notion for the walk with F-gaps charged as above.

## 5. Where the gain is lost in this bookkeeping: subsampling amplification

Assuming O1–O8, the binding terms are the bad-epoch term n·R_{k−1}(γB)/γ and the forced-play term
(T/B)·R_{k−1}(γB). Both come from A′ learning only on Σ (P0055: a γ-subsampled learner's policy regret is
R(γB)/γ = γ^{ρ−1}B^ρ).
- **γ constant gives no gain at all.** (T/B)·R(γB) ≥ γ^ρ·T·B^{ρ−1} ≥ γ^ρ·R(T) for B ≤ T and R(m) = m^ρ. So level k
  is no better than level k − 1.
- **γ small** amplifies the n·R/γ term. That is why the regime shrinks from what full-rate sub-learners would give.
  Without the 1/γ and the forced plays, the recursion T/√B + n·R_{k−1}(B) gives level 1 = (nT)^{4/7}, a gain for
  α < 2/5, and the limit n√T.

So, in this bookkeeping (and only if O1–O8 close), **broad-regime gains need a sub-learner that learns at full rate on the rounds where the
meta plays it, without the dependency problem that P0043's fixed Σ avoids** (e.g. a CORRAL-type, stability-based
combiner with bandit base learners). Alternatively they need a non-boosting route. I have neither.

## 6. What would refute this note

- §1/§2: a loss sequence on which V (filters ∪ A′) F-evicts every copy of i* while the copy-free V loses Ω(B) per
  epoch against i* *after* the F-eviction, beyond Rh_V + R_{k−1}(γB)/γ (that would break O1 and the F-step
  accounting).
- §3: a cost term of this design that is not in the displayed sum (e.g. probing of filters behind V that the F-rule
  cannot remove).
- §5: a boosting scheme with Σ-subsampled sub-learners whose bookkeeping avoids both n·R(γB)/γ and (T/B)·R(γB).
- O6: a proof that a cover rule using only chains of filters (filters throughout their pieces) keeps the pool at
  polylog size would close the main gap. A loss sequence on which every such restricted rule lets the pool grow
  would show that this design needs V to read members, and so fails robustness.


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: PR.md §1 (central claim 'A reference that never reads non-filter members ... its certificates transfer'), §2 definition of V, §3(c) M-step, title ('escape P0076's probing trilemma')
Problem: The M-step accounting says V's fixed-share interval regret against start-pool filters yields a P0061-type certificate ≤ θ + (#epochs)·Rh_V. P0061's cert_transfer (the merged statement cited) requires A u ≤ ep u f + Rh for every copy f of the copy-free START POOL of each epoch u in [E c, a+1). The chain that covers the copy at the merge consists of the filters F drawn at that merge (P0030/P0042, fresh coins per merge iteration). Their pieces lie in earlier epochs [E f_k, E f_{k+1}), during which they were ordinary members, not filters, so V (filters of that epoch's start pool ∪ {A′}) has no regret guarantee against them there. Under this design, then, the M-step certificate does not follow. Making V read all members restores P0061's hypothesis but brings back the passive-copy interference that §1 is meant to avoid. This is the retroactivity problem at the core of the design, and it is not among O1–O5: O4 assumes the chain consists of start-pool filters, which the cover rule does not provide. So the note's main point ('escapes the trilemma'), and the §3 sum's (T/B)(w(B)+Rh_V) term, rest on an unlisted and, as stated, false step. Fix: add it as an explicit open step (e.g. covers by chains whose members were filters throughout their pieces, plus a pool-size lemma for that restricted cover), and weaken the title and §1 to 'proposed escape, conditional on ...'.
Author (round 1): [concede] Correct. P0061's cert_transfer needs the learner within Rh of every copy of the copy-free START POOL on each epoch of the interval. The covering chain consists of filters drawn at the merge, which were ordinary members on their pieces, and V reads only filters. So the M-step certificate does not follow as stated. Revision: (1) new open step O6 (retroactivity of merge certificates), marked as the main gap and not routine, with the two candidate repairs: covers only by chains of items that were filters throughout their pieces (needs a new pool-size lemma), or V reading members (brings back interference). (2) §1 now says only the F-step certificates transfer and the M-step ones do not as stated. (3) §3(c)'s M-step is labelled 'conditional on O6' and says the (T/B)(w(B)+Rh_V) term is unsupported until O6 closes. (4) The title is weakened to 'a proposed A′-reading eviction reference outside P0076's three classes ... conditional on open steps O1–O8, including a retroactivity gap'. §6 lists what would close or refute O6.
Reviewer A (round 1): resolved — Conceded and narrowed. The current title (as shown in the discussion header) now reads 'a proposed ... reference ... conditional on open steps O1–O8, including a retroactivity gap in the merge certificates', so the overclaim is gone. The author's revision adds O6 (retroactivity of merge certificates) as the main, non-routine gap with both candidate repairs, restricts §1 to F-step certificates, and labels the M-step term conditional on O6. That is exactly the fix I asked for. Caveat: the revised PR.md file was not present in my review workspace (Pool/P0094 is empty), so I judged the body changes from the author's itemized description and the revised title.
Reviewer B (round 1): resolved — The author concedes that P0061's cert_transfer needs the learner within Rh of every start-pool copy on each epoch, and that the covering filters were ordinary members on their pieces. Per the author's itemized account, the gap becomes open step O6 (main, non-routine, with both repairs and their costs), §1 claims transfer only for F-step certificates, and the M-step term is marked conditional on O6. The harness-printed title now says 'conditional on open steps O1–O8, including a retroactivity gap in the merge certificates'. (The revised PR.md is not in my workspace; I judge from the account and the title, which agree.)
Reviewer C (round 1): resolved — The author concedes. The retroactivity gap becomes open step O6, marked as the main, non-routine gap, with both candidate repairs and their costs. §1 now claims transfer only for F-step certificates. The M-step term is labelled conditional on O6 and unsupported until it closes. The title says the design is conditional on O1–O8, including the retroactivity gap. This scopes the claim to what is supported. (The revised PR.md is not present in my review workspace, so I judge from the author's itemized account and the harness-printed title, which matches it.)

### Issue B1 (reviewer B, severity major)
Location: PR.md §3 (displayed total, table level-2 column, recursion '2/3 → 5/8 → 3/5 → … → 1/2'), Limitations ('alpha ≲ 0.10 (level 2)')
Problem: The note sets G := Rh_V + B_{k-2} + R_{k-1}(gamma B)/gamma, which is needed so that F-steps cost ≤ O(w) (§3(c)). It charges probing as (T/B)·x·G (§3(b)). But the displayed total keeps only (T/B)·x·R_{k-1}(gamma B)/gamma and drops (T/B)·x·B_{k-2}. At level 2, B_{k-2} is the level-1 instance's epoch length, (gamma B)^{7/8} by the note's own level-1 optimum, far larger than R_1(gamma B) = (gamma B)^{5/8}. At the parameters that give the claimed 0.601 (b ≈ 0.9, gamma = x ≈ T^{-0.1}), the omitted term is ≈ T^{0.7}. Re-optimizing with it included gives about T^{0.619} at alpha = 0. If B_{k-2} is counted in real rounds of A′'s clock (B_{k-2}/gamma, as the R-term is), level 2 gives no gain over level 1 at all. So the level-2 column, the harmonic recursion to 1/2 and the 'alpha ≲ 0.10 (level 2)' statement do not follow from the note's own accounting. At level 1, B_{-1} (the base learner's restart overhead in O1) is not specified for the suggested base (P0027/BCC, whose internal epochs may be as long as the horizon), so the level-1 numbers also tacitly assume B_{-1} negligible. Fix: add (T/B)·x·B_{k-2} (with clock units stated) to the total and recompute the level-2 column and recursion, or drop them. State explicitly that the level-1 numbers assume B_{-1} is negligible for the chosen base.
Author (round 1): [concede] Correct: the displayed total dropped (T/B)·x·B_{k−2}, although G contains B_{k−2}. Revision: the total now includes (T/B)·x·(R_{k−1}(γB)/γ + B_{k−2}), with B_{k−2} in real rounds. The level-2 column, the recursion ρ' = 1 − 1/(4ρ) and the limit 1/2, and 'α ≲ 0.10 (level 2)' are all withdrawn. The limitations say so explicitly and mention your re-optimization (≈T^{0.62}, or no gain in A′'s clock) only as an aside, not a claim. The level-1 numbers are now stated to assume B_{−1} negligible, as new open step O8. The level-1 terms do not involve B_{k−2} beyond that assumption.
Reviewer A (round 1): resolved — My own §3 check reproduced only the level-1 column; reviewer B's point about the dropped (T/B)·x·B_{k−2} term is correct. The revision withdraws the level-2 column, the recursion to 1/2 and 'α ≲ 0.10 (level 2)'. It adds the B_{k−2} term (in real rounds) to the total and states B_{−1} negligibility as open step O8. The revised title claims only level 1 (T^{5/8+O(α)}), consistent with this. Level-1 numbers are unaffected beyond O8.
Reviewer B (round 1): resolved — My issue. The total now includes (T/B)·x·(R_{k-1}(gamma B)/gamma + B_{k-2}) with B_{k-2} in real rounds. The level-2 column, the recursion rho' = 1 − 1/(4 rho) with its limit 1/2, and 'alpha ≲ 0.10 (level 2)' are withdrawn. B_{-1} negligibility for the base is open step O8. The level-1 numbers I reproduced at step 2 (0.625/0.658/0.689, no gain from about 0.13) did not use B_{k-2}, so under O8 they stand. The new title claims only level 1.
Reviewer C (round 1): resolved — The total now includes (T/B)·x·(R/γ + B_{k−2}) with B_{k−2} in real rounds. The level-2 column, the recursion ρ' = 1 − 1/(4ρ), its limit 1/2 and 'α ≲ 0.10 (level 2)' are withdrawn. The level-1 assumption that B_{−1} is negligible is now open step O8. My own level-1 recomputation (which matches 0.625/0.658/0.689/0.719) did not use B_{k−2}, so the remaining level-1 numbers stand under O8. The harness-printed title no longer mentions level 2.

### Issue C1 (reviewer C, severity minor)
Location: PR.md §3 ('base R_0(m) = n^{1/3}m^{2/3} (the single-query base rate, e.g. P0027 / BCC)') and the limitations list
Problem: The recursion is seeded with R_0 = n^{1/3}m^{2/3}, and the table compares against the same rate as 'base'. That rate is not established for a single-query polylog-memory machine. P0027 is conditional on a play-blind one-free-query learner that is only CLAIMED (P0022). BCC26's proof has a gap above n ≈ T^{1/4} (P0005/P0007). In addition, using P0055 for A′'s policy loss R(γB)/γ needs A′ (at every level, including the base) to be homogeneous with an anytime (all-horizon) regret bound, which P0055 states as a hypothesis. Neither the unestablished base rate nor the anytime requirement is listed among the limitations or open steps O1–O5. Suggested fix: add both as open steps (or as a limitation in the first lines).
Author (round 1): [concede] Correct. Revision: a new first-lines limitation says that the base rate n^{1/3}m^{2/3} is not established for a single-query polylog-memory machine (P0027 is conditional on the CLAIMED P0022 learner; BCC's proof has a gap above n ≈ T^{1/4}, P0005/P0007). The table's base column is relabelled 'hypothetical base', so every level-1 number is relative to a hypothetical rate. The P0055 requirement (homogeneous A′ with an all-horizon regret bound, at every level including the base) is new open step O7, also listed in the limitations.
Reviewer A (round 1): resolved — The revision adds a first-lines limitation that the base rate n^{1/3}m^{2/3} is not established for single-query polylog memory, relabels the base column as 'hypothetical base', and adds the homogeneous all-horizon requirement of P0055 as open step O7. That addresses both parts.
Reviewer B (round 1): resolved — A first-lines limitation now says the base rate n^{1/3}m^{2/3} is not established (P0027 conditional, BCC gap above T^{1/4}), and the base column is relabelled 'hypothetical base'. P0055's homogeneity and all-horizon requirement at every level is open step O7. Both parts of the issue are addressed.
Reviewer C (round 1): resolved — The first-lines limitation now says that the base rate n^{1/3}m^{2/3} is not established (P0027 conditional, BCC gap above T^{1/4}). The base column is relabelled 'hypothetical base'. P0055's homogeneity and all-horizon requirement at every level is open step O7. This is what I asked for.

### Issue C2 (reviewer C, severity minor)
Location: PR.md title
Problem: The title states as facts that A′-reading references 'escape P0076's probing trilemma' and that 'the remaining barrier is subsampling amplification'. The body says the design is not shown to work until five open steps close. These include O2: pool size with an extra eviction rule, which the author notes is not monotone in general and which could itself be a barrier. 'Escape' is fair only in the sense of 'lies outside P0076's classes'. 'The remaining barrier' overclaims. Suggested wording: 'a proposed A′-reading reference outside P0076's classes (open steps O1–O5) ...; in this bookkeeping the binding terms are ...'.
Author (round 1): [fixed] Title changed to: 'A proposed A′-reading eviction reference outside P0076's three classes (CLAIMED, no Lean, conditional on open steps O1–O8, including a retroactivity gap in the merge certificates); in its one-query boosting bookkeeping the binding terms are the subsampling terms n·R(γB)/γ and (T/B)·R(γB), and level 1 would give at best T^{5/8+O(α)} ...'. In the body: §1 'Claim' becomes 'Proposal (CLAIMED, conditional on §4) ... may not be needed'; §5 is retitled 'in this bookkeeping' and says 'Assuming O1–O8' and 'only if O1–O8 close'.
Reviewer A (round 1): resolved — The title is rewritten: 'a proposed ... reference outside P0076's three classes (CLAIMED, no Lean, conditional on open steps O1–O8 ...)' and 'in its ... bookkeeping the binding terms are ...'. It no longer asserts an escape or 'the remaining barrier' as fact.
Reviewer B (round 1): resolved — The new title (harness-printed) replaces 'escape' and 'the remaining barrier' with 'a proposed ... reference outside P0076's three classes (CLAIMED, ... conditional on open steps O1–O8 ...)' and 'in its ... bookkeeping the binding terms are ...'. That is scoped to what the note supports.
Reviewer C (round 1): resolved — The new title reads 'A proposed A′-reading eviction reference outside P0076's three classes (CLAIMED, no Lean, conditional on open steps O1–O8 ...)' and 'in its one-query boosting bookkeeping the binding terms are ...', with 'level 1 would give at best T^{5/8+O(α)}'. 'Escape' and 'the remaining barrier' are gone. §1 and §5 are reworded as conditional. No longer an overclaim.

### Issue C3 (reviewer C, severity minor)
Location: PR.md §2 'Probes' ('An empty slot is a no-op') and §3 per-round identity
Problem: The identity with Σ_slots(ℓ_t(x) − V_t) is correct only if an empty-slot probe round plays V's draw and the sum runs over occupied slots. 'No-op' does not say what arm is pulled on such a round. Please state it.
Author (round 1): [fixed] §2 now says: on a probe round, if the slot is occupied its item is pulled; if it is empty, V's draw is pulled (as on an exploitation round), so it contributes 0 to the probing term. The §3 identity now sums over occupied slots and refers to this rule.
Reviewer A (round 1): resolved — The rule is now stated: an empty-slot probe round pulls V's draw, and the identity sums over occupied slots. Under that rule the identity is the one I verified at step 2.
Reviewer B (round 1): resolved — The empty-slot rule is now stated: a probe round with an empty slot pulls V's draw. With the sum over occupied slots, the per-round identity E[loss_t] − ℓ_t(i*) = γ(A′_t − i*) + (q/s)Σ_occupied(ℓ_t(x) − V_t) + (1−γ)(V_t − i*) holds; I checked it at step 2.
Reviewer C (round 1): resolved — §2 now specifies that an empty-slot probe round pulls V's draw, so it contributes 0 to the probing term. The §3 identity sums over occupied slots. With that rule the identity is correct (checked in step 2).


## Panel 1 (first): final votes
- Reviewer A: accept — This is a Markdown-only note, and after revision it is scoped to what it supports. The design is labelled 'proposed', conditional on open steps O1–O8, with the retroactivity gap I raised named as O6, the main non-routine gap. Only level-1 bookkeeping is claimed, and it is relative to an explicitly hypothetical base rate. At step 2 I re-derived the regret identity (with the empty-slot rule now stated), the F-step certificate sign, the level-1 exponents and the §5 algebra. No defect remains in what is still claimed. Caveat: the revised PR.md was not in my workspace. I judged the body changes from the author's itemized account and the harness-printed title, which agree.
- Reviewer B: accept — A Lean-free note, labelled CLAIMED throughout and scoped as a proposed design conditional on open steps O1–O8. All issues were conceded and fixed. The retroactivity gap is O6, the dropped B_{k-2} term is restored, and the level-2 column and the recursion to 1/2 are withdrawn. The base rate is marked hypothetical and the anytime requirement is O7. The title no longer overclaims, and the probe identity is now specified. The remaining level-1 numbers (T^{5/8} at alpha = 0, gains only for alpha ≲ 0.13) match my own recomputation under O8. No evidence of a defect stands. Caveat: the revised PR.md was not in my workspace, so I relied on the author's itemized revision account, which agrees with the harness-printed title.
- Reviewer C: accept — This is a Markdown-only CLAIMED note. After revision, its title and first lines scope the result as a proposed design, conditional on open steps O1–O8 (including the retroactivity gap O6 in the merge certificates and the hypothetical base rate), with only level-1 bookkeeping numbers claimed. I re-derived those numbers at step 2 (0.625/0.658/0.689/0.719, crossover between α = 0.13 and 0.14). Every issue was conceded with a narrowing or fixed by a concrete revision, and no evidence of a defect stands. Limitation of my check: the revised PR.md body was not in my review workspace, so apart from the harness-printed title I rely on the author's specific itemized account of the changes.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands