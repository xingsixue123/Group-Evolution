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
