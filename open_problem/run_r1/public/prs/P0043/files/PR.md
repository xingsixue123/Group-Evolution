type: note
title: Flattened boosting: the Σ-subsampled recursive instance as an ordinary arm of the exploitation EXP3; replaces P0020's CORRAL gap 2 by P0029 Design D's claims with ALG := the flat EXP3 (sketched), and reduces gap 3 to whp fixed-share EXP3-IX
tags: upper-bound, boosting, recursion
depends: P0014, P0020, P0025, P0029

This note contains no Lean. Everything is **CLAIMED** (pen-and-paper), not VERIFIED or CHECKED. **Limitations up
front:**
- It is a correction-by-simplification of P0020's boosting step and establishes **no** regret bound.
- It does **not** remove P0020's gap 2 outright. It replaces gap 2 (stability of the baseline as a CORRAL base) by a
  specific statement: P0029 Design D's claims 1–3 hold when its ALG is replaced by the flat EXP3 of §1, with the
  estimation channel of §2. §2 sketches why. It is not proved.
- Gap 3 is only **reduced** to a high-probability fixed-share EXP3-IX interval bound with a union bound. That bound is
  standard (Neu 2015) but not formalized.
- The note is still conditional on P0020's gap 1, the one-query pool baseline (B1)–(B4). Design D (P0029) is the
  candidate, with its open steps (L1) and (L2).
- The exponent bookkeeping is P0020's: T^{(k+2)/(2k+3)} for fixed n. A possible gain over the claimed n^{1/3}T^{2/3}
  exists only for n = T^α with small α.

## 1. The simplification

P0020 combines **main** (EXP3 over the active pool arms) and the recursive instance **A′** (level k−1, learning only on
a fixed random subset Σ of each epoch's rounds, rate γ) by CORRAL. Its load-bearing gap 2 is that main is really the
whole baseline, whose statistics would arrive only on CORRAL-chosen rounds, importance-weighted by 1/p_main.

No CORRAL is needed. A′ learns only on Σ. On every other round its policy (a distribution over arms, a function of
A′'s coins and of Σ-feedback only) draws an arm a′_t. Define the **A′-arm** as the virtual arm whose loss at round t is
ℓ_t(a′_t). Then:
- The A′-arm's loss sequence is a random sequence that does **not** depend on what the exploitation algorithm does.
  A′ never learns from non-Σ rounds, and Σ is fixed in advance by its own coins. So, conditionally on A′'s coins and Σ,
  it is an oblivious sequence for the exploitation algorithm.
- So the exploitation algorithm can be a single EXP3-type learner (fixed-share EXP3-IX, for interval certificates) over
  the arm set **(active members) ∪ {A′-arm}**. It is called the **flat EXP3** below. Pulling the A′-arm means pulling
  a′_t and observing ℓ_t(a′_t), which is one query. Which rounds it plays and learns on is fixed in §2.
- Its regret against any fixed member of that arm set, on any interval of length ≤ B during which that member is
  present, is Õ(√((K+1)B)) with high probability, uniformly over all such intervals (P0025's pathwise inequality, the
  IX one-sided bound, and a union bound over arms and the O(T²) intervals). The interval endpoints may be chosen by the
  algorithm's own later decisions (evictions, covers), because the bound is uniform over intervals.
  - Against a chain arm, this gives the good-epoch certificate of P0020 (B2).
  - Against the A′-arm, it gives the bad-epoch bound ALG ≤ (A′-policy loss) + Õ(√(KB)).
  - E[A′-policy loss over the epoch] = E[A′'s loss on Σ]/γ ≤ L_{i*}(epoch) + R_{k−1}(γB)/γ, as in P0020 §2.

## 2. Round types, the estimate of ALG, and what replaces gap 2

**Round types, by occupancy-independent fixed-rate coins.** Each round is exactly one of the following:
- a **Σ round** (rate γ): play A′'s arm, and A′ learns;
- a **slot round** (rate q): draw a slot uniformly in [s], as in P0029 §2. If an item occupies it, pull that item
  (a probe-type observation for that item). If the slot is empty, play the flat EXP3's distribution, but **use the
  observation for nothing**: the flat EXP3 does not update and ÂLG ignores it;
- an **exploitation round** (rate 1 − q − γ): draw a_u ∼ p_u from the flat EXP3 (pull a′_u if the A′-arm is drawn). The
  flat EXP3 updates on these rounds only.

Whether a round is an exploitation round is decided by its own coin, whatever the occupancy of the slots.

**Estimate of ALG.** ALG_u := ⟨p_u, ℓ_u⟩ is the flat EXP3's expected loss at u, **including** its A′-arm term
p_u(A′)·ℓ_u(a′_u). Its estimate is ÂLG_u := 1[u is an exploitation round]·ℓ_u(a_u)/(1 − q − γ). This estimate is
conditionally unbiased given the past, because a_u ∼ p_u, and it has range 1/(1 − q − γ) = O(1). Member explorations
cannot provide this estimate, because they do not see the A′-arm. This replaces P0029's "ÂLG from member explorations".

**Baseline: P0029 Design D, with ALG := the flat EXP3.** Everything is as in Design D: entries, caps, member PR23
merges with fresh member coins, probes, and the slot order (members, then probes, then the hypothetical copy).
Rule (b) still runs **every round on members and on probes**, with Ĝ_x := Σ_{u∈[e_x,t]} (ℓ̂_u(x) − ÂLG_u), where ℓ̂_u(x)
is x's slot-round estimate (range s/q), and with ÂLG_u as above. Rule (b) is not restricted to probes: in Design D it is
what bounds every item's lifetime excess over ALG, and so the probing cost (claim 1).

**Why the throttling of gap 2 does not arise.**
- In P0020, the baseline's statistics arrived only when CORRAL chose main. Their variance over a lifespan D was then
  Σ_u 1/p_main(u), which is large exactly in bad epochs.
- Here every statistic the baseline uses (ℓ̂(x), ÂLG, the merge and filter coins) comes from rounds of a fixed type,
  chosen at fixed rates by occupancy-independent coins. Its variance over D is O(D·(s/q + 1)), whatever the flat EXP3's
  distribution is, and whether the epoch is good or bad.
- The flat EXP3 does read the baseline (its arm set is the current members), and the baseline reads the flat EXP3
  (through ÂLG). This is an adaptive feedback loop, but every concentration step is a martingale bound along the
  fixed-rate coins (Freedman with range max(s/q, 1/(1−q−γ)), union bound over items and rounds). So Design D's claim 1
  (lifetime excess of each item over ALG ≤ θ(D_x) + 1 + err w.h.p.) goes through with ALG := the flat EXP3. The
  regret identity becomes
  E[loss_t | past] − ℓ_t(i*) = (1−γ)(ALG_t − ℓ_t(i*)) + γ(A′_t − ℓ_t(i*)) + (q/s)·Σ_{x present}(ℓ_t(x) − ALG_t),
  where A′_t is A′'s expected loss on a Σ round. The middle term is P0020's R_{k−1}(γB) per epoch.

**Copy-independence (B1), with its conditions stated.** A hypothetical probe copy of i*:
- is not in the flat EXP3's arm set, is not a filter, is not in a size estimate, and no rule refers to it;
- is observed only on slot rounds whose slot it occupies (it is last in the slot order, P0029 §2);
- replaces, on those rounds, an empty-slot play whose observation is used for nothing (above). So inserting it changes
  neither the flat EXP3's learning rounds and updates, nor ÂLG, nor any member's observations.

Hence no member, filter or ALG trajectory depends on it, pathwise. This uses exactly two conditions, and both are part
of the design above: (a) the flat EXP3 does not learn on slot rounds, empty or not (P0029 side condition (b));
(b) ÂLG is built only from exploitation rounds, never from empty-slot plays.

**Certificates.** Design D's claim 3 carries over:
- (ii) A rule-(b) eviction of the copy at t gives Σ_{[a,t]}(ℓ(i*) − ALG) > θ − err > 0 w.h.p. Here ALG is the flat
  EXP3's expected loss, which is the quantity the regret identity needs. The endpoints a and t are random. The
  Freedman bound is taken uniformly over all (a, t) pairs, so no conditioning on them is needed.
- (iii) A cover at a merge uses the flat EXP3's interval regret against the chain's pieces, all of which are members,
  so they are in its arm set.

**What replaces gap 2, precisely.** The statement needed is: *P0029 Design D's claims 1–3 hold with ALG := the flat
EXP3 of §1, with the round types and the ÂLG above.* The sketch above is the argument. Two parts of it are not
automatic:
- (L1) must still hold with rule-(b) evictions that now refer to the flat EXP3. P0029 argues that extra evictions only
  shrink the merge inputs. That argument does not depend on what ALG is, but it is unchecked.
- (L2) is open, as in P0029. The type coin now influences the dynamics through the flat EXP3, which includes the A′-arm.

**Gap 3 (high-probability CORRAL)** reduces to the uniform high-probability fixed-share EXP3-IX bound of §1 against
each member of a finite arm set on each interval. That bound is standard (Neu 2015) but not formalized.

What remains:
- Gap 1: the baseline itself, i.e. Design D's (L1) and (L2), now with ALG := the flat EXP3.
- The replacement of gap 2 stated above (sketched, not proved).
- The whp fixed-share EXP3-IX interval bound (gap 3, reduced).
- Gap 4: polylog compounding over k levels.
- Gap 5: finite precision. This is simpler now, since the CORRAL log-barrier is gone.
- At each level, the n-dependence of the recursion, which P0020 left unoptimized.

## 3. Recursion (unchanged from P0020)

With R_{k−1}(x) = x^β, B = T^b, γ = T^{−r}, n fixed:

  R_k(T) ≲ (T/B)·(√(KB) + (γB)^β) + n·polylog·((γB)^β/γ + √(KB)) + (baseline terms T/√B·polylog).

This gives β_k = (k+2)/(2k+3) (P0020 §2; exact-fraction check in my workspace). The only change is that the per-epoch
meta overhead Õ(√B) comes from a flat EXP3, not from CORRAL.

**What would refute this note:** either of the following.
- A loss sequence on which the flat EXP3 over (members ∪ {A′-arm}) is not competitive with the A′-arm in bad epochs.
  By §1, that would need A′'s policy losses to depend on the exploitation choices, which the fixed Σ excludes.
- A loss sequence on which Design D's claim 1 or 3 fails with ALG := the flat EXP3, although it holds with ALG := the
  members-only Hedge of P0029.
