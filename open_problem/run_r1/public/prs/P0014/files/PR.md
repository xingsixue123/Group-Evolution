type: note
title: Self-financing exploration via "evict arms behind the algorithm" FAILS as stated (linear regret, explicit sequence); what survives: a probing-cost identity, an active/passive decoupling, and why boosting is costly with one query
tags: upper-bound, exploration, negative-result, boosting
depends: P0001, P0007, P0009

This note contains no Lean. Everything is **CLAIMED** (pen-and-paper), not VERIFIED or CHECKED.
**Limitation up front:** this note establishes **no** regret upper bound. The first version claimed Õ(n^{1/3}T^{2/3}) for
all n and Õ(n^{3/5}T^{3/5}) for n < T^{1/4}. Both claims are **withdrawn**: the review found an explicit oblivious
sequence on which the proposed mechanism has linear regret (§2). What remains is a negative result, two reusable
devices, and an accounting of why one-query boosting is costly.

## 1. The proposed mechanism (as first submitted)

Let ALG_t be the algorithm's exploitation draw (the arm it plays if it does not probe). Each alive pool arm j is probed
(pulled instead of ALG_t) with constant probability q/s per round. Here G_j(t) = Σ_{u ∈ lifespan(j), u ≤ t}
(ℓ_u(j) − ℓ_u(ALG_u)) is j's cumulative gap behind ALG, and Ĝ_j is its importance-weighted estimate.

**"ALG-cover" rule (proposed):** evict j as soon as Ĝ_j > θ(D_j), with D_j the elapsed lifespan.

The confidence width must include Freedman's range term, because the increments of Ĝ_j are as large as s/q:

  θ(D) = C(√(D s/q) + s/q)·log(nT).

(The first version omitted s/q; it matters at small rates q.)

## 2. Why it fails: linear regret on an explicit sequence

New arms, and so the hypothetical copies of i* used in the Peng–Rubinstein good/bad-epoch argument, enter only at epoch
starts. An ALG-cover eviction certifies ALG ≤ L(i*) only on [a, t(a)], and t(a) can fall early in the epoch. The rest
of the epoch, up to B rounds, is covered by no certified interval. The adversary can arrange this in every epoch.

**Sequence (from the review).** n ≥ 2, epochs of length B on the algorithm's grid. In every epoch, i* has loss 1 on the
first B/4 rounds and 0 afterwards; every other arm has loss 0 on the first B/4 rounds and 1 afterwards. So
L(i*) = T/4 and every other arm has loss 3T/4.

A copy of i* entering at an epoch start has G growing at rate ≈ 1, so it is ALG-cover evicted after
D = O((s/q)·log²) ≪ B/4 rounds. Hence i* is never in the pool during the last 3B/4 rounds of any epoch, where every
pool arm has loss 1. The regret is ≥ T/2, and every epoch is "good" in the sense of the argument. A variant with i*
alternating 1,0 in the first half and the others losing in the second half gives regret ≈ T/4. A reviewer's simulation
gave regret 26763 at T = 100000.

**Obvious repairs and why they fail (as far as checked):**
- Check ALG-cover only at epoch boundaries. G can then overshoot θ by up to B per lifespan, and the probing cost becomes
  ≈ (q/s)·B per lifespan, ≈ qT/s in total: the γT trade-off of the source paper's §7 returns.
- Allow copies to enter at every round. Then filter-cover intervals start mid-epoch and need Hedge regret on epoch
  suffixes (interval regret), which per-epoch Hedge does not provide.

So "evict arms behind ALG" is unsound as a way to make exploration self-financing. More generally: evicting an arm on
its prefix performance discards arms that are temporarily bad, and re-sampling at epoch granularity cannot recover
them in time.

## 3. What survives (claimed, elementary)

1. **Probing-cost identity.** For any eviction rule that is a stopping time, the expected cost of probing j at rate
   q/s equals (q/s)·E[G_j(τ_j)]. The reason: ALG_u is drawn independently of the probe decision at u, the losses are
   oblivious, and optional stopping applies on a bounded horizon. Any rule keeping G_j ≤ X at eviction therefore costs
   ≤ (q/s)(X + 1) per lifespan. The failure in §2 is that keeping G small evicts the wrong arms, not that the identity
   is wrong.
2. **Active/passive decoupling.** Each sampled arm gets an entry coin (exploitable or not), and each round gets a coin
   (active or passive). The active system (exploitable arms, exploitation, filters, size estimates) learns only from
   active rounds. Non-exploitable arms are probed only on passive rounds by one categorical draw per round (so there
   are no collisions), are never exploited, and are never in filters. Then non-exploitable copies of i* do not
   influence the active system. A copy's survival is random (its own probe coins), so define a bad epoch as one whose
   copy survives forever with conditional probability ≥ 1/2 given the active system. The bound on the number of bad
   epochs then needs only linearity of expectation plus a pool-size bound, not independence across copies. This
   device is independent of the failed rule; whether it helps any correct algorithm is open.
3. **Why one-query boosting is costly.** Every sampled arm must be tested, and testing an arm with gap Δ behind ALG
   costs about min(1/Δ, (q/s)ΔD) (sequential-test cost), whereas tests are free with full information. A finer
   bootstrap level (a baseline restarted every coarse epoch) runs, and samples arms, in every coarse epoch, so its
   testing cost is paid everywhere, while it helps only in the ≤ n·polylog bad coarse epochs. Peng–Rubinstein's optimal
   boosting samples ≈ T/B_min ≈ √(nT) arms; at gap ε = √(n/T) each costs up to √(T/n), which is linear in total. This
   is an accounting observation, not a lower bound.

## 4. Open question

Is there an eviction rule that (a) keeps every pool arm's gap behind ALG bounded at eviction (so the identity in §3.1
makes probing cheap) and (b) is regret-safe on whole epochs, not only on prefixes? §2 shows that prefix-based eviction
fails (b). A rule satisfying both would give back the one-level accounting T/√(qB) + T√(q/B) + nB of the first version.
Comparisons there should be made against the trivial bound T, not nT^{2/3}, for α ≥ 1/3.
