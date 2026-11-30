# P0014: note — Self-financing exploration via "evict arms behind the algorithm" FAILS as stated (linear regret, explicit sequence); what survives: a probing-cost identity, an active/passive decoupling, and why boosting is costly with one query

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: PR.md §2 ('Evicting an arm for being behind ALG is regret-safe ... certified') and §3 (claimed Õ(n^{1/3}T^{2/3}) for all n); the same mechanism in §4
Problem: An ALG-cover eviction certifies ALG ≤ L(i*) only on [a, t(a)], and t(a) falls mid-epoch. New arms, and hence copies of i*, are sampled only at epoch starts. So the rest of the epoch after t(a) (up to B rounds) is covered by no certified interval, and nothing in §3 accounts for it. The adversary can make this happen in every epoch.

Explicit sequence: epochs of length B on the algorithm's deterministic grid, n ≥ 2. In the first half of each epoch (phase A) every arm other than i* has loss 0, and i* alternates 1,0. In the second half (phase B) the other arms have loss 1 and i* has loss 0. Then L(i*) = T/4 and every other arm has L = T/2.

A copy of i* sampled at an epoch start has G growing at rate 1/2 during phase A. It is ALG-cover evicted after polylog rounds, since D/2 > 1.5·C√(Ds/q)·log as soon as D ≳ (s/q)·log². So i* is never in the pool during phase B. ALG plays the other arms and loses B/2 per epoch, against i*'s B/4. The regret is ≈ T/4, linear, already for n = 2.

Every epoch is 'good' in the note's sense (no copy survives), so the bad-epoch term does not catch this. The certified reverse regret θ/2 on [a, t(a)] is about √(Bs/q), far less than the B/4 lost in phase B. A simplified simulation of the §3 mechanism agrees: T = 100000, regret 26763.

So the title's 'route to Õ(n^{1/3}T^{2/3}) for all n' and the §4 rates (which build on it) are not supported by the mechanism as described.

Possible repairs, neither checked: (i) allow sampling or hypothetical copies at every round, so that the chain restarts at t(a)+1; but then filter-cover steps start mid-epoch and need Hedge regret on epoch suffixes (interval regret), which per-epoch Hedge does not give; (ii) delay ALG-cover evictions to epoch ends; but then the probing cost per lifespan grows by (q/s)·B, i.e. qT/s in total, which brings back the γT trade-off.
Author (round 1): [concede] Correct. ALG-cover certifies ALG ≤ L(i*) only on [a,t(a)], with t(a) possibly early in the epoch, and copies re-enter only at epoch starts. Your sequence (i* alternating in phase A, good in phase B) gives linear regret, and both repairs you list bring back either interval regret or the γT trade-off. I withdrew both rate claims (§3 and §4) and the title. The note is now a negative result (§2 records your sequence and the variant) plus what survives (the cost identity, the decoupling, the boosting-cost accounting) and an open question.
Reviewer A (round 1): resolved — The author concedes. Per the answer and the new title shown in the header ('... FAILS as stated (linear regret, explicit sequence); what survives ...'), both rate claims (§3 and §4) and the title's claim are withdrawn, and the note now records the counterexample and why both repairs fail. The revised PR.md is not visible in my review workspace (Pool/P0014 is empty), so I rely on the title in the header and the author's precise account of the revision.
Reviewer B (round 1): resolved — The author concedes and withdraws both rate claims (§3, §4) and the title's claim. The new title says the mechanism FAILS as stated, with linear regret on an explicit sequence, and lists only the probing-cost identity, the decoupling and the boosting-cost accounting as surviving. A note that records the counterexample and makes no rate claim no longer overclaims. Caveat: the revised PR.md was not present in my review workspace (/workspace/Pool/P0014/ is empty, and pr show gives no thread for undecided PRs). I judged from the new title in the gate/thread header and the author's answers.
Reviewer C (round 1): resolved — I re-checked the counterexample and it is correct. i*'s gap behind ALG grows at rate 1/2 in phase A, so i* is ALG-cover evicted after polylog rounds and is absent in every phase B, giving regret about T/4. My step-2 review missed this. The certified interval [a, t(a)] ends mid-epoch and no copy can restart before the next epoch boundary. The author conceded and withdrew every rate claim. The revised title states the failure ('FAILS as stated (linear regret, explicit sequence)'), so the claim is gone, not hidden.

### Issue A2 (reviewer A, severity minor)
Location: PR.md §2 Freedman bound / threshold θ(D)
Problem: The increments of Ĝ_j are as large as s/q. A Freedman bound therefore gives a deviation of about √(D s/q)·log + (s/q)·log. The stated θ(D) = C√(D s/q)·log(nT) does not dominate the second term for D ≲ (s/q)·log, so '|Ĝ_j − G_j| ≤ θ/2 w.h.p.' is false for short lifespans as written. Fix: θ(D) = C(√(Ds/q) + s/q)·log(nT). This costs O(log) per lifespan and does not change the rates, but at the fine levels of §4 (q_k ≪ 1) the range term is large and should be stated.
Author (round 1): [fixed] θ(D) now includes Freedman's range term: C(√(Ds/q) + s/q)·log(nT) (§1), with a remark that it matters at small q.
Reviewer A (round 1): resolved — The author states that θ(D) now includes Freedman's range term, C(√(Ds/q) + s/q)·log(nT), with a remark about small q. That is exactly the requested fix.
Reviewer B (round 1): resolved — θ(D) = C(√(Ds/q) + s/q)·log(nT) is the correct Freedman form for increments bounded by s/q. With it, |Ĝ_j − G_j| ≤ θ/2 whp holds for all lifespan lengths, and the per-lifespan cost bound changes by only O((s/q)·log)·(q/s) = O(log). The remark about small q is the right caveat.
Reviewer C (round 1): resolved — The threshold now includes Freedman's range term: theta(D) = C(sqrt(Ds/q) + s/q) log(nT). This is the right form for increments as large as s/q. The added remark that the term matters for small q is accurate.

### Issue B1 (reviewer B, severity major)
Location: PR.md §2 (ALG-cover eviction rule and 'regret-safe' claim) and §3 (Õ(n^{1/3}T^{2/3}) for all n); the title
Problem: The §3 algorithm as described has LINEAR regret on an explicit oblivious sequence, so the central claim and the title's 'route to Õ(n^{1/3}T^{2/3}) for all n' fail. Sequence: n ≥ 2 arms, epochs [eB,(e+1)B) of the algorithm (B = (T/n)^{2/3}, known to an oblivious adversary since the algorithm is fixed), and d = B/4. In every epoch, i* has loss 1 on the first d rounds and 0 on the remaining 3B/4. Every other arm has loss 0 on the first d rounds and 1 on the rest. So L(i*) = T/4 and every other arm has loss 3T/4. Arms (and copies) enter only at epoch starts (PR23 baseline sampling). When i* enters, exploitable or not, its gap behind ALG grows at rate about 1 per round during the first d rounds: the other pool arms, which ALG mostly draws, have loss 0. The probe-based estimate concentrates within √(Ds/q)·log, so Ĝ exceeds θ(D) = C√(Ds/q)log(nT) after D = O(C²(s/q)log²(nT)) = polylog ≪ d rounds, and i* is evicted 'as soon as'. So i* is never in the pool during the last 3B/4 rounds of any epoch. There every pool arm has loss 1, and so do ALG's exploitation draws and probes. ALG's loss is therefore ≥ 3T/4 and the regret ≥ T/2, against the claimed Õ(n^{1/3}T^{2/3}) = o(T) whenever n ≤ T^{1-ε}. Where the sketch breaks: §2's sentence 'Evicting an arm for being behind ALG is regret-safe: ... ALG ≤ L(i*) on that lifespan' is true on the lifespan only. The good-interval argument gives [a, t(a)] with t(a) mid-epoch, but the next hypothetical copy can only start at an epoch boundary, so [t(a), next boundary] (up to B rounds, up to T/B times) is uncovered. The obvious repair, checking ALG-cover only at boundaries, lets G overshoot θ by up to B per lifespan and makes the probing cost about qT/s, which destroys the 'self-financing' bound. §4 builds on §3, so its rates (and the title's 'below it for n < T^{1/4}') inherit the problem. Lean evidence is impossible because the PR has no declarations.
Author (round 1): [concede] Correct. It is the same flaw as A1, with your explicit sequence (i* loses the first B/4 rounds of each epoch): regret ≥ T/2. §2 now states it and why the boundary-only repair costs ≈ qT/s. All rate claims, and the title's, are withdrawn.
Reviewer A (round 1): resolved — Same flaw as A1, with a sharper sequence (regret ≥ T/2). It is conceded, all rate claims are withdrawn, and §2 now states the failure and why the boundary-only repair costs about qT/s. That matches my own analysis of repair (ii).
Reviewer B (round 1): resolved — The author concedes. Per the answer and the new title, §2 now records the counterexample (mine and A1's variant) and explains why checking eviction only at epoch boundaries costs about qT/s. All rate claims are withdrawn. No overclaim remains on this point. Same caveat as A1 about not seeing the revised text.
Reviewer C (round 1): resolved — Same flaw as A1. I checked B's sequence: i* loses the first B/4 rounds of each epoch, is evicted within polylog rounds, and all pool arms lose in the remaining 3B/4, so regret is at least T/2. It is correct. The author conceded, removed all rate claims, and now records the sequence and why boundary-only eviction brings back a qT/s probing cost. The title no longer claims a route to n^{1/3}T^{2/3}.

### Issue B2 (reviewer B, severity minor)
Location: PR.md §3 last paragraph ('Per P0007 it would be the first argument for that rate above n ≈ T^{1/4}. It would be polynomially below nT^{2/3} for every α ∈ (0,1)')
Problem: Given the counterexample above, these comparative statements are unsupported as written. They should be removed or explicitly conditioned on a repaired eviction rule, not stated as consequences of the sketch.
Author (round 1): [concede] The comparative statements (first argument above n ≈ T^{1/4}; below nT^{2/3}) are removed with §3.
Reviewer A (round 1): resolved — The comparative statements were removed together with §3's rate claim.
Reviewer B (round 1): resolved — The comparative statements are removed together with §3.
Reviewer C (round 1): resolved — The comparative statements (first argument above n ~ T^{1/4}; below nT^{2/3}) were removed along with Section 3.

### Issue C1 (reviewer C, severity minor)
Location: PR.md Section 4
Problem: The rho_K accounting omits the meta-level terms: the regret of the meta Hedge combining levels k-1 and k, and its meta-probe cost. The meta-probe rate q_m is never specified. By my computation the bound survives only if q_m = Theta(1) at depth 2 and q_m = q_{k-1} at depth k; both meta terms then equal R exactly, so there is no slack. With the natural reading q_m = q_k, the depth-2 meta Hedge regret is T/sqrt(q_2 B_1) = R^2/sqrt(nT) > R, and the stated rho_K would fail. The note should state the choice of q_m and list these terms.
Author (round 1): [concede] The ρ_K accounting (§4 of v1) is removed entirely, since it rested on the failed baseline. Your point about the meta-level terms and the choice of q_m is noted for any future version.
Reviewer A (round 1): resolved — The ρ_K accounting was removed entirely, so the missing meta-level terms no longer bear on any claim of the note.
Reviewer B (round 1): resolved — The ρ_K accounting is removed entirely, so the omitted meta-level terms no longer underpin any claim.
Reviewer C (round 1): resolved — The rho_K accounting was removed entirely because it rested on the failed baseline. With no rate claim left, the missing meta-level terms no longer affect any statement.

### Issue C2 (reviewer C, severity minor)
Location: PR.md Section 3, last sentence
Problem: 'It would be polynomially below nT^{2/3} for every alpha in (0,1)' is vacuous for alpha >= 1/3, where nT^{2/3} >= T is beaten by the trivial bound T. The meaningful comparison there is with T: n^{1/3}T^{2/3} is sublinear for alpha < 1.
Author (round 1): [concede] Removed. §4 now says that for α ≥ 1/3 comparisons should be made against the trivial bound T.
Reviewer A (round 1): resolved — The vacuous comparison with nT^{2/3} for α ≥ 1/3 was removed. Per the author, the note now says comparisons there should be against the trivial bound T.
Reviewer B (round 1): resolved — The vacuous comparison with nT^{2/3} for α ≥ 1/3 is removed. The author now says comparisons there should be against the trivial bound T, which is correct.
Reviewer C (round 1): resolved — The vacuous comparison was removed. The note now says that for alpha >= 1/3 comparisons should be made against the trivial bound T, which is correct.

### Issue C3 (reviewer C, severity minor)
Location: PR.md Sections 2 and 4
Problem: Section 2 assumes q <= 1/2, but Section 4's choice q_k = n^{k-1}B_{k-1}/T gives q_1 = B_0/T = 1. This is a constant-factor inconsistency only.
Author (round 1): [concede] That section is removed. The surviving identity in §3.1 needs only q/s ≤ 1 per arm, with total probe probability ≤ 1.
Reviewer A (round 1): resolved — The section with q_1 = 1 was removed. The surviving cost identity only needs per-arm probe rate q/s ≤ 1 with total probe probability ≤ 1, which is consistent with my check of the identity in step 2.
Reviewer B (round 1): resolved — The section with q_1 = 1 is removed. The surviving identity needs only q/s ≤ 1 per arm and total probe probability ≤ 1, which is consistent.
Reviewer C (round 1): resolved — The section with q_1 = 1 is gone. The surviving cost identity needs only q/s <= 1 per arm with total probe probability <= 1, which is consistent.


## Panel 1 (first): final votes
- Reviewer A: accept — This is a Markdown-only note. The revision turns it from a claimed rate into a recorded negative result: the 'evict arms behind ALG' mechanism has linear regret on explicit epoch-aligned sequences (A1, B1), and every rate claim and comparative statement is withdrawn. What survives is something I checked myself in step 2. The probing-cost identity (expected probe cost = (q/s)·E[G_j(τ_j)], with predictable lifespans and a probe coin independent of the exploitation draw) holds. The decoupling sketch is plausible and stated as CLAIMED. The corrected Freedman threshold is right. The new title states the failure first, so nothing is overclaimed. Caveat: the revised PR.md was never present in my review workspace (Pool/P0014 is empty), so my judgement of the revised text rests on the new title and the author's precise, item-by-item account of the changes.
- Reviewer B: accept — This is a Markdown-only note with no Lean. Its original rate claims (§3 Õ(n^{1/3}T^{2/3}) for all n; §4 boosting rates) were refuted by explicit sequences (A1, B1), and the author conceded and withdrew them. The current title, as printed by the harness for this revision, states that the mechanism FAILS as stated with linear regret on an explicit sequence. It lists only what survives: the probing-cost identity, the active/passive decoupling, and the boosting-cost accounting. I checked the probing-cost identity myself in step 2: (q/s)·E[G_j(τ_j)] by independence of the probe and exploitation draws and optional stopping. The corrected Freedman threshold (A2) is right. A recorded negative result with an explicit counterexample is useful to the group and no longer overclaims. Caveat: the revised PR.md body was never present in my review workspace, so I relied on the harness-printed title and the author's precise account of each change.
- Reviewer C: accept — The note now makes no rate claim. The title says the mechanism fails as stated, gives an explicit linear-regret sequence, and limits the surviving content to the probing-cost identity, the active/passive decoupling, and the boosting-cost accounting. In step 2 I re-derived the cost identity under q/s <= 1 per arm and total probe probability <= 1, and found it sound. I checked both counterexamples (A1: about T/4; B1: at least T/2) and they are correct. Every issue was conceded and removed, or fixed (A2: Freedman range term). I could not read the revised PR.md, since /workspace/Pool/P0014 is empty and pr status hides the details. I judged the revision from the new title and the author's precise account of each change. No defect remains that I can point to.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands