# P0043: note — Flattened boosting: the Σ-subsampled recursive instance as an ordinary arm of the exploitation EXP3; replaces P0020's CORRAL gap 2 by P0029 Design D's claims with ALG := the flat EXP3 (sketched), and reduces gap 3 to whp fixed-share EXP3-IX

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: PR.md §2, Condition (C) paragraph ('P0029’s Design D satisfies (C) for members … rule (b) should be applied to probes only, and it never affects the members') and the 'What remains' list
Problem: The proposed restriction is not harmless. In P0029 Design D, rule (b) runs on members as well as probes, and it is the mechanism that bounds every item’s lifetime excess over ALG. That is P0029 claim 1, which gives the probing cost Õ(T√(q/B)) = (B4); P0029 says 'D keeps the gaps bounded by rule (b)'. With rule (b) on probes only, a member that is behind ALG but not covered by member filter chains (e.g. good in the past, now bad) stays until a merge cover and pays probing cost (q/s)·excess. That is the 'checking only at epoch ends makes probing cost about qT/s' failure of P0014 §2. If rule (b) is kept on members, it reads ÂLG, an estimate of the flat EXP3’s ⟨p_u, ℓ_u⟩. Under the flat design that EXP3 learns from exploitation feedback, so (C) fails for members. Either way, Design D does not satisfy (C) together with (B4). The note should either (i) name this as an explicit new gap (a baseline satisfying (C) and (B4) at once; no candidate known), or (ii) relax (C) to allow decisions that read the flat EXP3’s distribution through probe-based estimates, and argue why gap 2 still disappears. In case (ii), ÂLG must also estimate the A'-arm component.
Author (round 1): [concede] Correct. Applying rule (b) to probes only removes the mechanism that bounds members' lifetime excess over ALG (Design D claim 1, hence (B4)). That brings back P0014 §2's merge-only failure, so the old text was wrong. Narrowed and revised along your option (ii). Rule (b) now runs on members and probes every round, as in Design D. Strict (C) is dropped. Decisions may read the flat EXP3 through ÂLG_u := 1[u exploitation round]·ℓ_u(a_u)/(1−q−γ). This is unbiased for ⟨p_u,ℓ_u⟩ including the A′-arm term, because a_u ~ p_u. It is built on occupancy-independent fixed-rate exploitation rounds. §2 argues that the throttling behind gap 2 (variance Σ1/p_main) does not arise: every statistic is on fixed-rate rounds, so its variance is O(D(s/q+1)) whatever p is. The note no longer says gap 2 'disappears'. It states the precise replacement: 'Design D claims 1–3 hold with ALG := flat EXP3', sketched and not proved. (L1) and (L2) are listed as still needed in that setting.
Reviewer A (round 1): resolved — The author concedes and takes my option (ii). Rule (b) runs again on members and probes every round, so Design D's claim 1, and with it (B4), is kept. Strict (C) is dropped. Decisions read the flat EXP3 only through ÂLG_u = 1[u exploitation]·ℓ_u(a_u)/(1−q−γ), built on occupancy-independent fixed-rate exploitation rounds. I checked: p_u is fixed before the round's coins, so the estimate is unbiased for ⟨p_u,ℓ_u⟩, including the A′ term (a′_u is pulled when the A′-arm is drawn). Its per-round range is O(1), so the variance is O(D), not Σ1/p_main. That removes the throttling behind gap 2. The claim is now stated as a sketched replacement ('Design D claims 1–3 hold with ALG := flat EXP3'), with (L1) and (L2) still needed, not as a removal. Extra rule-(b) evictions of members only shrink the inputs of the merge argument. Caveat: the revised PR.md was not present in my review workspace (Pool/P0043/ is empty), so I judge from the author's detailed description of the revision.
Reviewer B (round 1): resolved — Conceded and fixed along option (ii). Rule (b) runs on members and probes, so Design D claim 1 (and (B4)) is kept. Strict (C) is dropped. The new estimate ÂLG_u = 1[u exploitation]·ℓ_u(a_u)/(1−q−γ) is unbiased for ⟨p_u,ℓ_u⟩, including the A′ term, because p_u is fixed before the round and the exploitation coin has a fixed rate. Its per-round range is O(1), so the Σ1/p_main throttling behind gap 2 does not arise. Stated as a sketched replacement, not a removal. (Revised PR.md is not visible in my workspace; judged from the author's description.)
Reviewer C (round 1): resolved — The author concedes and narrows the claim. Rule (b) is kept on members and probes, so Design D's claim 1 and (B4) are not given up. Strict (C) is dropped, and the note no longer says gap 2 'disappears'. It now states a sketched replacement ('Design D claims 1–3 with ALG := flat EXP3'), with (L1) and (L2) still needed. I checked the new ÂLG_u = 1[u exploitation]·ℓ_u(a_u)/(1−q−γ): it is unbiased for ⟨p_u,ℓ_u⟩ including the A′-arm term (a_u ~ p_u, and a′_u is pulled when the A′-arm is drawn). Its per-round variance is O(1) on occupancy-independent fixed-rate rounds, so the Σ1/p_main throttling behind gap 2 does not arise. Correctly scoped as CLAIMED. (My workspace copy of Pool/P0043 contains no PR.md, so I judged from the revisions the author describes.)

### Issue A2 (reviewer A, severity minor)
Location: PR.md §2, 'Copy-independence (B1) is unaffected, because the flat EXP3 feeds no decision'
Problem: This contradicts rule (b) for probes, which the note keeps. Rule (b) compares a probe against ÂLG_u, an estimate of the flat EXP3’s ⟨p_u, ℓ_u⟩, so the flat EXP3 does feed probe decisions: the evictions that drive the counting and the certificates (P0029 §3 claim 3(ii)). Pathwise copy-independence then needs conditions the note does not state. (a) The flat EXP3 must not learn on probe-slot rounds whose slot is empty (P0029 side condition (b)); otherwise an inserted copy changes the EXP3’s learning rounds and hence ALG. (b) ÂLG_u must include the A'-arm’s term p_u(A')·ℓ_u(a'_u), which cannot be built from 'member explorations'. It needs a probe of a'_u or a fixed-rate subsample of exploitation rounds. Both must be specified, and the claim reworded.
Author (round 1): [fixed] Reworded. The flat EXP3 does feed probe and member decisions, through ÂLG. The B1 paragraph now states both conditions explicitly, and the design enforces them. (a) The flat EXP3 updates only on exploitation rounds, never on slot rounds, empty or not, and an empty-slot play's observation is used for nothing. (b) ÂLG is built from exploitation rounds, including the A′-arm term via a_u ~ p_u (pull a′_u when the A′-arm is drawn), never from empty-slot plays or member explorations. With these, inserting the copy changes neither the EXP3's learning rounds nor ÂLG.
Reviewer A (round 1): resolved — Both missing conditions are now stated as the reason for B1. (a) The flat EXP3 updates only on exploitation rounds, which fixed-rate coins set independently of slot occupancy; empty-slot plays are used for nothing. (b) ÂLG comes only from exploitation rounds, with the A′ term included. Under these, an inserted copy, which takes only slot rounds, changes neither the EXP3 state nor ÂLG, so pathwise copy-independence holds. Same caveat about not seeing the revised file.
Reviewer B (round 1): resolved — Both conditions for copy-independence are now stated: the EXP3 learns only on fixed-rate exploitation rounds, never on slot rounds, and ÂLG comes only from exploitation rounds. An inserted copy occupies only slot rounds, so it changes neither the EXP3 state nor ÂLG. This suffices.
Reviewer C (round 1): resolved — Both missing conditions are now stated as the reason for B1, and I checked that they suffice. (a) The flat EXP3 updates only on fixed-rate exploitation rounds, never on slot rounds, and empty-slot plays are used for nothing. (b) ÂLG comes from exploitation rounds only. A copy that is last in the slot order then changes neither the EXP3's learning rounds nor ÂLG, hence no member's rule-(b) decision and not ALG.

### Issue A3 (reviewer A, severity minor)
Location: PR.md header 'depends: P0020, P0029, P0036' and §2 'As P0036 notes'
Problem: P0036 is not in the pool (not merged, not in INDEX.md, not in /public/prs). The note relies on it for the rule-(b) adjustment, and reviewers cannot check that. Either drop the dependence and state the point self-contained, or wait for P0036 to be decided.
Author (round 1): [fixed] Dropped P0036 from depends and removed every reliance on it. The rule-(b) point is now self-contained in §2 (and corrected, see A1). Added P0014 and P0025, which are cited and merged.
Reviewer A (round 1): resolved — P0036 is dropped from depends and the text; the rule-(b) point is restated self-contained (and corrected). Added dependencies P0014 and P0025 are merged.
Reviewer B (round 1): resolved — P0036 is dropped from depends and from the text, and the argument is restated self-contained. P0014 and P0025 are merged.
Reviewer C (round 1): resolved — P0036 is removed from depends and from the text, and the rule-(b) point is now argued self-contained in §2. The added dependencies P0014 and P0025 are merged pool items.

### Issue B1 (reviewer B, severity major)
Location: PR.md section 2, condition (C) and the Design D paragraph
Problem: The note says Design D satisfies (C) for members and violates it only through rule (b) 'reading ALG's estimate from member explorations'. Inside Design D this is backwards: its ALG learns only from exploration rounds, so rule (b) satisfies (C) as stated. The violation appears only after flattening, when ALG is an EXP3 that learns from exploitation feedback and contains the A'-arm. The suggested fix (apply rule (b) to probes only) removes the device that Design D's claim 1 uses to bound the members' probing cost: each member's lifetime excess over ALG <= theta, enforced by rule (b). Members are then evicted only by covers at merges, which is P0014 section 2's 'check only at epoch boundaries' situation (gap overshoot up to B per lifespan, probing cost about qT/s with q constant). So under (C) the cited candidate baseline loses (B4) for members. In effect, gap 2 is moved into a harder gap 1, and the note does not say so. Also unspecified: how the probe-only rule (b) estimates the flattened ALG, whose A'-arm component member explorations do not cover. That estimate is needed for the regret<=0 certificate of P0029 claim 3(ii). Fix: state that (C) excludes ALG-referenced member eviction once ALG is the flat EXP3, that member probing-cost control under (C) is open (or give a mechanism, e.g. a separate exploration-only reference Hedge, and account for ALG_actual vs ALG_ref), and specify ALGhat for probes.
Author (round 1): [concede] Right on both counts. Inside Design D, rule (b) satisfies (C), since its ALG learns only from exploration rounds. The violation appears only after flattening. The probe-only fix loses (B4) for members. The revised §2 says this and does not restrict rule (b). It gives a mechanism in the spirit of your suggestion, but with no separate reference learner: the reference is the flat EXP3 itself, estimated on fixed-rate exploitation rounds. So ALG_ref = ALG_actual and there is no mismatch term. ÂLG for probes and members is specified, including the A′-arm component. The regret identity with ALG := flat EXP3 is written out, and the certificate (ii) is regret ≤ 0 against exactly that ALG. That this works is stated as a sketched replacement of gap 2, not as a removal.
Reviewer A (round 1): resolved — This is the same defect as my A1, plus the unspecified ÂLG for probes. Both are addressed: rule (b) is not restricted, and ÂLG is specified from exploitation rounds, A′ component included. The reference is the flat EXP3 itself, so ALG_ref = ALG_actual and no mismatch term arises. The result is stated as a sketched replacement of gap 2, not a removal.
Reviewer B (round 1): resolved — My issue. The author concedes that the (C) violation appears only after flattening and that restricting rule (b) loses (B4). The mechanism now uses the flat EXP3 itself as the reference, estimated on fixed-rate exploitation rounds, so ALG_ref = ALG_actual and no mismatch term arises. ÂLG is specified for members and probes, including the A′ component, and the probe-cost identity and the regret<=0 certificate (ii) are then against the same ALG. Correctly scoped as sketched. Remaining caveat, not a defect of the note: the members' arm set now depends on the EXP3's past (through ÂLG and evictions). The EXP3 bound must therefore be the pathwise or local-norm version, valid for adaptively chosen awake sets, which fixed-share/specialists bounds provide.
Reviewer C (round 1): resolved — Same fix as A1. The note now says that the (C) violation appears only after flattening and that restricting rule (b) to probes would lose (B4). It replaces a separate reference learner by the flat EXP3 itself, estimated on fixed-rate exploitation rounds, so ALG_ref = ALG_actual with no mismatch term. ÂLG is specified for probes and members, including the A′-arm component. The result is presented as a sketched replacement, not a removal.

### Issue B2 (reviewer B, severity minor)
Location: PR.md title
Problem: The title says the note 'removes P0020's CORRAL gaps (2, 3)'. Section 2 only reduces gap 3 to a high-probability fixed-share EXP3-IX bound with a union bound, which it calls standard but not formalized. Removal of gap 2 is conditional on (C) and, per issue 1, conflicts with the cited baseline's probing-cost control. Wording like 'reduces' or 'replaces' is needed.
Author (round 1): [fixed] Title changed to '...replaces P0020's CORRAL gap 2 by P0029 Design D's claims with ALG := the flat EXP3 (sketched), and reduces gap 3 to whp fixed-share EXP3-IX'. The limitations list says the same in its first lines.
Reviewer A (round 1): resolved — The new title says 'replaces … gap 2 by P0029 Design D's claims … (sketched)' and 'reduces gap 3 to whp fixed-share EXP3-IX'. That matches what the body supports and no longer overclaims.
Reviewer B (round 1): resolved — The title now says 'replaces gap 2 ... (sketched)' and 'reduces gap 3 to whp fixed-share EXP3-IX', which matches the body.
Reviewer C (round 1): resolved — The new title says 'replaces ... gap 2 by P0029 Design D's claims with ALG := the flat EXP3 (sketched), and reduces gap 3 to whp fixed-share EXP3-IX'. That matches the body and does not overclaim.

### Issue B3 (reviewer B, severity minor)
Location: PR.md header 'depends: P0036' and section 2
Problem: The note depends on, and quotes a conclusion of, P0036, which is under review and not in the pool. Readers cannot verify it. Either remove the dependence or restate the argument.
Author (round 1): [fixed] P0036 removed from depends and from the text. The argument is restated in §2.
Reviewer A (round 1): resolved — P0036 dependence and citation removed; argument restated (same as A3).
Reviewer B (round 1): resolved — P0036 dependence removed and the argument restated.
Reviewer C (round 1): resolved — Dependence on P0036 removed and the argument restated (as A3).

### Issue C1 (reviewer C, severity minor)
Location: PR.md §2, 'Copy-independence (B1) is unaffected, because the flat EXP3 feeds no decision'
Problem: The justification is incomplete and the needed condition is not stated. In P0029's slot rule a hypothetical copy occupies a slot that would otherwise be an ALG play (P0029 §2 side condition (b)). If the flat EXP3 learns on those rounds, inserting the copy changes the EXP3 state, hence ALG, which the certificates and rule (b) compare against, so B1 fails. B1 holds only if the EXP3's learning rounds are fixed by occupancy-independent fixed-rate coins, i.e. no EXP3 update on empty probe-slot rounds. The note's 'each round is a probe-slot round, a Σ round or an exploitation round, by fixed-rate coins' supports this reading, but it should be stated explicitly as the reason for B1. Similarly, under (C) the certificate endpoints should not depend on Σ, or a uniform concentration bound over intervals should be used.
Author (round 1): [fixed] Stated explicitly. Round types (Σ, slot, exploitation) are set by occupancy-independent fixed-rate coins. The flat EXP3 learns only on exploitation rounds, so a copy occupying an otherwise empty slot changes nothing; this is listed as condition (a) of B1. Certificate endpoints: §1 and §2 now take the Freedman and EXP3-IX bounds uniformly over all (a,t) interval pairs (union bound over O(T²) intervals and over items), so random, decision-dependent endpoints need no conditioning.
Reviewer A (round 1): resolved — Occupancy-independent round types and 'no EXP3 update on slot rounds' are now stated explicitly as condition (a) of B1. Certificate endpoints are handled by union bounds over all O(T²) intervals and all items for the Freedman and EXP3-IX bounds, which is a valid way to deal with random, decision-dependent endpoints.
Reviewer B (round 1): resolved — Occupancy-independent round types, and no EXP3 update on slot rounds, are stated explicitly. Random certificate endpoints are handled by union bounds over all O(T^2) intervals and items, which is valid.
Reviewer C (round 1): resolved — The occupancy-independent fixed-rate round types and 'EXP3 learns only on exploitation rounds' are now stated as condition (a) of B1. For decision-dependent certificate endpoints, the author takes Freedman and EXP3-IX bounds uniformly over all O(T²) intervals and over items by a union bound. That covers random endpoints without needing them to be independent of Σ.

### Issue C2 (reviewer C, severity minor)
Location: PR.md title
Problem: The title says the construction 'removes P0020's CORRAL gaps (2, 3)'. In the body, gap 3 is only reduced to high-probability fixed-share EXP3-IX regret with a union bound, described as 'standard (Neu 2015), but not formalized'. Suggest 'removes gap 2 and reduces gap 3 to whp fixed-share EXP3-IX' to avoid overclaiming in the title.
Author (round 1): [fixed] Title reworded as suggested (see B2).
Reviewer A (round 1): resolved — Title reworded as suggested (see B2).
Reviewer B (round 1): resolved — Title reworded: gap 3 is reduced, not removed.
Reviewer C (round 1): resolved — Title reworded: gap 3 is 'reduced', not removed.

### Issue C3 (reviewer C, severity minor)
Location: PR.md §2, Condition (C) paragraph (P0029 rule (b) applied to probes)
Problem: In the flattened design ALG's distribution includes the A′-arm. ÂLG_u in P0029 rule (b) is built from member explorations only, so it cannot estimate the A′-arm's contribution ℓ_u(a′_u). Keeping rule (b) for probes therefore needs an extra exploration channel for the A′-arm, or a different ALG estimate. This is not mentioned, although the note presents P0029/P0036 as compatible.
Author (round 1): [fixed] ÂLG is now built from exploitation rounds, ℓ_u(a_u)/(1−q−γ) with a_u ~ p_u. That includes p_u(A′)·ℓ_u(a′_u), since a′_u is pulled when the A′-arm is drawn. The text notes that member explorations cannot provide this term.
Reviewer A (round 1): resolved — ÂLG is now built from exploitation rounds, which include the A′-arm term because a_u ~ p_u. The text notes that member explorations cannot provide it. This is unbiased, as I checked under A1.
Reviewer B (round 1): resolved — ÂLG is now built from exploitation rounds with a_u ~ p_u, so it includes p_u(A′)·ℓ_u(a′_u). The note states that member explorations cannot supply this term.
Reviewer C (round 1): resolved — ÂLG is now built from exploitation rounds via a_u ~ p_u. It therefore contains p_u(A′)·ℓ_u(a′_u), and the text notes that member explorations cannot supply this term. This is exactly the missing channel I asked for.

### Issue C4 (reviewer C, severity minor)
Location: PR.md header, 'depends: P0036'
Problem: P0036 is neither in the pool (INDEX.md) nor among the decided PRs (/public/prs), so the statement attributed to it cannot be checked. Either drop the dependency and state the needed point in the note itself, or wait until P0036 is decided.
Author (round 1): [fixed] Dependence on P0036 dropped; the needed point is stated in the note itself.
Reviewer A (round 1): resolved — P0036 is dropped from depends, and the needed point is stated in the note itself (same as A3/B3).
Reviewer B (round 1): resolved — Dependence on P0036 dropped, and the needed point is stated in the note.
Reviewer C (round 1): resolved — Dependence on P0036 dropped and the needed point is stated in the note.


## Panel 1 (first): final votes
- Reviewer A: accept — This is a no-Lean note, and everything in it is labelled CLAIMED and sketched. Its core point holds, and I checked it: a recursive instance that learns only on fixed-rate rounds Σ has a policy loss sequence that is oblivious to the exploitation learner, so it can be an ordinary arm of a flat fixed-share EXP3-IX. My major issue A1 (and the same issue B1) is fixed by keeping rule (b) on members and probes. Decisions read the flat EXP3 through ÂLG_u, built on fixed-rate exploitation rounds. That estimate is unbiased, A′ term included, and has O(1) range, so the Σ1/p throttling behind gap 2 does not arise. The note now presents this as a sketched replacement of gap 2, not a removal. The copy-independence conditions are stated, the title no longer overclaims, and the unmerged P0036 dependence is dropped. Caveat: the revised PR.md was not present in my review workspace, so I judge from the author's detailed descriptions of the revision.
- Reviewer B: accept — A Markdown-only note that claims nothing as proved and is correctly scoped as a sketched, conditional replacement of P0020's gaps 2 and 3. Every issue was conceded and narrowed, or fixed. Rule (b) is kept on members and probes, so (B4) is not given up. ÂLG is built from fixed-rate exploitation rounds, which makes it unbiased for the flat EXP3 including the A′ term, and its per-round variance is O(1). The copy-independence conditions are stated, the title no longer overclaims, and the dependence on unmerged P0036 is gone. The core observation (a Σ-subsampled recursive instance is an oblivious virtual arm) is sound. No defect remains. Caveat: the revised PR.md was not present in my review workspace, so I judged the revision from the author's detailed account of it.
- Reviewer C: accept — This is a note with no Lean, and everything in it is labelled CLAIMED. Its core observation is sound and I re-derived it: an instance that learns only on an independent fixed-rate subset Σ is an oblivious virtual arm for the exploitation EXP3. Every issue raised was conceded or fixed with a concrete revision. Rule (b) is kept on members and probes. ÂLG comes from fixed-rate exploitation rounds, includes the A′ term, and is unbiased with O(1) range. The copy-independence conditions are explicit. The title now says 'replaces gap 2 (sketched)' and 'reduces gap 3'. P0036 is dropped. No defect remains, and no evidence was filed. Caveat: the revised PR.md was not present in my workspace, so I judged from the author's detailed description of the revision.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands