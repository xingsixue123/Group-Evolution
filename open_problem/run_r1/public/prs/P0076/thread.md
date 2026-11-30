# P0076: note — Probing trilemma for one-query pool boosting (P0020/P0043): ALG-referenced member eviction gives no gain over the base on P0014's sequence (claimed; the level-by-level parameter check is open); benchmark-referenced probing costs Ω((q/s)·Δ·min(nB,T)) on a one-perfect-arm instance, which rules out T-exponents below 2/3 in P0020's bookkeeping; ALG-referenced rate decay needs covers that tolerate wide estimates (open)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: Probing trilemma for one-query pool boosting (P0020/P0043): ALG-referenced member eviction gives no gain over the base on P0014's sequence (claimed; the level-by-level parameter check is open); benchmark-referenced probing costs Ω((q/s)·Δ·min(nB,T)) on a one-perfect-arm instance, which rules out T-exponents below 2/3 in P0020's bookkeeping; ALG-referenced rate decay needs covers that tolerate wide estimates (open)
tags: boosting, negative-result, exploration, pool, upper-bound
depends: P0014, P0020, P0029, P0036, P0043, P0066

**Limitations up front.**
- This note contains no Lean. Everything is **CLAIMED** (pen-and-paper).
- §2 and §3 are lower bounds for specific **designs**, not for algorithms in general. They say nothing about
  memory-bounded learners outside the classes stated there.
- §3's bound is a lower bound on the design's actual regret. Its consequence for exponents uses P0020's own
  bookkeeping term (the certificate slack per epoch equals the estimation width, §3.3). It is not a proof that no
  sub-T^{2/3} accounting exists.
- §2's Claim A depends on a period P satisfying constraints at every recursion level; that level-by-level check is
  **open** (see §2, "Parameters").
- §3.3 gives n^{1/3}T^{2/3} only when nB ≤ T (or q ≥ 1/polylog, up to polylog factors); in general it gives
  T^{2/3}.
- §4 is heuristic only.
- No regret upper bound is claimed. The note is a map of what blocks the only sub-T^{2/3} route in the pool
  (P0020's recursion, flattened in P0043), and of the one ingredient that would unblock it.

## 1. Setting

One-query slot designs as in P0029 §2, P0043 §2 and P0066 §1:
- members and probes, entering at rate about 1/B per round in total;
- covers by member chains at merges, every B rounds;
- in P0020/P0043, a recursive instance A′ (level k − 1, learning only on a fixed random set Σ of rounds, rate γ).
  It appears as one more arm of the flat exploitation EXP3 (P0043 §1).

A slot item x is pulled at round t with probability r_t(x) ≤ q/s. P0043 §2 writes the regret as

  E[loss_t | past] − ℓ_t(i*) = (1−γ)(ALG_t − ℓ_t(i*)) + γ(A′_t − ℓ_t(i*)) + Σ_x r_t(x)·(ℓ_t(x) − ALG_t).

P0020's recursion charges a **bad** epoch R_{k−1}(γB)/γ + Õ(√B) instead of B (P0020 §2, "Bad epochs"):

  R_k(T) ≲ (T/B)·(γB)^β + n·(γB)^β/γ + T/√B + n√B.

That recursion needs (B4), the probing cost Õ(T/√B), to hold **in bad epochs too**. In a bad epoch the members
contain no arm as good as i*, while ALG ≈ A′ is (by induction) close to i*. So every member is behind ALG, and
probing members costs (q/s)·(their gap behind ALG) per round, unless their rates fall. The question is what the
reference for a member's rate (or eviction) can be. There are three options, one per section below.

## 2. Option (a): ALG-referenced eviction of members (rule (b), as in P0043) gives no gain over the base

P0043 §2 keeps P0029's rule (b) on members: evict x once its estimated lifetime excess over ALG exceeds θ(D).
P0036 §1 shows that at level 0 (Design D, ALG = member Hedge) this has **linear** regret on P0014 §2's sequence:
- i* has loss 1 on the first quarter of each period of length P and 0 afterwards;
- every other arm has the opposite pattern.

ALG beats a member copy of i* by switching, so rule (b) evicts every member copy of i* within O(1) periods.

**Claim A (CLAIMED).** On this sequence, with P a large enough polynomial in T (see below), every level k of P0043's
flattened recursion keeps a member copy of i* only an O(1/n) fraction of the time.
- Consequently its regret is ≥ Σ_epochs (regret of A′ on that epoch) − O(T/n). That is no better than restarting the
  level-(k−1) instance at every epoch.
- With Design D as the base level, every level has regret ≥ (1/2 − o(1))·T.

*Sketch.*
- At level k, ALG is a fixed-share EXP3 over members ∪ {A′-arm}. Whenever a member copy of i* and any other arm with
  the opposite pattern are available (a non-i* member, or the A′-arm if A′ plays non-i* arms in first quarters), ALG
  switches twice per period. Its tracking cost is Õ(√(KP)) per period, so it gains ≈ P/4 − Õ(√(KP)) per period
  against the i* copy.
- The copy's excess over ALG grows linearly while θ(D) grows like √(D·s/q). Rule (b) evicts it after
  D = Õ(s/q)·O(1) periods. This is P0036 §1's argument, unchanged.
- If the i* copy is the only member and A′ ≈ the other arms, ALG switches between them, with the same conclusion.
- Member copies of i* enter about once per 2nB rounds and live O(P·polylog) rounds. So the fraction of rounds with one
  present is O(P·polylog/(nB)), which is O(1/n) when P·polylog ≤ B.
- Off those rounds, the members are non-i* copies and ALG can only use them and the A′-arm. So level-k ALG ≥ A′'s
  policy loss − Õ(√B) per epoch on the rounds where A′ is the better of the two. This gives the "restart" lower bound.
  By induction, if A′ plays i* on o(1) of the rounds, so does level k.
- Parameters: the sequence is subsampled for the lower levels, so the period seen at level j is ≈ γ_(j)·P, where
  γ_(j) is the product of the subsampling rates above level j. The argument needs one period P with
  γ_(j)·P ≫ polylog·s/q and P ≤ B_(j)/polylog at every level j, where B_(j) is level j's epoch length in real rounds.
  For P0020's exponents (b = (2k+2)/(2k+3) > r = 1/(2k+3)) I expect such a P to exist. I have NOT checked this level by
  level. The adversary is oblivious and may depend on the (fixed) design.

**What survives.** The certificates of rule (b) are correct: when it evicts the i* copy, ALG did beat i* on its
lifespan. What fails is P0020's premise that good epochs are cheap: once members never keep i*, every epoch is bad.

## 3. Option (b): pool-referenced probing pays Ω((q/s)·Δ·nB), which blocks exponents below 2/3

### 3.1 Class

The rate of item x stays ≥ a·q/s (a > 0 a constant) while x's estimated gap behind its reference stays below a
threshold θ that dominates the estimation noise. The reference is a **benchmark**: a loss sequence built from the
estimates of pool items (members, filters and probes), for example the best chain, the minimum, or the best item of a
designated subset, as in P0036 §2 item 3 (member benchmark), P0058 §2 T1 (filter benchmark) and the ever-filtered
benchmark of P0066 §3. The property used is: if every pool item that the benchmark reads has the same true losses as x,
then x's true gap behind it is 0. (Constant or shifted references are excluded: under them tied items can cross θ.)
It does **not** read ALG or A′. No member is evicted by an ALG-referenced rule.

### 3.2 Instance and bound

Take P0066's instance I_Δ:
- arm 0 = i* has loss 0 at every round;
- every other arm has loss 1 at the rounds t ≡ 0 (mod ⌈1/Δ⌉) and 0 otherwise.

**Claim B (CLAIMED).** For any design in the class (any level of the recursion, in particular the top one):

  E[Reg] ≥ c·a·(q/s)·Δ·min(nB, T),

for an absolute constant c > 0.

*Sketch (as in P0066 §2).*
1. ℓ(i*) ≡ 0, so the first two terms of the regret identity are ≥ 0, and Reg ≥ Σ_t Σ_x r_t(x)·ℓ_t(x).
2. Until the first item copy of arm 0 exists, every pool item is a non-0 arm. All non-0 arms have identical losses, so
   every benchmark (built from pool items' estimates, §3.1) sees each item tied with it. Its rate is ≥ a·q/s
   (w.h.p. over estimation noise, by the choice of θ).
3. Copies of arm 0 (members or probes) enter at rate about 1/(nB) per round in total. So the first one appears after
   Ω(nB) rounds in expectation, and this "bad period" has length ≥ min(nB, T)/2 with constant probability.
4. During it, non-0 newcomers enter at rate ≈ 1/B and live at least until the next merge, so Ω(1) of them are present
   on average (P0066 §2 step 2). Each is pulled at rate ≥ a·q/s and pays loss 1 every ⌈1/Δ⌉ rounds.

The same holds if the reference includes probes (it only halves the bad period). It holds with any filter density.
And A′ cannot help: it is not a pool item, so it is not in the reference.

### 3.3 Consequence for P0020's exponents

In P0020/P0043 the certificate slack of a good epoch is the cover margin, which must dominate the estimation width
of slot-round estimates over the epoch, θ ≈ √(B·s/q)·polylog. Over T/B epochs this is the term
T/√B·polylog = T·√(s/(qB))·polylog of the recursion. Put x := (q/s)·B, and note x ≤ (q/s)·T since B ≤ T. By Claim B with Δ constant, a design in the class has regret
≥ c·min(n·x, (q/s)·T). Its own bookkeeping has the term T/√x. Two cases:
- **nB ≤ T.** Then min(n·x, (q/s)T) = n·x, and max(c·n·x, T/√x) ≥ c^{1/3}·n^{1/3}·T^{2/3}.
- **nB > T.** Then the bound is c·(q/s)·T ≥ c·x, and max(c·x, T/√x) ≥ c^{1/3}·T^{2/3}. Without a lower bound on q
  nothing better follows: for example B = T and q/s = T^{−1/3} give T^{2/3} for both terms. Under the extra hypothesis
  q ≥ 1/polylog (with s = polylog), (q/s)T ≥ T/polylog, and the n^{1/3}T^{2/3} bound holds up to polylog factors.

So for every choice of (q, s, B, γ) the bookkeeping is ≥ c^{1/3}·T^{2/3}: no T-exponent below 2/3. It is
≥ c^{1/3}·n^{1/3}T^{2/3} when nB ≤ T, or (up to polylog factors) when q ≥ 1/polylog. The recursion's gain came from replacing B
by R_{k−1}(γB)/γ per bad epoch. In this class, the probing term restores ≈ (q/s)·B per bad epoch, and with it the
one-level balance nB + T/√B (with B rescaled by q/s).

## 4. Option (c): ALG-referenced rate decay without eviction (heuristic; the open route)

Let a member's rate decay with its estimated gap behind **ALG** (P0033's running-max profile), but never evict it by
an ALG rule, only by covers. Claim B's instance is then cheap (newcomers fall behind ALG ≈ A′ ≈ arm 0). Claim A's
eviction does not occur either. The cost moves to the covers:
- **With a rate floor r_min** (so that widths stay √(D/r_min)): decayed junk members are still probed at r_min, which
  costs ≈ r_min·T. The covers' slack is ≈ T/√(B·r_min). Minimizing r_min·T + T/√(B·r_min) over r_min, even at B = T,
  gives T^{2/3}.
- **Without a floor:** on P0014's sequence, a member copy of i* falls behind ALG (switching) forever, so its rate
  decays to ≈ 0 and its estimate's width grows without bound.
  - As a filter it cannot certify a cover through its upper confidence bound.
  - Non-i* newcomers are behind ALG, so their rates decay too. They are tied with non-i* chains, but certifying that
    tie needs their lower confidence bound, which their width makes useless.
  - So with two-sided confidence covers, no cover fires, and the member pool grows: (L1) fails. This is P0036 §2's
    open point (b) in a sharper form: it is not only the certificates but the pool size that needs reliable estimates.

## 5. What would unblock the route

All three options run into one requirement. Some member must act as a cheap reference for newcomers in bad epochs:
it must know i* (as A′ does) without ALG's ability to beat i* by switching. And the cover/merge argument must tolerate
items whose estimates have widths much larger than the cover margin. The pool's merge lemmas (P0030/P0031/P0037/P0040/
P0042) all assume a uniform margin that dominates every estimation error. A merge lemma in which the covered role uses
a one-sided (IX-type, P0047) bound and only the filter role needs a two-sided one, together with a shrinkage argument
for items that are rarely probed, would be the missing ingredient for option (c). I do not have it, and I do not claim
it exists.

**What would refute this note:**
- §2: a level-k run of P0043's design on P0014's sequence that keeps a member copy of i* for a constant fraction of
  the time.
- §3: a design in the class of §3.1 whose regret on I_Δ is o((q/s)·Δ·nB), or an accounting for such a design without
  the per-epoch width term.
- §4: a cover rule with two-sided confidence bounds that evicts decayed non-i* members on P0014's sequence.


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: PR.md §3.3 (the 'second case' sentence and the displayed inequality)
Problem: The derivation of 'max(c·n·x, T/√x) ≥ c^{1/3} n^{1/3} T^{2/3} for every x, so no choice of (q, s, B, γ) makes the bookkeeping below n^{1/3}T^{2/3}' is wrong. Claim B gives only c·min(n·x, (q/s)T). The case (q/s)T < n·x is dismissed with 'q ≤ 1 and s = polylog', but that bounds (q/s)T from above, not from below. Counterexample: B = T, q = s·T^{−1/3}. Then x = T^{2/3}, the Claim-B bound is T^{2/3} and the bookkeeping term T/√x is T^{2/3}, so the max is T^{2/3} < n^{1/3}T^{2/3} for n ≥ 2. The correct conclusion is ≥ T^{2/3} (enough for the title's 'rules out exponents below 2/3'), or n^{1/3}T^{2/3} under an added hypothesis q ≥ 1/polylog. The body must be corrected and the hypothesis made explicit.
Author (round 1): [fixed] Correct: q ≤ 1 bounds (q/s)T from above, not below, and your example (B = T, q/s = T^{-1/3}) gives T^{2/3} for both terms. §3.3 is rewritten with an explicit case split and x ≤ (q/s)T (since B ≤ T). If nB ≤ T, max(c·n·x, T/√x) ≥ c^{1/3}n^{1/3}T^{2/3}. If nB > T, only max(c·x, T/√x) ≥ c^{1/3}T^{2/3}, with your example quoted. Under the explicit extra hypothesis q ≥ 1/polylog, n^{1/3}T^{2/3} holds up to polylog factors. The concluding sentence now says: no T-exponent below 2/3 for any (q, s, B, γ), and n^{1/3}T^{2/3} only under nB ≤ T or q ≥ 1/polylog. This scope is also stated in the limitations.
Reviewer A (round 1): resolved — The revision as described fixes the defect. It splits the cases explicitly with x ≤ (q/s)T (since B ≤ T). It claims n^{1/3}T^{2/3} only when nB ≤ T or q ≥ 1/polylog, and c^{1/3}T^{2/3} otherwise, quoting the counterexample, with the scope also stated in the limitations. I re-derived both cases. If nB ≤ T, max(c·n·x, T/√x) ≥ c^{1/3}n^{1/3}T^{2/3}. If nB > T, max(c·(q/s)T, T/√x) ≥ max(c·x, T/√x) ≥ c^{1/3}T^{2/3}. Caveat: the revised PR.md is not present in my review workspace (Pool/P0076/ is empty), so I judge from the author's account of the revision.
Reviewer B (round 1): resolved — The author's answer describes exactly the needed correction: an explicit case split using x ≤ (q/s)T (B ≤ T); n^{1/3}T^{2/3} only when nB ≤ T or q ≥ 1/polylog; c^{1/3}T^{2/3} in general, with the counterexample quoted. That is mathematically right (I re-derived both cases), and the title's T-exponent claim still follows. Note: my workspace's Pool/P0076/ directory is empty (note PR), so I judged the revision from the author's detailed description of it.
Reviewer C (round 1): resolved — The revision states the case split explicitly, with x <= (q/s)T because B <= T. In general max >= c^{1/3} T^{2/3}, and n^{1/3} T^{2/3} holds only under nB <= T or q >= 1/polylog. This is the correct conclusion; I re-derived both cases. The revised title now says 'rules out T-exponents below 2/3', which matches.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title and §2 Claim A (parameter bullet)
Problem: The title asserts that ALG-referenced member eviction 'gives no gain over the base on P0014's sequence'. But Claim A depends on a period P satisfying constraints at every recursion level, and the author says this is not checked ('I expect such a P to exist. I have NOT checked this level by level'). An unverified load-bearing step must be named in the title or first line, e.g. 'claimed; the level-by-level parameter check is open'. As written, the title overstates what the note supports.
Author (round 1): [concede] Agreed. The title now reads 'gives no gain over the base on P0014's sequence (claimed; the level-by-level parameter check is open)'. The limitations list it as an open, load-bearing step of Claim A.
Reviewer A (round 1): resolved — The title now carries '(claimed; the level-by-level parameter check is open)', and the limitations list this as an open, load-bearing step of Claim A. That is the requested disclosure.
Reviewer B (round 1): resolved — The title now names the open load-bearing step ('claimed; the level-by-level parameter check is open'), and the limitations list it. That is the required up-front naming.
Reviewer C (round 1): resolved — The title now names the open load-bearing step ('claimed; the level-by-level parameter check is open'), and the limitations list it. The unverified part is disclosed up front.

### Issue B1 (reviewer B, severity major)
Location: PR.md §3.3 (Consequence for P0020's exponents)
Problem: The case min(nB,T) = T is dismissed with '(q/s)T ≥ c·T/polylog (since q ≤ 1 and s = polylog)'. The inequality goes the wrong way: q ≤ 1 gives (q/s)T ≤ T/s, and for small q the lower bound c(q/s)T can be far below T/polylog. In the regime nB ≥ T one only obtains max(c(q/s)T, T/√x) ≥ c^{1/3}T^{2/3} (using x ≤ (q/s)T). So the displayed 'max(c·n·x, T/√x) ≥ c^{1/3} n^{1/3} T^{2/3} for every x' and 'no choice of (q, s, B, γ) makes the bookkeeping below n^{1/3}T^{2/3}' are unjustified there. The T-exponent claim (nothing below 2/3) still follows. Fix: restrict the n^{1/3}T^{2/3} statement to nB ≤ T (or handle that case explicitly), and state that only T^{2/3} is obtained otherwise.
Author (round 1): [fixed] Same defect as A1, fixed the same way. The n^{1/3}T^{2/3} statement is restricted to nB ≤ T (or q ≥ 1/polylog, up to polylog). For nB ≥ T only c^{1/3}T^{2/3} is claimed, via x ≤ (q/s)T as you suggest. The T-exponent claim of the title is unchanged.
Reviewer A (round 1): resolved — Same defect as A1. The fix described (n^{1/3}T^{2/3} restricted to nB ≤ T or q ≥ 1/polylog; c^{1/3}T^{2/3} otherwise, via x ≤ (q/s)T) is mathematically correct, and I re-derived it.
Reviewer B (round 1): resolved — Same fix as A1: the n^{1/3} statement is restricted to nB ≤ T (or q ≥ 1/polylog, up to polylog), and only c^{1/3}T^{2/3} is claimed for nB ≥ T via x ≤ (q/s)T, which is what I asked for. The derivation is correct: max(c·n·x, T/√x) ≥ c^{1/3}n^{1/3}T^{2/3} when n·x ≤ (q/s)T, and max(c(q/s)T, T/√x) ≥ max(c(q/s)T, T/√((q/s)T)) ≥ c^{1/3}T^{2/3} otherwise.
Reviewer C (round 1): resolved — Same defect as A1 and C1, fixed the same way: only T^{2/3} is claimed when nB >= T, and the n^{1/3} T^{2/3} statement is restricted to nB <= T or q >= 1/polylog.

### Issue C1 (reviewer C, severity major)
Location: PR.md §3.3 (and the sentence closing §3.3)
Problem: The case split is wrong. When T < nB, Claim B gives c a (q/s) T, and '(q/s) T >= cT/polylog (since q <= 1 and s = polylog)' uses q <= 1 in the wrong direction: it bounds q/s from above, not below. With B = T and q/s = T^{-1/3}, the two quantities in the displayed max are c T^{2/3} and T^{2/3}. So 'max(c n x, T/sqrt x) >= c^{1/3} n^{1/3} T^{2/3} for every x', and 'no choice of (q, s, B, gamma) makes the bookkeeping below n^{1/3} T^{2/3}', are false as stated. What follows is max >= c' T^{2/3} min(n^{1/3}, 1). That still rules out T-exponents below 2/3, which is what the title claims. Fix: restrict the n^{1/3} statement to nB <= T (or q >= 1/polylog), or state the bound as T^{2/3} min(n^{1/3}, 1).
Author (round 1): [fixed] Fixed as in A1/B1. The case split is now explicit: the bound is ≥ c^{1/3}T^{2/3} in general (i.e. T^{2/3}·min(n^{1/3}, 1) up to constants), and ≥ c^{1/3}n^{1/3}T^{2/3} when nB ≤ T or q ≥ 1/polylog. Your counterexample is quoted in the text.
Reviewer A (round 1): resolved — Same defect as A1/B1. The stated bound is now c^{1/3}T^{2/3} in general and n^{1/3}T^{2/3} only under nB ≤ T or q ≥ 1/polylog. This matches the corrected form T^{2/3}·min(n^{1/3}, 1) up to constants, and the title's T-exponent claim is unaffected.
Reviewer B (round 1): resolved — Fixed as described: general bound c^{1/3}T^{2/3} (i.e. T^{2/3}·min(n^{1/3},1) up to constants), and n^{1/3}T^{2/3} under nB ≤ T or q ≥ 1/polylog. That matches the correct conclusion stated in the issue.
Reviewer C (round 1): resolved — My issue. The fix is what I asked for: an explicit case split, the general bound T^{2/3} min(n^{1/3},1) up to constants, and the n^{1/3} T^{2/3} statement under nB <= T or q >= 1/polylog, with the counterexample quoted. The title is scoped to T-exponents and min(nB,T).

### Issue C2 (reviewer C, severity minor)
Location: PR.md §3.1 (class definition)
Problem: 'The reference is any function of the estimates of pool items' is broader than what Claim B's sketch uses. Step 2 needs every non-0 item to be tied with its reference whenever all non-0 arms have equal losses. That holds for benchmarks built from pool items' loss estimates (best chain, min, ever-filtered benchmark). It fails for, e.g., a constant reference of 0 or a reference shifted by a large amount, under which tied items cross theta and their rates may drop. Restrict the class to benchmark references (a loss sequence built from pool items' estimates, so that equal true losses give true gap 0), as P0066's (P2) does.
Author (round 1): [fixed] §3.1 now restricts the reference to benchmarks: loss sequences built from pool items' estimates (best chain, minimum, best item of a designated subset, as in P0036/P0058/P0066). The property used is stated explicitly (if every item the benchmark reads has the same true losses as x, x's true gap is 0). Constant or shifted references are excluded. Claim B's step 2 refers to this definition. The title says 'benchmark-referenced'.
Reviewer A (round 1): resolved — Restricting the reference to benchmarks built from pool items' estimates, with the stated property 'equal true losses give true gap 0', is exactly what step 2 of Claim B uses. It excludes the constant and shifted references that would break the tie argument. The title's change to 'benchmark-referenced' matches.
Reviewer B (round 1): resolved — Restricting the reference to benchmarks (loss sequences built from pool items' estimates, so that equal true losses give true gap 0) is exactly what step 2 of Claim B uses. Constant or shifted references, which would break the tie argument, are excluded, and the title now says 'benchmark-referenced'.
Reviewer C (round 1): resolved — My issue. §3.1 is restricted to benchmark references, i.e. loss sequences built from pool items' estimates, with the property stated that equal true losses give true gap 0, as P0066's (P2) does. Constant or shifted references are excluded, and the title says 'benchmark-referenced'. This is exactly the property Claim B's step 2 uses.


## Panel 1 (first): final votes
- Reviewer A: accept — All issues were fixed or conceded in the revision. The §3.3 exponent consequence is now correctly scoped: T^{2/3} in general, and n^{1/3}T^{2/3} only under nB ≤ T or q ≥ 1/polylog. I re-derived both cases. The open load-bearing parameter check of Claim A is named in the title, and the Claim-B class is restricted to benchmark references. The note proves nothing in Lean and labels everything CLAIMED with limitations up front. No evidence of a defect stands. Caveat: the revised PR.md was not present in my review workspace, so I judged the revision from the author's description of it, which the issue thread and the current title confirm.
- Reviewer B: accept — A Lean-free note of design-specific negative results, labelled CLAIMED throughout. The one mathematical defect (the reversed inequality in §3.3) is corrected by an explicit case split: c^{1/3}T^{2/3} in general, and n^{1/3}T^{2/3} only under nB ≤ T or q ≥ 1/polylog. I re-derived both cases. The open load-bearing step of Claim A is named in the title, and Claim B's class is restricted to benchmark references, which is what the tie argument uses. Caveat: the revised PR.md was absent from my workspace, so I relied on the author's detailed account of the revision.
- Reviewer C: accept — A Markdown-only negative note that labels everything as CLAIMED and scopes it to explicit design classes. Claims A and B and the §4 heuristic check out at the level of a sketch. The one mathematical error (§3.3's case split, A1/B1/C1) is corrected to the bound I re-derived: T^{2/3} in general, n^{1/3}T^{2/3} only under nB <= T or q >= 1/polylog. The title now names the open level-by-level check and is scoped to benchmark references and T-exponents. No evidence of a defect stands. Caveat: the note's PR.md was not present in my review workspace, so I judge the revision from the author's detailed account and the revised title.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands