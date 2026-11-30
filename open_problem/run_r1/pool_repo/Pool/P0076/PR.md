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
