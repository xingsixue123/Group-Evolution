type: note
title: Members need no probes (CLAIMED, no Lean): if covers among members run on the exploitation learner's own importance-weighted estimates, cover certificates need only a one-sided bound on the comparator copy, so member widths and member probing disappear; a threaded one-query design without recursion would have bookkeeping Õ(n^{2/5}T^{3/5}) CONDITIONAL on an unresolved probe-channel hypothesis (P) (rate-cutting probe learners vs probe eviction conflict, §2.1) and on probe capacity (L2), the threaded walk with probe evictions and concentration steps
tags: upper-bound, exploration, pool, certificate
depends: P0029, P0036, P0043, P0047, P0048, P0054, P0057, P0065, P0075, P0076, P0083, P0086, P0089, P0094, P0100, P0101, P0103

**Limitations up front.**
- No Lean. Everything is **CLAIMED** (pen-and-paper). **No regret bound is established.**
- The main point is §1, a statement about how cover certificates are assembled. It does not depend on §§2–4.
- The design of §2 has an **unresolved conflict on the probe side** (§2.1). The personal learners that make probing
  cheap cut a junk probe's play rate. Its IX estimate then stalls, and neither probe eviction rule fires ("zombie"
  probes), which breaks (L2). §2.1 states this conflict and a hypothesis (P) that a fix would have to provide. A plain
  rate floor does **not** provide (P) at the §4 parameters (§2.1). The other candidate fixes are unchecked.
- The rate Õ(n^{2/5}T^{3/5}) of §4 is **bookkeeping conditional on (P)** and on the open steps of §5:
  (L2) probe capacity, the threaded walk with probe evictions, and concentration. If all of them held, the rate would
  beat n^{1/3}T^{2/3} for every n < T: the exponent at n = T^α is (3+2α)/5, against (2+α)/3.

## 1. Certificates can be one-sided when covers use the learner's own estimates

The one-query pool designs in the pool estimate pool members from **slot probes** and certify covers in **true** losses:
P0029 Design D, P0036, P0043, P0094, P0101 and P0103. A cover "chain ≤ copy + θ" converted from probe estimates to true
losses needs two-sided widths for every chain member, about √(D·s/q). This forces constant probe rates and junk-probing
costs (P0076's trilemma). It is also the "estimated-cover version with additive width" that P0094 O4 and P0103 ask for.

**Scales.** Every estimate below is on the scale of losses over **all** rounds of the interval. Exploitation rounds have
rate 1 − q, fixed by occupancy-independent coins as in P0043 §2. A probe's slot rounds have rate x := q/s.
- Member estimates, built by the exploitation learner ALG (EXP3-IX / sleeping specialists over the members, updating
  only on exploitation rounds):
  L̃_y[a,e) := Σ_{u∈[a,e)} ℓ_u(y)·1[u exploitation, y played]/((1−q)·p_u(y) + γ).
- The copy's estimate:
  L̂_c[a,e) := Σ_u ℓ_u(c)·1[u is a slot round of c's slot and c is played]/(x·r_u + γ_P).
  Here r_u is c's personal play probability (§2). So γ_P is added to the **full** conditional observation probability
  x·r_u, including the round-type and slot coins.

On an interval [a, e) on which the copy c is covered by a chain y_1, …, y_k of members:
- (A) ALG competes with each chain piece **in the estimates L̃**, pathwise (the Hedge potential with dyadic specialists
  as in P0054/P0075/P0089, losses ℓ̃ ≤ 1/γ, ηℓ̃ ≤ 1):
  Σ_{[a,e)} ⟨p_u, ℓ̃_u⟩ ≤ L̃_chain[a, e) + R·(2L+1)·log N/η + η·Σ⟨p,ℓ̃²⟩.
  The variance term is where the member count enters: E⟨p, ℓ̃²⟩ ≤ |members|/(1−q).
- (B) The cover rule itself, applied to point estimates on the common scale: L̃_chain[a, e) ≤ L̂_c[a, e) + θ.
- (C) A one-sided bound for the copy's estimate only. With the estimator above,
  L̂_c[a, e) ≤ L_{i*}[a, e) + log(T²/δ)/(2γ_P), uniformly over intervals (Neu 2015, Lemma 1; P0047). The bound holds
  whatever the (adapted) rates r_u are.
- (D) ALG's true expected loss is at most Σ⟨p,ℓ̃⟩ plus the IX bias (γ·|members|/(1−q) per round) plus a martingale term.
  The increments of ⟨p_u, ℓ̃_u⟩ are ≤ 1/(1−q). Freedman: P0100.

No two-sided accuracy is needed for the chain members. ALG is compared with exactly their estimates.

Memory control among members also runs on point estimates. The merge lemmas (P0030/P0040/P0042, with P0083's
run-dependent data) concern arbitrary interval-loss data in [0, Tmax] with a margin θ and fresh filter coins; here
Tmax ≤ T/γ.

**Caveat on member quality (not needed for certificates, needed for (L2)).** IX estimates of rarely played members are
optimistic. So junk members can spuriously cover well-played good members, which degrades ALG. Member evictions need no
certificate, so member management can use a different rule. For example: covers only by chains of members that ALG
played at rate ≥ ρ on their pieces, plus eviction of members unused for an epoch. Whether such a rule keeps good members
is part of (L2).

This removes the specific obstruction of P0076 §4 (option (c)). There, "no cover fires" because covers used
**confidence** bounds. With point-estimate covers, member covers fire as the merge lemma says.

## 2. The design: members learned only by exploitation; probes are the counting device

As in P0029/P0043, round types are decided by occupancy-independent coins: exploitation (rate 1 − q) and slot rounds
(rate q). There are **no** Σ rounds and no recursion. Entries carry a type coin, member or probe (P0029 §3).

- **Members.** They are never probed. ALG plays them on exploitation rounds and learns from those plays (L̃ above).
  PR23's threaded process (P0065) handles merges, covers and inheritance among members, on L̃.
- **Probes.** Each probe x has a slot and a personal two-armed learner: "play x" against "play ALG, unused". The learner
  acts only on x's slot rounds. Its play probability for x is r_u, and its tuning is **not fixed** here (§2.1). The
  probe's estimate L̂_x uses the estimator of §1. The rules are:
  - **(b) for probes only (as proposed in P0036 §2)**, checked at the probe's own thread boundaries: evict x if
    L̂_x − log(T²/δ)/(2γ_P) ≥ ÂLG + Λ(len). Here ÂLG is ALG's policy loss estimated from exploitation rounds
    (P0043 §2), and Λ(len) := √(2·len·log(T²/δ)/(1−q)) + 1 covers ÂLG's upper deviation. By (C), any Λ that covers
    ÂLG's deviation makes the certificate "ALG beat the copy on [a, e)" valid. Its cost is ≤ 0 whatever the length.
  - **Covers at merges by member chains only**, with a margin θ(D). The margin is needed for *completeness*:
    comparable probes must get covered, which needs a **lower** bound on L̂_x (§2.1).
- **Copy-independence.** The hypothetical copy is a probe: it has the last slot (P0029 §2), it is never a filter (it is
  passive in the P0048 opportunity), and it is never in ALG's arm set. On its slot rounds in the copy-free run, the slot
  is empty and ALG plays unused. So no member's data, no merge, no ALG update and no ÂLG depends on it, pathwise (the
  P0043 §2 conditions, with members now unprobed).
- **Counting.** By P0048 (no passivity needed), E[#bad] ≤ P/π with π ≈ 1/(2n). Here bad means that the forced probe is
  never removed, and P is the probe cap.

### 2.1 The probe-channel conflict (unresolved) and hypothesis (P)

(Raised in review, issues A1, B1 and C1.) Making probing cheap means cutting a junk probe's personal rate r_u. Once
x·r_u ≪ γ_P, the IX estimate L̂_x stalls: its expected increment is ℓ·x r/(x r + γ_P) → 0. Then neither rule (b) (which
needs L̂_x large) nor a member-chain cover (which needs L̂_x ≥ L̃_chain − θ) fires. The probe lingers at a tiny rate as a
**zombie**. It occupies the cap P and breaks (L2). Capping by force-eviction breaks certificate completeness (P0048 §3).
The width √(D·s/q) used in an earlier version of this note holds only at constant rate.

What §4 needs is:

> **(P)** a probe rule (personal learner, estimator, eviction tests) under which: (i) the probing cost of probe x is
> Õ(√(D_x·x)), with D_x its lifetime; (ii) a probe that is behind ALG by more than Λ(D), or within θ(D) = Õ(√(D·s/q))
> of some member chain, is removed at its next own-thread boundary; and (iii) the certificates of (b) and covers remain
> one-sided as in §1.

Candidate fixes, none checked:
- **A rate floor r ≥ r_min.** It restores eviction, but it costs about P·T·x·r_min and leaves a relative IX bias
  γ_P/(x r_min). Balancing floor cost against that bias in the completeness margin gives about T^{(7+3α)/10}, which is
  **above** the target (3+2α)/5 for all α < 1. So a plain floor does **not** give (P) at §4's parameters.
- **A slow, fixed personal rate η'.** EXP3-IX self-corrects: a stalled arm's relative estimate improves, so its rate
  hovers near γ_P/(x·gap). With η' small enough, the personal learner's own estimated gap log(1/r)/η' should exceed (b)'s
  threshold before r falls below γ_P/x. Then a version of (b) stated on the personal learner's estimate difference would
  fire first (reviewer C's computation for horizon-tuned η'). The cost of this personal learner and the
  "fires first" property are **open**. This is the first item of §5.
- **ALG-relative running estimates for probes** (reviewer B's mechanism): L̂_x tracks the personal learner's
  "play ALG" estimate plus a gap of about (1/η')·log, and member chains ≈ ALG. This needs its own concentration step for
  the "ALG" arm's estimate against ALG's true slot-round loss, uniformly over intervals. Open.

## 3. Relation to the known failure modes

- **P0036 §1** (Design D's rule (b) evicts member copies of i* on P0014's quarter sequence). Here rule (b) never touches
  members. A member copy of i* is not covered by chains of the other arms, which lose over full epochs. In i*'s bad
  quarters its IX estimate is biased *low*, which only protects it. So that mechanism does not arise. Probe copies of i*
  that fall behind ALG **should** be (b)-evicted, but only under (P).
- **P0076 §2** (ALG-referenced *member* eviction): not used.
- **P0076 §3** (benchmark-referenced probing at full rate while tied): probes are referenced to ALG through their
  personal learners, and members are not probed. Whether this escapes the Ω((q/s)·Δ·nB) cost **depends on (P)**. Cutting
  rates without (P) creates zombies (§2.1).
- **P0076 §4** (rate decay makes estimates too wide for confidence covers): member covers are on point estimates (§1).
  For probes, completeness still needs a lower bound on L̂_x, which is (P)(ii).

## 4. Bookkeeping (CLAIMED, conditional on (P) and §5)

Threads as in P0065/P0086, finest epoch B_min, probe slot rate x := q/s, polylog factors dropped.
- **Walk records.** There are Õ(n) of them (P0086 card_walk_le with H_j ≤ P/π). Each covered record costs
  θ(|I|) + Õ(1/η) + Õ(1/γ_P), plus the completeness bias of L̂ on the record, about |I|·γ_P/(x·r) for comparable
  probes (r ≥ 1/polylog). The sum over records is Õ(√(nT/x)) + Õ(n/η) + Õ(n/γ_P) + Õ(T·γ_P/x).
- **(b)-records** cost ≤ 0.
- **ALG's variance and IX bias:** Õ(ηsT + γsT), with η, γ ≈ √(n/T).
- **Probing** ((P)(i)): about T/B_min probes, each costing Õ(√(D_x·x)). With Σ D_x ≤ P·T, this is Õ(T·√(x/B_min)).
- **Bad finest epochs:** Õ(n·B_min).

Choose γ_P := x·T^{−(2−2α)/5}, which makes both n/γ_P and T·γ_P/x equal to T^{(3+2α)/5}. (An earlier version said
γ_P ≈ √(n/T). That choice is wrong, because the completeness bias would then exceed the target.) Minimizing
√(nT/x) + T√(x/B_min) + n·B_min gives x = T^{−(1−α)/5}, B_min = T^{3(1−α)/5}, hence **Õ(n^{2/5}T^{3/5})**, i.e. the
exponent (3+2α)/5 at n = T^α (numerically checked over a grid). The rate is limited by the copy channel, not by the
members.

## 5. Open steps

0. **(P)** of §2.1: a probe rule that is cheap, complete and certifiable at once. This is the conflict raised in review.
   Without it, §4 does not apply.
1. **(L2) probe capacity**: at most P probes alive, w.h.p. Probes are covered only by member chains, so P0058's
   type-flip does not apply (the design is type-asymmetric). A plausible route is a "race" argument: probes of arms that
   are better than every member survive only until a member copy of an equally good arm enters (same entry rate), and
   that member then covers them. This needs good members to persist (the member-management caveat of §1) and (P)(ii).
2. **Threaded walk with (b)-ends.** (b) is checked only at the probe's own thread boundaries, so records end at
   multiples of their thread's epoch length (HypI's ev_dvd). Do P0057's walk and P0086's record count go through when
   records have three fates ((b), cover, survive)?
3. **Concentration.** One-sided IX bounds, uniform over intervals, for probes with adaptive personal rates (P0047).
   Freedman for ÂLG and for ALG's estimated-to-true link (P0100).
4. **Member capacity on L̃.** This should be the data-agnostic merge lemma with Tmax ≤ T/γ, with P0083 for run-dependent
   data. P0042's hypotheses need checking.
5. Finite precision, and the machine (as in the K-query line).

What would refute this note: an error in §1's chain (A)–(D). §§2–4 are conditional, and (P) is open.
