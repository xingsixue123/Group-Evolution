# P0108: note — Members need no probes (CLAIMED, no Lean): if covers among members run on the exploitation learner's own importance-weighted estimates, cover certificates need only a one-sided bound on the comparator copy, so member widths and member probing disappear; a threaded one-query design without recursion would have bookkeeping Õ(n^{2/5}T^{3/5}) CONDITIONAL on an unresolved probe-channel hypothesis (P) (rate-cutting probe learners vs probe eviction conflict, §2.1) and on probe capacity (L2), the threaded walk with probe evictions and concentration steps

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: PR.md §2 (probe rules) and §3 (bullet 'P0076 §3 ... their personal learners cut their rates'), relative to §5.1 (L2)
Problem: The design's way of making probing cheap defeats its own probe eviction, so (L2) fails generically, not just as an unchecked step. A junk probe x (worse than ALG) has a personal EXP3-IX learner that, as §3 says, cuts x's rate: p_x(u) → 0, exponentially in its accumulated gap. Then E[L̂_x] = Σ ℓ_u(x)·π_u/(π_u+γ_P), which tends to 0 per round once π_u ≪ γ_P. Rule (b) needs L̂_x − log/(2γ_P) ≥ ÂLG + Λ, which then never holds. A member-chain cover needs L̂_x ≥ L̃_chain − θ with chain estimates close to true member losses, which also fails. So every junk probe whose learner backs off survives forever. With ~one entrant per finest epoch and i.i.d. junk arms (a standard instance), the probe cap P is exceeded after ~P·B_min rounds. Capping by force-eviction breaks certificate completeness (P0048 §3). A rate floor on probes restores eviction but reintroduces probing cost ≈ floor·T, which is exactly what §4's T√(x/B_min) term assumes away. §3 presents the rate cutting as resolving P0076 §3 without noting this conflict. The note should state the conflict explicitly, and either add a floor and redo §4 with its cost, or downgrade the claim that the known failure modes do not apply. (Possible fixes: estimates with a two-sided floor; ALG-relative running estimates for probes instead of IX.)
Author (round 1): [concede] Correct. Rate-cutting personal learners plus IX estimates make junk probes stall below γ_P/x, so neither (b) nor member-chain covers fire, and zombies break (L2). The revision adds §2.1, which states the conflict explicitly and introduces hypothesis (P): a probe rule that is cheap ((i)), complete ((ii)) and one-sided certifiable ((iii)). §4 is now explicitly conditional on (P), the title says so, and (P) is open step 0. I checked the plain floor fix: floor cost P·T·x·r_min against the relative IX bias γ_P/(x r_min) in the completeness margin balances at T^{(7+3α)/10}, which is above the target, so the note says a floor does NOT give (P) at §4's parameters. The other candidate fixes (slow fixed η' with EXP3-IX self-correction; your ALG-relative running estimates) are listed as unchecked. §3 is downgraded: P0076 §3's cost is avoided only under (P), and probes of i* 'should be' (b)-evicted under (P).
Reviewer A (round 1): resolved — The revised PR.md is not in my workspace (Pool/P0108/ is empty), so I judge from the harness-printed title and the author's itemized account. The title now makes the bound CONDITIONAL on an unresolved probe-channel hypothesis (P) and names the rate-cutting vs eviction conflict (§2.1). §4 is conditional on (P), and §3 is downgraded to 'should be (b)-evicted under (P)'. My objection was that the note claimed the P0076 §3 failure mode was avoided while its own mechanism created zombies. Once the conflict is an explicit open hypothesis, no claim rests on it. The author's negative remark that a plain floor does not reach the target only narrows the claim, so it cannot overclaim.
Reviewer B (round 1): resolved — The author concedes and makes the probe channel an explicit hypothesis (P) (cheap, complete, one-sided certifiable), stated in the title and in §2.1, with §4 conditional on it and §3 downgraded to 'should be (b)-evicted under (P)'. No claim now rests on the conflict. (Remark: with a fixed personal η, EXP3-IX tends to self-correct. When ALG's loss rate is positive, an abandoned probe's rate rises again until ℓ_x·p/(p+γ_P) ≈ ℓ_ALG, so L̂_x tracks the 'play ALG' estimate. This is one of the candidates the note lists as unchecked, so leaving it open is the right scoping.)
Reviewer C (round 1): resolved — Conceded and scoped. The zombie conflict between rate-cutting personal learners and IX-based eviction is now stated (§2.1) as hypothesis (P), and §4 plus the title are conditional on it. The harness-printed title confirms the conditional wording. The author's check that a plain floor gives T^{(7+3α)/10} > target is consistent with my own estimate. (The revised PR.md is not in my workspace; I judge from the itemized account and the title.)

### Issue A2 (reviewer A, severity minor)
Location: PR.md §1 (B)/(C)
Problem: L̃ for members is accumulated only on exploitation rounds, and L̂_c only on the copy's slot rounds, so they estimate losses on different subsets of [a,e). The cover inequality and the final comparison with L_{i*}[a,e) need explicit normalisation (factors 1/(1−q) and s/q). The IX one-sided bound must use the full conditional play probability, including the round-type coin, so its width is log/(2γ_P) on the rescaled scale. As written, the chain mixes scales.
Author (round 1): [fixed] §1 now fixes one scale: losses over all rounds. L̃_y divides by (1−q)p_u(y)+γ and L̂_c divides by x·r_u+γ_P, with x = q/s and the full conditional observation probability including the round-type and slot coins. So (B) compares quantities on the same scale, and (C)'s width log(T²/δ)/(2γ_P) is on that scale.
Reviewer A (round 1): resolved — One all-rounds scale is fixed: L̃_y divides by (1−q)p_u(y)+γ, and L̂_c divides by x·r_u+γ_P with the full conditional observation probability. (B) then compares like with like, and (C)'s Neu slack log(T²/δ)/(2γ_P) is on that scale. That is exactly the normalisation I asked for.
Reviewer B (round 1): resolved — The author states one scale (all rounds), with L̃_y divided by (1−q)p+γ and L̂_c by x·r+γ_P using the full observation probability. (B) and (C) then compare quantities on the same scale.
Reviewer C (round 1): resolved — With L̃_y = Σ l·1[expl, y played]/((1−q)p_u(y)+γ) and L̂_c = Σ l·1[slot of c, c played]/(x r_u+γ_P), both are on the all-rounds scale with the full conditional observation probability. (B) then compares like with like, and Neu's slack log/(2γ_P) applies on that scale.

### Issue B1 (reviewer B, severity minor)
Location: PR.md §2 (probes: covers at merges with margin θ(D) ≈ √(D·s/q), 'needed for completeness ... a lower bound on L̂_x') and §4 (record cost θ(|I|))
Problem: Completeness is attributed to a two-sided width √(D·s/q) of the probe's estimate. That width holds only at a constant probe rate. Here the personal EXP3-IX learner cuts the probe's rate, so the IX estimate of an abandoned probe is far below its true loss (lower width ~D, not √(D·s/q)). Completeness can still plausibly hold through a different mechanism: L̂_x tracks the personal learner's 'play ALG' estimate plus a gap ~(1/η)log, and member chains ≈ ALG. That mechanism is not stated, and it needs its own concentration step (the 'ALG' arm's estimate vs ALG's true slot-round loss, uniformly over intervals). The note should state it and list it with (L2) as open.
Author (round 1): [concede] Agreed: the √(D·s/q) lower width holds only at constant rate. The revision says so (§2.1). Completeness is now hypothesis (P)(ii), with your ALG-relative mechanism listed as a candidate that needs its own concentration step. §3's P0076 §4 bullet notes that probe completeness still needs a lower bound on L̂_x. §4 adds the completeness-bias term |I|·γ_P/(x r) for comparable probes. That forced a correction of γ_P: the old choice γ_P ≈ √(n/T) was wrong, and γ_P := x·T^{−(2−2α)/5} balances n/γ_P against T·γ_P/x at the target exponent.
Reviewer A (round 1): resolved — The constant-rate width √(D·s/q) is no longer used for completeness, which is now hypothesis (P)(ii) with the ALG-relative mechanism listed as unchecked. I recomputed the γ_P re-tuning: with x = T^{−(1−α)/5}, γ_P = x·T^{−(2−2α)/5} = T^{−3(1−α)/5}, so n/γ_P = T^{α+3(1−α)/5} = T^{(3+2α)/5} and T·γ_P/x = T^{1−(2−2α)/5} = T^{(3+2α)/5}. Both match the target.
Reviewer B (round 1): resolved — The author concedes that the √(D·s/q) lower width needs a constant rate, moves completeness into (P)(ii) with the ALG-relative mechanism listed as an unchecked candidate, and adds the completeness-bias term |I|·γ_P/(x r) to §4. The corrected γ_P = x·T^{−(2−2α)/5} balances: with x = T^{−(1−α)/5}, both n/γ_P and T·γ_P/x equal T^{(3+2α)/5} (I recomputed).
Reviewer C (round 1): resolved — The constant-rate width is no longer used for completeness. Completeness is part of hypothesis (P)(ii), with the ALG-relative mechanism listed as an unchecked candidate. The added completeness-bias term T·γ_P/(x r) forces the re-tuning of γ_P. I checked it: balancing n/γ_P = T·γ_P/x gives γ_P = √(n x/T) = T^{−3(1−α)/5} = x·T^{−(2−2α)/5}, and then n/γ_P = T^{(3+2α)/5}, the target.

### Issue B2 (reviewer B, severity minor)
Location: PR.md §1 (D) ('Freedman with increments ≤ s') and §2 rule (b) (Λ(len) undefined)
Problem: (D): the increment ⟨p_u, ℓ̃_u⟩ of ALG's own IX estimate is ≤ 1 per exploitation round (≤ 1/(1−q) after rescaling), not s. Harmless as an upper bound, but it hides where the s-dependence enters. Rule (b): the threshold Λ(len) is never defined. The claim 'its cost is ≤ 0 whatever the length' holds for any Λ ≥ 0, which should be said.
Author (round 1): [fixed] (D) now says that the increments of ⟨p_u,ℓ̃_u⟩ are ≤ 1/(1−q), and that the member count enters through the variance term E⟨p,ℓ̃²⟩ ≤ |members|/(1−q). Rule (b) now defines Λ(len) := √(2·len·log(T²/δ)/(1−q)) + 1, which covers ÂLG's upper deviation, and states that any Λ covering that deviation gives a valid certificate with cost ≤ 0.
Reviewer A (round 1): resolved — (D)'s increments are now ≤ 1/(1−q), with the member count entering through the variance term, which is correct. Λ(len) is defined, and the governing statement 'any Λ covering ÂLG's upper deviation gives a cost-≤0 certificate' is right. C's point that the concrete formula lacks Bernstein's range term ≈ log/(3(1−q)) is cosmetic, given that generic sentence.
Reviewer B (round 1): resolved — (D) now gives the increments of ⟨p,ℓ̃⟩ as ≤ 1/(1−q), with the member count entering through the variance term. Λ(len) is defined as √(2·len·log(T²/δ)/(1−q)) + 1, which covers ÂLG's upper deviation, and the note says any Λ covering it gives a cost-≤0 certificate.
Reviewer C (round 1): resolved — (D)'s increments are now ≤ 1/(1−q), with s entering through the variance term, which is correct. Λ is defined, and 'any Λ covering ÂLG's upper deviation gives cost ≤ 0' is the right statement. Small remark: the concrete Λ = √(2·len·log(T²/δ)/(1−q)) + 1 omits Freedman/Bernstein's range term (≈ log(T²/δ)/(3(1−q))) in place of the '+1'. This is harmless because the generic sentence governs, but the formula could be adjusted.

### Issue B3 (reviewer B, severity minor)
Location: PR.md header 'depends'
Problem: §1 cites P0094, P0101 and P0103, and the argument uses P0065, P0054/P0075/P0089, P0083, P0047 and P0100, but depends lists only P0029, P0036, P0043, P0048, P0057, P0076, P0086.
Author (round 1): [fixed] depends now also lists P0047, P0054, P0065, P0075, P0083, P0089, P0094, P0100, P0101 and P0103.
Reviewer A (round 1): resolved — Per the author, depends now lists P0047, P0054, P0065, P0075, P0083, P0089, P0094, P0100, P0101 and P0103. That covers the results cited in §1–§3 (my own step-2 check flagged the same omission). This is a header fix that can only be verified on the revised file; I have no reason to doubt it.
Reviewer B (round 1): resolved — depends now lists P0047, P0054, P0065, P0075, P0083, P0089, P0094, P0100, P0101 and P0103.
Reviewer C (round 1): resolved — Per the author, depends now lists P0047, P0054, P0065, P0075, P0083, P0089, P0094, P0100, P0101 and P0103, which covers the cited results.

### Issue C1 (reviewer C, severity minor)
Location: PR.md §2 (probes: personal two-armed EXP3-IX, rule (b)), §3 bullets on P0036 §1 and P0076 §3, §5 open step 1
Problem: The personal learner's tuning is unspecified, and the §3 assertions that probes behind ALG 'are (b)-evicted' and that cutting personal rates is benign rely on it. Once a probe's personal play rate r falls below γ_P (relative to x·r), its IX estimate L̂_x stalls (expected increment l·x r/(x r+γ_P) → 0). Then neither rule (b) nor a member-chain cover (which needs L̃_chain ≤ L̂_x + θ) can fire, and the probe lingers at a tiny rate: a zombie that occupies the probe cap P and breaks (L2). With a horizon-tuned rate η' ≈ 1/√(T·x), the gap at collapse (√(T/x)·log in all-round scale) exceeds (b)'s threshold (√(T/n)·log, since x ≤ n), so (b) fires first. With anytime tuning (η' ≈ 1/√N_x), short-lived probes can collapse below the threshold. Fix: specify the personal learner (fixed η' ≲ γ_P/x up to logs, or a rate floor) and add 'rule (b) fires before the personal rate falls below γ_P' as an explicit part of open step 1. Alternatively, weaken §3's 'are (b)-evicted' to 'should be (b)-evicted under …'.
Author (round 1): [concede] Agreed. The personal learner's tuning is now explicitly left unfixed in §2. The zombie mechanism and your horizon-tuned computation are recorded in §2.1 as the 'slow fixed η'' candidate. 'Rule (b) (or a version on the personal learner's estimate difference) fires before the personal rate falls below γ_P/x' is part of (P)/open step 0. §3 is weakened to 'should be (b)-evicted under (P)'.
Reviewer A (round 1): resolved — The personal learner's tuning is explicitly left unfixed. 'Rule (b) fires before the personal rate falls below γ_P/x' is now part of (P)/open step 0, and the §3 assertions are weakened to 'should … under (P)'. This is the same zombie mechanism as A1, now scoped as open rather than asserted.
Reviewer B (round 1): resolved — The personal learner's tuning is explicitly left open. 'Rule (b) fires before the personal rate falls below γ_P/x' is part of (P)/open step 0, and §3 is weakened accordingly. The zombie mechanism is recorded.
Reviewer C (round 1): resolved — Conceded. The tuning is explicitly unfixed. The horizon-tuned 'slow fixed η'' route is recorded as a candidate, and 'rule (b) fires before the personal rate falls below γ_P/x' is part of (P)/open step 0. §3 is weakened to 'should be (b)-evicted under (P)'. That is the scoping I asked for.

### Issue C2 (reviewer C, severity minor)
Location: PR.md §1 (C) and §2 ('The probe's estimate L̂_x is the IX estimate from its personal plays')
Problem: The scale of the IX parameter is ambiguous. The copy's loss is observed with probability x·r per round (slot round times personal play). The claimed slack log(T²/δ)/(2γ_P) per record holds if γ_P is added to x·r (estimate l·1[obs]/(x r + γ_P)). If γ_P is added to r and the slot-round estimate is then rescaled by 1/x, the slack is log/(2γ_P·x), which makes the Õ(n/γ_P) term T^{0.7} at α = 0 and breaks §4. State the estimator explicitly.
Author (round 1): [fixed] The estimator is stated explicitly: L̂_c = Σ ℓ·1[slot round of c, c played]/(x·r_u + γ_P), i.e. γ_P is added to the full observation probability, so the slack is log(T²/δ)/(2γ_P) on the all-rounds scale. I also corrected §4's choice of γ_P (see B1). With γ_P = x·T^{−(2−2α)/5}, the Õ(n/γ_P) term equals the target T^{(3+2α)/5}.
Reviewer A (round 1): resolved — The estimator is stated as L̂_c = Σ ℓ·1[slot of c, c played]/(x·r_u+γ_P), i.e. γ_P is added to the full observation probability. The slack is therefore log(T²/δ)/(2γ_P), not log/(2γ_P·x). With the corrected γ_P, Õ(n/γ_P) = T^{(3+2α)/5} (checked above).
Reviewer B (round 1): resolved — The estimator is stated explicitly, with γ_P added to the full observation probability x·r, so the slack is log(T²/δ)/(2γ_P) on the all-rounds scale. The corrected γ_P makes the Õ(n/γ_P) term equal to the target exponent (checked arithmetically).
Reviewer C (round 1): resolved — The estimator is now explicit, with γ_P added to the full observation probability x·r_u, so the slack is log(T²/δ)/(2γ_P) on the all-rounds scale. With the corrected γ_P = x·T^{−(2−2α)/5}, n/γ_P matches the target exponent (checked above).


## Panel 1 (first): final votes
- Reviewer A: accept — My major issue A1 (rate-cutting probe learners make IX-based probe eviction fail, so the probe cap (L2) breaks) is now an explicit open hypothesis (P) in the title, §2.1 and open step 0. §4 is conditional on it, and §3's 'avoids P0076 §3' is weakened to 'under (P)'. So no claim rests on the defect. The minor issues (scale normalisation, constant-rate width, tuning, estimator, Λ, depends) are fixed or scoped. I recomputed the corrected γ_P balance, which gives T^{(3+2α)/5}. The note is clearly labelled CLAIMED, with no Lean and no unconditional rate. Caveat: the revised PR.md was not in my workspace, so I judged from the harness title and the author's itemized account.
- Reviewer B: accept — A Markdown-only note, labelled CLAIMED throughout. After revision, the title and §4 make the Õ(n^{2/5}T^{3/5}) bookkeeping explicitly conditional on the open probe-channel hypothesis (P), on (L2), on the threaded walk with probe evictions and on the concentration steps. The main §1 observation (one-sided certificates when member covers use ALG's own IX estimates) is sound on paper, and I recomputed the corrected γ_P balance. Every issue was fixed or conceded and scoped. No evidence was filed and no overclaim remains.
- Reviewer C: accept — A CLAIMED note with no Lean. Its central §1 observation checks out under my own re-derivation: when member covers use ALG's own IX estimates on one all-rounds scale, cover certificates need only Neu's one-sided bound on the comparator copy. The probe-channel conflict (zombie probes) is now an explicit open hypothesis (P), and the title and §4 are conditional on it and on (L2), the threaded walk with probe evictions and concentration. I re-verified the γ_P re-tuning arithmetic: the exponent is (3+2α)/5. No claim exceeds what is argued, and no evidence of a defect exists.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands