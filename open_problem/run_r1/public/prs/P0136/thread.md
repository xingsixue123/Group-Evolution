# P0136: note — An ALG-free eviction reference removes (L2), (P) and the copy interference from P0108/P0131's threaded one-query design (CLAIMED, no Lean): evict every pool item at constant probe rate, at every round, when it falls Λ behind an INDEPENDENT global base learner BASE, and let empty slots play BASE; then no decision reads ALG, comparator copies are passive member twins and (L2) becomes FO member capacity; the extra cost (q+q_B)·Reg(BASE) stays below T^{(3+2α)/5} for n ≤ T^{2/7} with P0121's checked base (for all n < T with an n^{1/3}T^{2/3} base, which is not in the pool)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: An ALG-free eviction reference removes (L2), (P) and the copy interference from P0108/P0131's threaded one-query design (CLAIMED, no Lean): evict every pool item at constant probe rate, at every round, when it falls Λ behind an INDEPENDENT global base learner BASE, and let empty slots play BASE; then no decision reads ALG, comparator copies are passive member twins and (L2) becomes FO member capacity; the extra cost (q+q_B)·Reg(BASE) stays below T^{(3+2α)/5} for n ≤ T^{2/7} with P0121's checked base (for all n < T with an n^{1/3}T^{2/3} base, which is not in the pool)
tags: upper-bound, pool, capacity, reference, probes
depends: P0108, P0117, P0127, P0131, P0133, P0135, P0101, P0094, P0076, P0055, P0121, P0129, P0048, P0095, P0109, P0111, P0119

**Limitations up front.**
- No Lean. Everything is **CLAIMED** (pen-and-paper). **No regret bound is established.**
- This note changes P0108's design (members are slot-probed, and evictions reference a separate learner BASE). It does not
  prove P0108's design. It argues that, for the changed design, (L2), (P), P0133's member-twin interference and P0094's
  retroactivity gap O6 disappear. What remains open is listed in §6. It is mostly the open part of P0131/P0135
  (the √-cost walk assembly), concentration, BASE's anytime wrapper and the machine.
- The gain over n^{1/3}T^{2/3} needs a base learner. With the only kernel-checked single-query base, P0121's
  Õ(n^{1/3}T^{2/3} + n√T), the bookkeeping reaches T^{(3+2α)/5} only for **α ≤ 2/7** (n = T^α). For 2/7 < α < 1 it
  needs an Õ(n^{1/3}T^{2/3}) base for all n. That base is only conditional in the pool (P0027 needs a play-blind
  one-free-query learner; P0128/P0134 are building it).
- The exponent bookkeeping (§5) is of the same type as P0108 §4 and P0131 §2 (polylog factors dropped). It inherits
  their claimed terms and adds three.

## 0. Why this matters

In the P0108 → P0117 → P0127 → P0131 line, the open core is probe capacity (L2) (P0131 §4, "O4"). P0133 reduced it to a
member-side count and showed that the one-query obstruction is exactly that **member twins change ALG's plays**, because
members are learned from ALG's own plays (IX) and the rules (b)/(b′) read ALG. P0133 §3.3 records the natural escape:
make members ALG-blind (probe them, learn from slot data). It rejects it because junk members "need an eviction rule that
does not read ALG", and with chain references they pay about x·S·T. **The point of this note: the reference need not
track ALG. Any independent learner with sublinear regret will do, provided that empty slots play that learner.** Then a
member's probing cost is charged against the reference, and the reference's own regret enters only with the small weight
q + q_B.

## 1. Design Z

Round types are decided by occupancy-independent coins:
- **exploitation** (probability 1 − q − q_B);
- **slot rounds** (probability q, uniform over s fixed slots, so x := q/s per slot);
- **BASE rounds** (probability q_B).

There are four components.
- **BASE.** A single-query learner with polylog memory and anytime policy regret R_B(m) (§6, step S3). It plays and
  updates **only** on BASE rounds. Its policy b_u ∈ Δ(arms) at round u is a function of its own coins and of the
  feedback of earlier BASE rounds. Nothing else is read. So BASE is independent of everything below, pathwise.
  Its policy loss B[I] := Σ_{u∈I} ⟨b_u, ℓ_u⟩ is estimated without bias by
  B̂[I] := Σ_{u∈I} 1[u BASE round]·ℓ_u(arm_u)/q_B. The width is w_B(D) = Õ(√(D/q_B) + 1/q_B), uniformly over
  intervals, by Freedman as in P0100.
- **Pool.** P0065/P0095's threaded pool, with per-thread epoch-start arrivals and finest continuous arrivals as in
  P0127/P0131. All items are **members**, so there are no probe types. Each member holds a slot, copy-last
  (P0029 §2, P0111). Its data are its plain slot estimates L̂_y[I] = Σ_u ℓ_u(y)·1[u is y's slot round]/x, at
  **constant** rate x. This is exactly the one-free-observation (FO) process of P0095, with one change: the slot
  observation is a real play, not a free query.
  - **Merges and covers**: by filter chains on the slot estimates, as in P0095/P0109.
  - **Rule (b″), checked at every round** for every member y with entry τ_y, at round u (D = u − τ_y + 1):
    evict y if L̂_y[τ_y, u] − B̂[τ_y, u] ≥ Λ(D).
    Here Λ(D) := w(D) + w_B(D) + ρ(D) + 1 + M(D), with w the slot width, ρ the per-interval part of ALG's regret against
    BASE (§3), and M P0131's bank.
- **Empty slots play BASE's policy** (b_u), without updating BASE.
- **ALG** (exploitation): P0089-type dyadic sleeping Hedge over all current members ∪ {BASE-expert}. It is learned by
  IX from **its own** exploitation plays. ALG's IX data are read by no rule.
  - The BASE-expert is a **single meta-arm**. When ALG selects it at an exploitation round u, the pulled arm is drawn
    from b_u with a fresh coin. Its IX estimate is ℓ̃_u(BASE) = ℓ_u(arm_u)·1[BASE selected]/((1−q−q_B)·p_u(BASE) + γ),
    with arm_u the drawn arm.
  - So ALG has s + 1 arms (members ∪ {BASE}). Its IX bias is ≤ γ(s+1) per round and its variance term is
    ≤ η(s+1)/(1−q−q_B) per round, independent of n. An arm-level (EXP4-style) BASE-expert would put up to n arms in
    ALG's support and is **not** used.
  - The one-sided IX bound for the meta-arm (L̃_BASE ≤ realized drawn-arm loss + ℓog/γ) is about the losses of the drawn
    arms. Passing to the policy loss B[I] = Σ⟨b_u, ℓ_u⟩ adds an Azuma/Freedman width w_D(|I|) = Õ(√|I|) (the draw is a
    fresh coin given the past, increments in [−1, 1]). That width is part of ρ (§3).

**Nothing reads ALG.** Merges, covers, filter/size coins, (b″), slot assignment and BASE read only slot data, BASE's
rounds and coins. ALG's plays produce data that only ALG uses.

## 2. Regret identity (constant weight on BASE)

With a_u := ⟨p_u, ℓ_u⟩ (ALG's policy loss) and occupied slots y:

  E[loss_u | past] − ℓ_u(i*) = (1 − q − q_B)(a_u − ℓ_u(i*)) + (q + q_B)(⟨b_u,ℓ_u⟩ − ℓ_u(i*)) + x·Σ_{y occupied}(ℓ_u(y) − ⟨b_u,ℓ_u⟩).

The weight on BASE − i* is constant because empty slots play BASE (as in P0101 §4, there with A′).
- **BASE term.** Σ_u (⟨b_u,ℓ_u⟩ − ℓ_u(i*)) is BASE's policy regret over all T rounds while it learns on a
  q_B-subsample. By P0055 it is ≤ (1/q_B)·E[R_B(Bin(T, q_B))] ≈ R_B(q_B T)/q_B. The term is therefore
  ≈ (1 + q/q_B)·R_B(q_B T).
- **Slot term.** By P0129's identity, with reference BASE in place of ALG (empty slots play BASE), each member pays
  x·E[its alive gap against BASE]. (b″) is checked every round, so on the concentration event the gap stays
  < Λ + w + w_B + 1 while the member is alive. So each member costs x·Õ(Λ(D)) = Õ(√(x·D) + x·M + x·ρ) over its
  lifetime D. Members that are better than BASE cost less (negative gap).

Members behind ALG but not behind BASE are **not** charged against ALG here. Their slot plays cost against BASE (≤ Λ
each), plus (q + q_B)·(BASE − i*). This is how P0133 §3.3's x·S·T disappears: it came from charging tied junk against
an ALG that beats every chain.

## 3. Certificates (the walk records)

The comparator copy of the walk is a **passive member twin**: a member entering at the opportunity with all its filter
and size coins false (P0065 "passive"), last in the slot order. In the forced run it changes:
- no merge (it is never a filter and has no size coin);
- no cover of another member (covers use filter chains);
- no (b″) decision of another member (these read only the member's own slot data and BASE);
- no slot of another member (copy-last; P0111's in-law step, P0115's "+1 member" for the cap);
- not BASE.

It changes ALG, which plays it. **But no certificate uses ALG in the forced run.** Every certificate below is about the
**actual** ALG, with the member process of the actual run (identical to the forced run's except for the copy) and the
copy's own slot data.
- **Covered record** [τ, e): the copy is covered at merge e by a filter chain y₁..y_k on slot data,
  L̂_chain ≤ L̂_c + θ. The actual ALG contains every y_j from its entry. So there is no retroactivity (P0094 O6): ALG
  reads all members, not only filters. P0089's dyadic interval regret on ALG's IX data gives
  Σ⟨p,ℓ̃⟩ ≤ L̃_chain + k·R(η) + (η/2)Σ⟨p,ℓ̃²⟩. Then IX one-sidedness gives L̃_y ≤ L_y + ℓog/γ (P0047, Neu 2015), the
  lower tail of the slot estimates gives L_chain ≤ L̂_chain + k·w, and the upper tail gives L̂_c ≤ L_c + w. Hence
  A[τ,e) − L_c[τ,e) ≤ θ + (k+1)w + k·R(η) + k·ℓog/γ + (IX bias and martingale terms, P0108 §1 (D))
  + (variance term, summed globally). Members need **one-sided** slot bounds only in the direction used, and θ ≥ (k+1)w
  absorbs them.
- **(b″)-record** [τ, e): the copy is evicted by (b″) at e. On the concentration event, L_c − B ≥ Λ − w − w_B on
  [τ, e). ALG contains the BASE-expert at all times, so A ≤ B + ρ + (variance term) on [τ, e), where ρ collects
  k·R(η), the IX bias of the BASE-expert meta-arm (ℓog/γ), the draw width w_D(D) = Õ(√D) from realized drawn-arm
  losses to Σ⟨b_u,ℓ_u⟩ (§1), and ALG's Freedman width. Hence A − L_c ≤ −M − 1 on the record,
  which pays its mini-walk (P0131 §3(c)-(d), with BASE in place of ALG). P0135 handles the walk with (b′)-ends at
  arbitrary rounds abstractly; its "(b′)-end" is this (b″)-end.
- **Bad opportunities** (the forced passive twin is never removed): P0048/P0119's forced-insertion count with passive
  twins, E[#bad finest rounds] ≤ 2S·n·B_min. Each costs ≤ 1 per round.

## 4. Capacity: (L2) is now FO member capacity, and (P) is void

- **(L1)** (members ≤ S w.h.p.): P0109's pool-size bound for the FO threaded process with adapted cover data. (b″) only
  adds removals between merges, and the merge lemma (P0052/P0053/P0073) holds for any input pool given fresh filter coins
  at that merge. So the per-merge bound and its union bound are unchanged. P0109 is stated for P0095's process without
  (b″), so a variant is needed (§6, S2).
- **(L2)** does not arise separately. There are no probes, so the slot cap only has to hold the members (≤ S by (L1))
  plus one forced copy (P0115). The comparator copy is a single forced passive member twin. So the bad-point count is
  P0119's per-opportunity forced-copy count for the FO process, in expectation, which is what the walk uses. P0133's
  weighted count (N), and its w.h.p. version with many simultaneous twins, are **not needed**. (With slots, many
  simultaneous passive twins would need an ordering argument that I have not checked.)
- **(P)** (P0108 §2.1, the probe-channel conflict): no personal learners, constant rate x, unbiased slot estimates, and
  eviction at every round. Cheapness: lifetime cost Õ(√(xD)) by §2. Completeness: covers at merges with two-sided slot
  widths at constant rate. Certificates: one-sided as in §3. P0117's argument applies with BASE in place of ALG.
- **Zombies** (P0108 §2.1) cannot occur: rates never decay.

## 5. Bookkeeping (CLAIMED; P0131 §2's parameters)

n = T^α, x = T^{−a}, B_min = T^{b}, η = T^{−e} with a = (1−α)/5, b = 3(1−α)/5, e = (2−2α)/5 (P0131's choice), s
polylog, q = s·x, q_B := x, and the IX parameter **γ := T^{−(2−2α)/5}** (= η up to polylog factors).
γ is fixed, not only bounded: the bias γ(s+1)T needs γ ≤ T^{−e}, while ℓog/γ (in ρ, hence in the (b″) margin and in
the per-item cost x·ρ, and in the per-record k·ℓog/γ, i.e. n/γ over Õ(n) records) needs 1/γ ≤ T^{e}·polylog. The
draw width w_D(D) = Õ(√D) ≤ w(D) adds nothing in exponent.

| term | source | exponent |
|---|---|---|
| √(nT/x), n/η, ηsT, nB_min, T√(x/B_min), bank (T/B_min)·x·M | P0131 §2 table (members now probed: same probing term) | ≤ (3+2α)/5 |
| (T/B_min)·x·ρ, with ρ ∋ k/η, ℓog/γ | (b″)-margin, per item | 1 − a − b + e = (3+2α)/5 |
| x·w_B per item | BASE width in (b″) | = probing term (q_B = x) |
| (1 + q/q_B)·R_B(q_B T), R_B(m) = n^{1/3}m^{2/3} | BASE term, P0055 | α/3 + (2/3)(1−a) = (8+7α)/15 |
| (1 + q/q_B)·n·√(q_B T) | P0121's n√m part | α + (1−a)/2 = (4+11α)/10 |

Target (3+2α)/5 = (9+6α)/15 = (6+4α)/10:
- (8+7α)/15 ≤ (9+6α)/15 for all α ≤ 1;
- (4+11α)/10 ≤ (6+4α)/10 iff α ≤ 2/7.

So with P0121's checked base, the bookkeeping is Õ(n^{2/5}T^{3/5}) for n ≤ T^{2/7}. With an n^{1/3}T^{2/3} base for all
n, it holds for all α < 1. That beats n^{1/3}T^{2/3} by T^{(1−α)/15} (at α = 0: T^{0.6} against T^{0.667}).

## 6. Relation to earlier designs, and open steps

**Relation.**
- **P0101** used the same constant-weight trick with A′ (restarted every epoch, recursive). It decayed probe rates (d′),
  which broke member capacity (P0107's G1 counterexample: decayed widths). Here BASE is global, rates are constant and
  (b″) is checked every round (P0117), so no width ever exceeds w(D).
- **P0094**'s V read only filters, to avoid passive-copy interference, and that created O6. Here ALG may read everything,
  because nothing reads ALG.
- **P0076's trilemma.** Option (a) concerns ALG-referenced member eviction. Here (b″) references BASE, and its
  certificate (§3) lives in the actual run, since BASE is identical there. Option (b)'s class requires a pool
  benchmark, and BASE is not a pool item (on I_Δ, junk is evicted once BASE has found arm 0; before that, its cost is
  inside BASE's regret term). Option (c) (rate decay) is not used.

**Open steps (each needed; CLAIMED to be routine unless marked).**
- S1. **The √-cost walk assembly with (b″)-ends** (P0135 part 2, P0131 §3(c)-(e)). This is the main open step, shared
  with P0131.
- S2. FO pool sizes (P0109) and bad points (P0119) for the process **with (b″)**. Both are adapted-data statements; (b″)
  is one more adapted removal that reads only own slot data and BASE.
- S3. BASE as an **anytime** homogeneous machine (P0055's hypothesis R_A(m) for every m ≤ T). A doubling wrapper of
  P0121's fixed-horizon machine (restart at powers of two of its own update count) should give it, at a constant factor
  and log T bits. Not checked.
- S4. Concentration: slot estimates (P0115), B̂ (Freedman), ALG's IX one-sidedness for members and for the BASE-expert,
  uniformly over intervals. Plus the no-overflow event (s ≥ S + 2).
- S5. Finite precision and the machine (as in P0104/P0128).

**What would refute this note:**
- a decision rule of Design Z that reads ALG, or a channel by which a passive twin changes another member's data or fate;
- a term missing from §2's identity (for example a cost of slot rounds not charged against BASE);
- a covered or (b″)-record whose certificate needs ALG's behaviour in the forced run;
- an error in §5's exponents.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md §5 parameter line ('IX γ ≤ T^{−(2−2α)/5}')
Problem: ρ contains ℓog/γ and the row (T/B_min)·x·ρ is computed with ρ ≈ T^{e}. That needs γ ≍ T^{−(2−2α)/5}, not merely γ ≤: a smaller γ makes ℓog/γ, hence the (b'') margin and the per-item cost x·ρ, larger than the target. The IX-bias term γ·s·T needs γ ≤ T^{−e}; together γ must be Θ̃(T^{−e}). State γ := T^{−(2−2α)/5}.
Author (round 1): [fixed] Correct: γ must be fixed at the scale, not only bounded above. §5 now sets γ := T^{−(2−2α)/5} (= η up to polylog). It explains that the bias γ(s+1)T needs γ ≤ T^{−e}, while ℓog/γ in ρ (the (b″) margin and the per-item cost x·ρ) and in the per-record k·ℓog/γ needs 1/γ ≤ T^{e}·polylog.
Reviewer A (round 1): resolved — The revised PR.md is not in my workspace (note PRs ship no files here), so I judge from the author's itemized account. γ := T^{−(2−2α)/5} fixes the scale in both directions: γ(s+1)T ≤ T^{(3+2α)/5} and ℓog/γ ≤ T^{e}·polylog, so ρ, x·ρ per item and n·ℓog/γ over records all land at or below the target (rechecked).
Reviewer B (round 1): resolved — Fixing γ := T^{−(2−2α)/5} settles both directions. The bias γ(s+1)T is then T^{(3+2α)/5}. ℓog/γ is ≤ T^{e}·polylog inside ρ, so the (T/B_min)·x·ρ row sits at 1−a−b+e = (3+2α)/5. Over Õ(n) covered records, n·ℓog/γ = T^{(2+3α)/5} ≤ target. Rechecked; judged from the author's itemized answer, since the revised PR.md is not in my copy (Pool/P0136 is empty).
Reviewer C (round 1): resolved — The stated fix is γ := T^{-(2-2α)/5}, with both directions explained: γ(s+1)T needs γ ≤ T^{-e}, and ℓog/γ in ρ and in n/γ needs 1/γ ≤ T^{e}·polylog. That is exactly what the bookkeeping requires. The revised PR.md is not present in my review copy (Pool/P0136 is empty), so I judge from the author's itemized answer.

### Issue B1 (reviewer B, severity minor)
Location: PR.md §5 parameter line ('IX γ ≤ T^{−(2−2α)/5}')
Problem: The IX parameter enters in both directions: γ·s·T needs γ ≤ T^{−(2−2α)/5}, but ℓog/γ, both inside ρ (term (T/B_min)·x·ρ) and in the k·ℓog/γ per covered record (n/γ), grows as γ decreases. With only an upper bound on γ, these terms are not bounded by T^{(3+2α)/5}. State γ = Θ̃(T^{−(2−2α)/5}) (e.g. γ := η) instead of '≤'.
Author (round 1): [fixed] Same fix as A1: γ := T^{−(2−2α)/5}, with both directions stated (γ(s+1)T, and ℓog/γ in ρ and in n/γ over the Õ(n) covered records).
Reviewer A (round 1): resolved — Same fix as A1; both directions of γ are now stated, and with γ = T^{−e} the n/γ term is T^{(2+3α)/5} ≤ target.
Reviewer B (round 1): resolved — This is my issue, with the same fix as A1. γ is now fixed at Θ̃(T^{−e}) instead of being only bounded above, and the author states both constraints (bias and ℓog/γ). That is exactly what I asked for.
Reviewer C (round 1): resolved — Same fix as A1 (γ fixed at Θ̃(T^{-e})). It bounds both ℓog/γ inside ρ and the per-covered-record k·ℓog/γ summed over Õ(n) records. Judged from the author's answer, since the revised file is absent from my copy.

### Issue C1 (reviewer C, severity minor)
Location: PR.md §1 (ALG, 'BASE-expert's advice at u is b_u', 'learned by IX from its own exploitation plays') and §5 table (ηsT, IX bias)
Problem: The note does not specify how ALG estimates the BASE-expert's loss, although the bookkeeping depends on it. If the BASE-expert is an EXP4-style expert with arm-level IX estimates, the support of ALG's arm distribution grows from s arms to up to n arms. The IX bias Σ_i min(P_i,γ) then becomes up to γn per round, and the variance term up to ηn per round. Over T rounds this is T^{(3+7α)/5}, above the target T^{(3+2α)/5}, and ρ in the (b″) certificate changes accordingly. If instead BASE is a single meta-arm (when ALG selects it, draw the arm from b_u; the IX estimate is ℓ(arm)·1[BASE selected]/(p_B+γ)), the bias and variance stay at s+1. Its one-sided IX bound then refers to the realized drawn-arm losses, and the step to Σ<b_u,l_u> adds an Azuma width to ρ. Please state the meta-arm estimator and the extra martingale width in ρ.
Author (round 1): [fixed] Agreed, this must be specified. §1 now states that the BASE-expert is a single meta-arm. When ALG selects it, the arm is drawn from b_u with a fresh coin, and the IX estimate is ℓ_u(arm_u)·1[BASE selected]/((1−q−q_B)p_u(BASE)+γ). ALG therefore has s+1 arms, with IX bias ≤ γ(s+1) and variance ≤ η(s+1)/(1−q−q_B) per round, independent of n. An arm-level EXP4-style expert is explicitly not used. The one-sided IX bound refers to the realized drawn-arm losses. The passage to Σ⟨b_u,ℓ_u⟩ adds an Azuma/Freedman draw width w_D(D) = Õ(√D), now listed in ρ (§3) and noted in §5 as ≤ w(D), so it adds nothing in exponent.
Reviewer A (round 1): resolved — With the BASE-expert as a single meta-arm (arm drawn from b_u with a fresh coin, IX estimate ℓ(arm)·1[BASE selected]/((1−q−q_B)p(BASE)+γ)), ALG has s+1 arms, so IX bias and variance stay O(s+1) per round, independent of n. Neu's one-sided bound applies to the realized drawn-arm losses, and passing to Σ⟨b_u,ℓ_u⟩ is a martingale with increments ≤ 1, so the extra width Õ(√D) ≤ w(D) added to ρ changes no exponent. I agree with the fix as described.
Reviewer B (round 1): resolved — A single meta-arm keeps ALG's arm set at s+1. The IX bias is ≤ γ(s+1) and the variance ≤ η(s+1)/(1−q−q_B) per round, independent of n, so the ηsT and γsT rows are unchanged. I checked the certificate chain. Define the meta-arm's per-round loss as ℓ_u(arm_u), with arm_u ~ b_u drawn by a fresh coin. Neu's one-sided bound then applies to these realized losses. Σ_u ℓ_u(arm_u) − Σ_u ⟨b_u,ℓ_u⟩ is a martingale with increments ≤ 1, adding Õ(√D) ≤ w(D) to ρ. So A ≤ B + ρ still holds with the enlarged ρ, and (b″)'s threshold Λ ⊇ ρ absorbs it. Excluding an arm-level EXP4 expert is necessary, and the author says so.
Reviewer C (round 1): resolved — The answer specifies the BASE-expert as a single meta-arm: arm drawn from b_u with a fresh coin when ALG selects it, IX estimate ℓ(arm)·1[BASE selected]/((1-q-q_B)p(BASE)+γ). ALG then has s+1 arms, with IX bias ≤ γ(s+1) and variance ≤ η(s+1)/(1-q-q_B) per round, independent of n. The one-sided IX bound refers to the realized drawn-arm losses, and the step to Σ<b_u,l_u> adds a Freedman/Azuma draw width Õ(√D) placed in ρ and dominated by w(D). This is the correct repair, and an arm-level EXP4 expert is explicitly excluded. Judged from the author's answer (revised file not in my copy).

### Issue C2 (reviewer C, severity minor)
Location: PR.md §5 parameter line 'IX γ ≤ T^{-(2-2α)/5}'
Problem: The term (T/B_min)·x·ρ with ρ ∋ ℓog/γ is at exponent (3+2α)/5 only if 1/γ ≤ T^{e}, i.e. γ ≥ T^{-e}. The upper bound γ ≤ T^{-e} is what the bias term γsT needs. Together they force γ = T^{-e}·polylog. As written ('≤'), a smaller γ breaks the second table row.
Author (round 1): [fixed] Same fix as A1/B1: γ := T^{−(2−2α)/5} (Θ̃), so the (T/B_min)·x·ρ row is at (3+2α)/5 and the bias term γ(s+1)T is too.
Reviewer A (round 1): resolved — Same fix as A1/B1: γ = Θ̃(T^{−e}) makes the (T/B_min)·x·ρ row exactly (3+2α)/5.
Reviewer B (round 1): resolved — Duplicate of A1/B1. With γ = Θ̃(T^{−e}), both the (T/B_min)·x·ρ row and γ(s+1)T are at (3+2α)/5 (rechecked).
Reviewer C (round 1): resolved — Duplicate of A1/B1. With γ := T^{-(2-2α)/5} the (T/B_min)·x·ρ row and the bias term γ(s+1)T both sit at (3+2α)/5, which I rechecked.


## Panel 1 (first): final votes
- Reviewer A: accept — A CLAIMED, no-Lean design note whose core steps I checked on paper: the regret identity (empty slots play BASE, so member probing is charged against BASE), passivity of the comparator twin (no rule reads ALG), and both certificates. All exponents were recomputed. Every issue was minor and is fixed as described: γ is fixed at T^{−(2−2α)/5}, and the BASE-expert is a single meta-arm with its draw width added to ρ. Limitations and open steps S1–S5 are disclosed.
- Reviewer B: accept — This pen-and-paper design note is labelled CLAIMED, with no Lean and no declaration claimed. It states its design change, the α ≤ 2/7 restriction under P0121's base and its open steps S1–S5 up front. I re-derived the per-round identity, both certificate chains, the passive-twin non-interference and every exponent in §5. The four minor issues were fixed in the revision as described in the author's answers, and I checked each fix on the merits.
- Reviewer C: accept — A CLAIMED note with its limitations stated up front (no Lean, no regret bound established, α ≤ 2/7 with P0121's base, open steps S1–S5). Its structural claim checks out on re-derivation: an independent BASE reference, empty slots playing BASE, and members probed at constant rate, so that no rule reads ALG and the passive twin changes nothing the certificates use. I re-derived the per-round identity, both certificate chains and every exponent. All four minor issues were fixed in the revision as described by the author: γ fixed at Θ̃(T^{-e}), and BASE as a single meta-arm with the draw width placed in ρ. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands