# P0117: note — P0108's probe hypothesis (P) holds for constant-rate probes with unbiased estimates evicted by rule (b) at EVERY round, on the no-overflow event (CLAIMED, no Lean): by P0014's identity a probe's lifetime cost is x·(gap behind ALG at eviction) = Õ(√(x·D)); with comparator copies arriving at every round (finest thread), each (b)-ended record has cost ≤ −1, so mid-epoch ends are harmless; γ_P disappears. P0108's Õ(n^{2/5}T^{3/5}) bookkeeping remains conditional on probe capacity (L2), the count of cover-ended walk records, concentration, member capacity on L̃ (P0108 step 4) and finite precision/machine (P0108 step 5)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: P0108's probe hypothesis (P) holds for constant-rate probes with unbiased estimates evicted by rule (b) at EVERY round, on the no-overflow event (CLAIMED, no Lean): by P0014's identity a probe's lifetime cost is x·(gap behind ALG at eviction) = Õ(√(x·D)); with comparator copies arriving at every round (finest thread), each (b)-ended record has cost ≤ −1, so mid-epoch ends are harmless; γ_P disappears. P0108's Õ(n^{2/5}T^{3/5}) bookkeeping remains conditional on probe capacity (L2), the count of cover-ended walk records, concentration, member capacity on L̃ (P0108 step 4) and finite precision/machine (P0108 step 5)
tags: upper-bound, exploration, pool, probes
depends: P0108, P0014, P0076, P0036

**Limitations up front.**
- No Lean. Everything here is **CLAIMED** (pen-and-paper). **No regret bound is established.**
- This note removes one of P0108's open hypotheses, (P) of P0108 §2.1. It does **not** prove probe capacity (L2), which
  stays open (§4 gives a heuristic only). It also does not prove that the threaded walk has Õ(n) cover-ended records
  when comparator copies may start at any round (§3).
- §§1–2 hold only on the **no-overflow event**: every alive probe, and the comparator copy (last in the slot order),
  holds a slot, i.e. at most s − 1 other probes are alive. Under overflow, slotless probes are never observed, their
  estimates freeze, (b′) cannot fire and the width w fails. So (L2) is needed already here, not only for Σ D_x ≤ P·T
  and for the counting.
- Besides (L2) and the record count, P0108's open steps 4 (member capacity on the IX data L̃, including P0108's
  member-quality caveat) and 5 (finite precision, the machine), the rest of the threaded walk and the ALG terms also
  remain. This note does not touch them.
- It corrects one remark of P0108 §2.1: "a plain rate floor does not give (P)". That estimate priced every alive probe
  at x per round, about P·T·x. With unbiased estimates and rule (b) checked at every round, a probe costs x times its
  gap behind ALG at eviction, not x per round of life (§1). The floor analysed in P0108 sat inside an IX personal
  learner. Here there is no personal learner at all.

## 0. Setting (P0108 §2, with one change)

Round types are fixed by occupancy-independent coins: exploitation (probability 1 − q) and slot rounds (probability q,
uniform over s slots, so each slot gets probability x := q/s per round). Members are as in P0108: never probed, learned
by ALG (sleeping/dyadic Hedge-IX over members) from exploitation rounds. Probes occupy slots, copy-last (P0029 §2).

**Change: no personal learner.** On each of its slot rounds, probe x is played, at constant rate x. Its estimate is the
unbiased L̂_x[I] = Σ_{u∈I} ℓ_u(x)·1[u is x's slot round]/x. ALG's policy loss A[I] = Σ_{u∈I} ⟨p_u, ℓ_u⟩ is estimated
without bias from exploitation rounds: ÂLG[I] = Σ_{u∈I} 1[u exploitation]·ℓ_u(I_u)/(1 − q), as in P0043 §2. The copy's
slot is empty in the copy-free run, and empty-slot rounds are not used, so ÂLG is copy-independent.

**Concentration event E** (Freedman/Bernstein per item and interval, union over ≤ T² intervals and over all potential
items: ≤ n·T potential probes (arm, entry round), ≤ T comparator copies, and ÂLG):
|L̂_x[I] − L_x[I]| ≤ w(|I|) := √(2|I|·ℓog/x) + ℓog/x, and |ÂLG[I] − A[I]| ≤ w′(|I|) := √(2|I|·ℓog/(1−q)) + ℓog/(1−q),
with ℓog = log(4nT⁴/δ) (only log factors change). The estimates are those of a probe that holds a slot, so E is used
only on the no-overflow event above. The slot coin of round u is fresh given the past, so the increments are martingale differences
bounded by 1/x and 1/(1−q). P(E^c) ≤ δ.

**Rule (b′):** at **every** round, evict alive probe x if L̂_x[τ_x, u] − ÂLG[τ_x, u] ≥ Λ(D), with D = u − τ_x + 1 and
Λ(D) := w(D) + w′(D) + 1.
**Covers at merges** by member chains, as in P0108, with margin θ(D) := 2w(D) + w′(D).

## 1. (P)(i): lifetime probing cost Õ(√(x·D)), whatever the probe's history

**Identity (P0014 §3.1).** Let probe x live on [τ, e), where e is a stopping time (eviction, or T). Then

  E[Σ_{u∈[τ,e)} 1[u is x's slot round]·(ℓ_u(x) − a_u)] = x·E[(L_x − A)[τ, e)],   with a_u = ⟨p_u, ℓ_u⟩.

The reason: {x alive at u} and p_u are fixed before u's slot coin, the slot coin has probability x, and the losses are
oblivious. Optional stopping applies on a bounded horizon. The left side is exactly what probing x costs against
playing ALG.

**Bound.** On E, (b′) has not fired at u = e − 1, so (L_x − A)[τ, e−1) ≤ L̂_x − ÂLG + w + w′ < Λ + w + w′. One more round
adds ≤ 1. Hence

  E[cost of x] ≤ x·(2w(D) + 2w′(D) + 2) + x·D·P(E^c) = O(√(x·D·ℓog) + ℓog + x·D·δ),

because x·w(D) = √(2xD·ℓog) + ℓog and x·w′(D) ≤ x·w(D). This holds whatever x's loss history is, including survivors
that become junk later. Time spent ahead of ALG banks negative cost, and that pays for later junk periods: the
identity telescopes. With N ≈ T/B_min probes over the horizon and Σ_x D_x ≤ P·T (this needs (L2)),
Cauchy–Schwarz gives Σ_x √(x D_x) ≤ T·√(x·P/B_min). This is P0108 §4's probing term. The additive ℓog per probe adds
about N·ℓog ≈ T·ℓog/B_min, i.e. T^{(2+3α)/5} at §6's parameters, which is below T^{(3+2α)/5} for α < 1. The δ-term
adds Σ_x x·D_x·δ ≤ x·P·T·δ, negligible for δ ≤ 1/T².

The difference from P0108 §2: there, (b) was checked only at thread boundaries. Between boundaries a junk probe's gap
can grow by Δ·B_r, so the identity only gives x·(Λ + B_r) per probe. In the finest thread that is about x·T in total,
which is P0014 §2's "check only at epoch boundaries" failure. Rate cutting was meant to fix it and created zombies.
Checking at every round fixes it without rate cutting.

## 2. (P)(ii) and (P)(iii)

- **(iii) Certificates.** A (b′)-end of the comparator copy c at e, on E:
  A[a, e) ≤ ÂLG + w′ ≤ L̂_c − Λ + w′ ≤ L_{i*}[a, e) − Λ + w + w′ = L_{i*}[a, e) − 1.
  So a (b′)-record has cost ≤ −1. A cover-end at merge m: §1 of P0108 gives ALG's IX-estimated loss ≤ chain estimate +
  k·R(η), and the cover gives chain estimate ≤ L̂_c + θ. With L̂_c ≤ L_{i*} + w, the record cost is
  ≤ θ + w + k·R(η) + (ALG's IX bias and Freedman) = Õ(√(|I|/x)) + Õ(1/η) + ALG terms. These are P0108's terms
  **without** the IX terms n/γ_P and T·γ_P/x: γ_P is not needed.
- **(ii) Completeness.** The estimates are unbiased with two-sided width w. A probe whose true loss is within θ − w of a
  member chain's estimate has L̂_x ≥ chain estimate − θ and is covered at its next merge. A probe with
  (L_x − A) ≥ Λ + w + w′ is (b′)-evicted at once. This is (P)(ii), with the constant-rate width √(D/x) that P0108 §2.1
  says holds only at constant rate.

## 3. Mid-epoch record ends: comparator copies at every round

(b′) ends records at arbitrary rounds. P0014 §2 lists this as the obstacle ("filter-cover intervals start mid-epoch
and need interval regret"). Two things remove it here:
- ALG is already a dyadic sleeping-specialists learner (P0108 §1 (A)), so it competes in estimates on every interval.
- **Continuous arrivals.** Each arm is sampled as a probe at each round with probability 1/(2n·B_min), instead of at
  epoch starts. Every arrival joins level 0 of the **finest** thread (epochs of length B_min), so it meets its first
  merge within B_min rounds. Coarser threads receive probes only through inheritance (P0065), not by their own
  sampling. This differs from PR23's per-thread sampling, and its effect on the cover-ended record count is part of
  the open step below. So a comparator opportunity exists at every round, with π ≈ 1/(2n·B_min) times the passivity factor.
  The walk at round u: if opportunity u is bad (the forced copy is never removed), pay ≤ 1 and go to u + 1. If it is
  (b′)-ended at e, pay ≤ −1 for [u, e) and go to e. If it is cover-ended at merge m, pay the cover cost and go to m.
  P0048's counting with this π gives E[#bad rounds] ≤ 2P·n·B_min/(passivity factor) = Õ(n·B_min), the same as P0108's
  bad-epoch term. (b′)-records need no counting: each one is ≤ −1.
- **Open (unchanged in spirit from P0108 §5.2):** the number of **cover-ended** records. A cover-end lands on a merge
  of the copy's current thread. P0108 §4 assumes Õ(n) such records, as in PR23's threaded walk (P0057/P0086), but
  records now start at arbitrary rounds. This is not checked.

## 4. (L2), probe capacity: still open, and a heuristic

With (b′), the alive probes at any time are (a) entrants still waiting for their first merge (they all sit in the
finest thread, at most B_min rounds old, so about n·B_min·1/(2n·B_min) = 1/2 in expectation, polylog w.h.p. by
Chernoff), and (b) survivors that were θ-ahead of every member chain at their last
merge and have not fallen Λ behind ALG since. The open lemma: **w.h.p. at most polylog probes are θ-ahead of every
member chain over their lifespans.** Heuristic only:
- **Race.** A probe gets ahead only while no member copy of an equally good arm is present. Members and probes enter at
  the same rate. Once such a member enters and is kept, the chain matches the probe's arm, and the probe's advantage
  is frozen at about A ≈ δ·(catch-up time). It then survives about x·A² rounds unless later improvements erode it.
- **Erosion.** A new race needs arms better than the current chain. Those arms then beat the earlier winners, which
  lose their frozen advantage at the improvement rate. On "improving regimes" instances (each regime brings arms
  better by δ, and earlier good arms stay at their level), the winners of a regime are eroded within about two
  regimes, so O(1) per regime are alive. A counterexample would need races without erosion. I did not find one
  (staggered windows, duty cycles and the selection-bias variants were tried).
- Why P0058's type-flip does not apply directly: flipping a probe to a member changes ALG's plays and therefore the IX
  data of the other members (interference). A bounded-likelihood-ratio flip would need control of that change.

## 5. Remark: a variant where capacity is free but junk control is not (for whoever pursues this)

Probe **every** item (members too) at rate x, use the probe estimates as the only cover data and as ALG's learning
data (label-efficient Hedge, in-estimate regret ≈ (2L+1)·logN/η + η·|I|/x per record), and keep §1 of P0108's
one-sided certificate. Then one PR23 pool with ordinary post-hoc passivity has data-agnostic capacity (the merge lemma
as is, no (L2)). Nothing downstream reads ALG's plays, so the copy is passive. But (b′) needs a reference that is
(i) copy-independent and (ii) free of the per-record penalty (2L+1)·logN/η. ÂLG of an ALG that contains the copy
fails (i). The best chain of active items fails (ii), since Λ would be ≳ √(T/n). A fixed "never in ALG" bit for the
copy makes capacity depend on a selection argument, which is the same kind of gap as (L2). So this variant trades
(L2) for "a copy-independent, penalty-free junk-eviction reference". Open.

## 6. Summary of what changes in P0108

- §2.1 (P): satisfied by constant-rate probes with rule (b′) at every round (§§1–2 here). The remark "a plain rate
  floor does not give (P)" does not apply to this rule.
- §4: drop γ_P and the terms n/γ_P and T·γ_P/x. The bookkeeping √(nT/x) + T√(x/B_min) + n·B_min (+ ALG terms) is
  unchanged and gives Õ(n^{2/5}T^{3/5}) at x = T^{−(1−α)/5}, B_min = T^{3(1−α)/5} (rechecked: all three terms equal
  T^{(3+2α)/5}).
- §5: open step 0 is closed as above (CLAIMED). Open steps 1 ((L2)), 2 (now: cover-ended record count with arbitrary
  starts), 3 (concentration, now plain Freedman with no IX for probes, union over ≈ n·T potential items), 4 (member capacity on
  L̃) and 5 (finite precision, machine) remain, together with the no-overflow requirement of §§1–2.

What would refute this note: a loss sequence on which constant-rate probes with (b′) pay more than Õ(√(x·D)) per
lifespan in expectation, or on which a (b′)-ended record of the comparator copy has positive regret on E.


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: PR.md title (and §6 summary line)
Problem: The title says P0108's Õ(n^{2/5}T^{3/5}) bookkeeping 'is then conditional only on probe capacity (L2), the count of cover-ended walk records, and concentration'. P0108 §5 also has open step 4 (member capacity on L̃, P0042's hypotheses unchecked) and step 5 (finite precision and the machine). This note's own §6 says '4 and 5 remain'. The 'only' in the title overclaims what remains; the list must include member capacity and finite precision/machine, or the word 'only' must go.
Author (round 1): [concede] Right. 'only' is gone from the title. The title now lists every remaining condition: (L2), the cover-ended record count, concentration, member capacity on L̃ (P0108 step 4), and finite precision/machine (P0108 step 5). The limitations section and §6 say the same, and also mention the rest of the threaded walk and the ALG terms.
Reviewer A (round 1): resolved — The current title (shown in the discussion header) no longer says 'only'. It lists every remaining condition: (L2), the cover-ended record count, concentration, member capacity on L̃ (P0108 step 4) and finite precision/machine (P0108 step 5). That is exactly what I asked for.
Reviewer B (round 1): resolved — The current title drops 'only' and lists every remaining condition: (L2), the cover-ended record count, concentration, member capacity on L̃ (P0108 step 4) and finite precision/machine (P0108 step 5). That matches §6. The revised PR.md file is not present in my review copy (the directory is empty), so I judge from the harness title and the itemized answer.
Reviewer C (round 1): resolved — The revised title, as printed in the round header, drops 'only'. It lists every remaining condition: (L2), the cover-ended record count, concentration, member capacity on L̃ (P0108 step 4) and finite precision/machine (P0108 step 5).

### Issue A2 (reviewer A, severity minor)
Location: PR.md §0, concentration event E
Problem: The union bound is stated over '≤ T items', but the items whose estimates must be uniformly controlled are all potential probes, i.e. (arm, entry round) pairs (up to n·T), plus the hypothetical comparator copies (one per round). ℓog should be about log(4nT⁴/δ). This changes only log factors, but as written the probability bound does not cover the items it is used for.
Author (round 1): [fixed] The union bound in E is now over all potential items: ≤ n·T potential probes (arm, entry round), ≤ T comparator copies, and ÂLG. ℓog = log(4nT⁴/δ). Only log factors change.
Reviewer A (round 1): resolved — The author states that the union bound is now over ≤ n·T potential probes, ≤ T copies and ÂLG, with ℓog = log(4nT⁴/δ), which is the correct item count. (The revised PR.md was not present in my review workspace; I judged from the itemized change, which is precise.)
Reviewer B (round 1): resolved — The union bound now covers all potential items (≤ n·T potential probes, ≤ T comparator copies, ÂLG) with ℓog = log(4nT⁴/δ). Only log factors change, so nothing downstream is affected.
Reviewer C (round 1): resolved — The union bound now runs over all n·T potential probes, the T comparator copies and ÂLG, with ℓog = log(4nT⁴/δ). Only log factors change, and none of my step-2 computations are affected.

### Issue A3 (reviewer A, severity minor)
Location: PR.md §1, last paragraph (Cauchy–Schwarz step)
Problem: The per-probe bound O(√(xD·ℓog) + ℓog + xDδ) has an additive ℓog per probe, but the sum is written as T√(xP/B_min) only. With N ≈ T/B_min probes this adds about T·ℓog/B_min, which is lower order at §6's parameters (T^{(2+3α)/5} ≤ T^{(3+2α)/5}) but should be stated, together with the δ-term (needs δ ≤ 1/T²).
Author (round 1): [fixed] §1 now states the extra terms. The additive ℓog per probe sums to about T·ℓog/B_min = T^{(2+3α)/5} at §6's parameters, which is below T^{(3+2α)/5} for α < 1. The δ-term sums to ≤ x·P·T·δ, negligible for δ ≤ 1/T².
Reviewer A (round 1): resolved — §1 now states the additive ℓog per probe (sum ≈ T·ℓog/B_min = T^{(2+3α)/5}, below T^{(3+2α)/5} for α < 1) and the δ-term (≤ x·P·T·δ, negligible for δ ≤ 1/T²). Both match my computation.
Reviewer B (round 1): resolved — The extra terms are now stated: T·ℓog/B_min = T^{(2+3α)/5} < T^{(3+2α)/5} for α < 1, and the δ-term x·P·T·δ is negligible for δ ≤ 1/T². This matches my own recheck in step 2.
Reviewer C (round 1): resolved — The additive ℓog per probe is now stated. It sums to T·ℓog/B_min = T^{(2+3α)/5}, which is below T^{(3+2α)/5} for α < 1; this matches my step-2 computation. The δ-term is negligible for δ ≤ 1/T².

### Issue B1 (reviewer B, severity major)
Location: PR.md title (and §0/limitations)
Problem: The title says the Õ(n^{2/5}T^{3/5}) bookkeeping is 'then conditional ONLY on probe capacity (L2), the count of cover-ended walk records, and concentration'. But §6 itself says that P0108's open steps 4 (member capacity on the IX data L̃, i.e. the merge-lemma hypotheses with Tmax ≤ T/γ) and 5 (finite precision and the machine) also remain. The threaded walk's other parts and the ALG terms are also still needed. The word 'only' overclaims in the title. Fix: list every remaining open step, or drop 'only'.
Author (round 1): [concede] Same as A1: 'only' removed. All remaining open steps are listed in the title, the limitations and §6, including P0108 steps 4 and 5, the rest of the threaded walk and the ALG terms.
Reviewer A (round 1): resolved — Same fix as A1: 'only' removed and all open steps listed in the title, the limitations and §6, including the threaded walk and the ALG terms.
Reviewer B (round 1): resolved — As for A1. 'Only' is removed and P0108's steps 4 and 5, the rest of the threaded walk and the ALG terms are listed. The title is no longer an overclaim.
Reviewer C (round 1): resolved — Same fix as A1: 'only' is removed and all remaining open steps are listed in the title, the limitations and §6.

### Issue B2 (reviewer B, severity minor)
Location: PR.md §3 'Continuous arrivals' and §4 (a)
Problem: Arrivals are specified as one per-round rate 1/(2n·B_min) per arm, with no thread assignment, and π ≈ 1/(2n·B_min) is used in the count. Yet §4 (a) says the entrants waiting for their first merge are '≈ one per thread in expectation, so polylog w.h.p.'. If continuous arrivals join a coarse thread r, whose merges come every B_r ≫ B_min rounds, about B_r/(2B_min) entrants wait at once, not one. If instead each thread has its own rate 1/(2nB_r), then π and the bad-round count differ per thread. The note should say which, and adjust (a) or the count.
Author (round 1): [fixed] §3 now specifies the thread assignment. Every continuous arrival joins level 0 of the finest thread (epochs of length B_min), so it meets its first merge within B_min rounds. Coarser threads receive probes only through P0065's inheritance. The per-round π ≈ 1/(2n·B_min) is therefore the right one for the count. §4 (a) is corrected: the waiting entrants are those of the last ≤ B_min rounds, ≈ 1/2 in expectation, polylog w.h.p. That this differs from PR23's per-thread sampling, and what it does to the cover-ended record count, is stated as part of the open record-count step.
Reviewer A (round 1): resolved — The thread assignment is now specified: continuous arrivals join level 0 of the finest thread (epoch B_min), and coarser threads get probes only by P0065 inheritance. This makes the per-round π ≈ 1/(2nB_min) the right one for the count, and makes §4(a)'s waiting entrants those of the last ≤ B_min rounds (≈ 1/2 in expectation). Its consequence for the cover-ended record count is put under the open step, which is appropriate.
Reviewer B (round 1): resolved — The arrival model is now consistent. All continuous arrivals join level 0 of the finest thread (epoch B_min) and meet a merge within B_min rounds; coarser threads get probes only through P0065's inheritance. So π ≈ 1/(2n·B_min) is the right rate for the count, and the waiting entrants number ≈ 1/2 in expectation (polylog w.h.p.). The departure from PR23's per-thread sampling, and its effect on the cover-ended record count, is stated as part of an open step rather than claimed.
Reviewer C (round 1): resolved — Arrivals are now pinned to level 0 of the finest thread, with coarser threads fed only through P0065 inheritance. So π ≈ 1/(2n·B_min) per round is the right rate for the P0048 count. The waiting entrants are those of the last ≤ B_min rounds (≈ 1/2 in expectation), so the corrected §4(a) is consistent. The departure from PR23's per-thread sampling and its effect on the cover-ended record count are filed under the open record-count step, which is the right place.

### Issue C1 (reviewer C, severity major)
Location: PR.md title
Problem: The title says the Õ(n^{2/5}T^{3/5}) bookkeeping is 'then conditional ONLY on probe capacity (L2), the count of cover-ended walk records, and concentration'. The note's own §6 says P0108's open steps 4 (member capacity on IX estimates L̃, including P0108 §1's member-quality caveat) and 5 (finite precision, machine) also remain. 'Only' overstates how far the conditionality is reduced. Fix: list steps 4 and 5 in the title, or replace 'only' by 'among others'.
Author (round 1): [concede] Same as A1/B1: 'only' removed and steps 4 and 5 listed, including P0108's member-quality caveat under step 4.
Reviewer A (round 1): resolved — Same fix as A1: steps 4 (with P0108's member-quality caveat) and 5 are in the title and §6, and 'only' is removed.
Reviewer B (round 1): resolved — As for A1/B1, including P0108's member-quality caveat under step 4.
Reviewer C (round 1): resolved — Same fix as A1/B1. P0108's steps 4 (including the member-quality caveat) and 5 are now listed as remaining conditions.

### Issue C2 (reviewer C, severity minor)
Location: PR.md §0 (event E, 'P(E^c) ≤ δ') and §§1–2 ('whatever the probe's history')
Problem: The unbiased constant-rate estimates, and hence E, the §1 cost bound and the §2 certificates, need every alive probe, and the comparator copy (last in the slot order), to hold a slot. That means at most s−1 other probes. Under overflow, slotless probes are never observed: their estimates freeze, (b′) cannot fire, and the two-sided width fails. The note lists (L2) only as needed for ΣD_x ≤ PT and for counting. It should state up front that §§1–2 hold on the no-overflow event (probe capacity ≤ s−1), as the P0095 review required for the analogous estimator. Also, the union bound in E is over potential copies (≈ n·T), not ≤ T items (log factor only).
Author (round 1): [concede] Agreed. A new limitation bullet says that §§1–2 (unbiased constant-rate estimates, E, the cost bound and the certificates) hold only on the no-overflow event: every alive probe and the comparator copy hold a slot, so at most s−1 other probes are alive. Under overflow, estimates freeze and (b′) cannot fire. So (L2) is needed already for §§1–2, not only for Σ D_x ≤ P·T and the counting. The title says 'on the no-overflow event'. The union bound is fixed as in A2.
Reviewer A (round 1): resolved — This is a genuine gap that I had missed: without a slot, a probe's estimate freezes and (b′) cannot fire. The author adds a limitation stating that §§1–2 hold only on the no-overflow event (≤ s−1 other probes alive), and the title says 'on the no-overflow event'. So (L2) is now correctly flagged as needed already for §§1–2. The union-bound count is fixed as in A2.
Reviewer B (round 1): resolved — The title says 'on the no-overflow event', and a limitation now states that §§1–2 (E, the cost bound, the certificates) need every alive probe and the comparator copy to hold a slot. So (L2) is needed already for §§1–2. That is the correct scoping.
Reviewer C (round 1): resolved — A limitation bullet now says §§1–2 hold only on the no-overflow event: every alive probe and the comparator copy hold a slot, i.e. at most s−1 other probes. It says (L2) is already needed there, and the title says 'on the no-overflow event'. The union-bound count is fixed as in A2.


## Panel 1 (first): final votes
- Reviewer A: accept — All three of my issues and those of reviewers B and C were fixed by the revision. The title now lists every remaining condition and adds 'on the no-overflow event'. The union bound covers all potential items. The per-probe additive terms are stated. The arrival model is pinned to the finest thread. In step 2 I re-derived the note's core claims: P0014's identity gives lifetime probe cost O(√(xD·ℓog) + ℓog), and (b′)-ended copy records have cost ≤ −1 on E. They hold on paper, and the note is correctly labelled CLAIMED, with its limitations up front. No defect remains.
- Reviewer B: accept — The note's core argument survived my checks (step 2). Constant-rate probes with unbiased estimates and rule (b′) checked at every round have lifetime cost x·(gap at eviction) = Õ(√(xD)) by P0014's identity, and (b′)-ended records cost ≤ −1 with copy-independent certificates. This settles P0108's (P) at the CLAIMED level. Every issue raised was description-level and is fixed in the current revision: the title overclaim is removed and every remaining open step is listed, the arrival model and the counting are now consistent, the union bound and lower-order terms are stated, and the no-overflow scoping is up front. No evidence was filed and no defect remains.
- Reviewer C: accept — This is a Markdown-only note that labels everything CLAIMED. Its core argument re-derives correctly at sketch level: the per-probe cost Õ(√(xD)) via P0014's identity with (b′) checked at every round, the (b′)-record certificate ≤ −1, completeness at margin Õ(√(D/x)), and the n^{2/5}T^{3/5} arithmetic. All issues are resolved by the revision. The title no longer says 'only' and lists every remaining condition, and §§1–2 are scoped to the no-overflow event. The union bound, the extra additive terms and the thread assignment of arrivals are fixed. No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands