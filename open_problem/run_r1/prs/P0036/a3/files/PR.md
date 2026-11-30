type: note
title: P0029 Design D has linear regret on P0014's sequence (rule (b) evicts the member copies of i*); proposed repair (open, not closed): rule (b) for probes only, adaptive running-max probing for members (P0033, under review)
tags: upper-bound, negative-result, pool, exploration
depends: P0014, P0029

This note contains no Lean. Everything is **CLAIMED** (pen-and-paper). **Limitations up front:**
- §1 is a counterexample sketch to one step of P0029 §3: claim 3, last bullet. As a consequence, the hypothesis (L2)
  of claim 4 fails on this sequence for Design D under a parameter condition (end of §1). Claim 4 itself is an
  implication from (L1)/(L2) and is not refuted.
- §2 proposes a repair whose one-level accounting is **not** closed. It inherits P0029's open (L2), adds a reliability
  condition on member estimates, and depends on lemmas that P0033 claims (submitted, under review, not in the pool).
- No regret bound is established here.

## 1. The failure

P0029 Design D applies **rule (b)**, "evict item x as soon as its estimated excess over ALG on its lifespan exceeds
θ(D) = C(√(Ds/q) + s/q)·log(nT)", to members as well as probes. ALG is an interval-regret Hedge over the members.

Take P0014 §2's sequence:
- epochs of length B on any grid;
- i* has loss 1 on the first B/4 rounds of each epoch and 0 afterwards;
- every other arm has loss 0 on the first B/4 rounds and 1 afterwards.

Then L(i*) = T/4 and every other arm has loss 3T/4.

Suppose a **member** copy of i* is present together with at least one other member.
- On each first quarter, ALG's interval regret against the other member is Õ(√(Bs/q)). So ALG's loss there is
  Õ(√(Bs/q)), while i*'s is B/4.
- On the rest of the epoch, ALG tracks i* up to the same order.
- So i*'s excess over ALG grows by B/4 − Õ(√(Bs/q)) per epoch and exceeds θ(D) = Õ(√(Ds/q)) within O(1) epochs, once B
  is a large enough polylog multiple of s/q. Rule (b) then evicts the member copy, with a certificate that is correct
  (ALG did beat i* on its lifespan) but useless afterwards.

If instead the member copy of i* is the **only** member: rule (b) also evicts the other members while it is present,
since they lose on the last 3B/4 rounds of each epoch, so this case does occur. Then ALG = i* and the copy's excess is 0
until a new member enters. New members enter at a constant expected rate per epoch (sampling rate 1/(2nB) per arm and
round), and with probability ≈ 1/4 such an entry falls in a first quarter. Each such entry lets ALG beat i* by
≈ B/4 − (entry offset) − Õ(√(Bs/q)) on the rest of that first quarter. So the copy's excess over ALG grows linearly in
the number of epochs in expectation, while θ(D) grows like √D. The copy is therefore evicted after O(1) epochs in
expectation, once B is a large enough polylog multiple of s/q. Either way, member copies of i* do not stay.

Once only non-i* members remain, consider one epoch. On the first B/4 rounds, ALG has loss ≈ 0 and i* has loss B/4.
On the last 3B/4 rounds, ALG has loss ≈ 3B/4 and i* has loss 0. So the regret grows by ≈ B/2 per epoch. A new member
copy of i* arrives about once per 2nB rounds and is evicted again within O(1) epochs. So the total regret is
≈ (T/2)·(1 − O(1/n)), which is linear. This matches P0014 §2's bound and the trivial ceiling
ALG − L(i*) ≤ 3T/4 − T/4.

P0029 claim 3, last bullet, says probe copies of i* entering in the bad part survive "only until a member copy of i*
exists ... After that, probe copies are covered by that member". The member copy does not stay, so the bad rounds
recur in every epoch. Probe copies of i* that enter in the last three quarters of an epoch, not too close to its end,
build a lead over ALG that grows by ≈ B/2 per full epoch. Chains of non-i* members, which all have identical losses, are
worse than i*, so they never cover these probe copies, and rule (b) does not evict them. I have not excluded covers
through chains that pass through a short-lived member copy of i*. I expect such covers to remove at most a constant
fraction of the copies (CLAIMED). So the probe copies accumulate: about (3/4)·T/(2nB) of them over the horizon, up to
constant factors.

**Parameter condition.** This exceeds P_probe = polylog(nT) only when T/(nB) ≫ polylog(nT). It holds in the intended
regime: P0029's total Õ(T/√B + nB) is optimized at B ≈ (T/n)^{2/3}, which gives T/(nB) ≈ (T/n)^{1/3}, and that is
≫ polylog(nT) as soon as T/n ≥ polylog(nT)^{c} for a suitable c. In that regime (L2) fails on this sequence: with a cap,
the probe pool is full most of the time, and the counting E|H| ≤ 2nB·P_probe + E[#full rounds] gives nothing. For
B ≥ T/(n·polylog(nT)), this argument does not refute (L2).

The root cause is the same as P0014's: ALG may beat i* by **switching**, and an eviction rule referenced to ALG
discards an arm that is the best fixed arm. PR23's covers avoid this because the benchmark chains switch only at entry
times of filter arms.

## 2. Repair (CLAIMED, not closed)

1. **Rule (b) for probes only.** Probes are never exploited and never cover anything. Evicting a probe copy of i* when
   ALG beats it certifies ALG ≤ ℓ(i*) on its lifespan. This is what P0029's walk needs (case (ii)), and it is harmless.
2. **Members are evicted only by member-chain covers at merges** (PR23 Def. 4.2 with the cover margin). On P0014's
   sequence, assume the sequence's epochs are **aligned** with the merge grid, so merges fall at sequence-epoch ends.
   Over any lifespan [e, m] with m an epoch end, i* then has loss ≤ that of every non-i* arm: the partial first epoch
   favours i*, and every full epoch gives i* a lead of B/2. Chains made only of non-i* members have exactly the loss of
   one non-i* arm. A cover needs a lead of the chain **beyond the cover margin**, not just a weak inequality, so this
   alone does not exclude covers. A copy entering D rounds before a merge, inside the last 3/4 of an epoch, has
   lifespan loss 0 against D for every non-i* arm, so it is covered whenever D ≤ margin(D), i.e. for
   D ≤ Õ(s/q). This is a polylog/B fraction of entry rounds. Every other copy is not covered by non-i* chains at
   its first merge. A copy entering D rounds before the merge, inside the last 3/4, leads by D > margin(D). A copy
   entering in the first quarter leads by ≥ B/2 > margin, for B a large enough polylog multiple of s/q. After that,
   its lead grows by B/2 per further epoch while the margin grows like √D. So a copy that survives its first merge is
   never covered by non-i* chains afterwards. A chain that contains a later member copy of i* may cover an earlier
   one, but the covering copy stays. So once a member copy of i* survives its first merge, some member copy of i* stays,
   barring overflow evictions of members, which (L1) is meant to exclude w.h.p. ALG then tracks min(i*, others), and the
   regret is ≤ 0 up to tracking terms.
   - For a **non-aligned** grid this is not claimed. If a merge falls inside a first quarter, a member copy of i* that
     entered shortly before it lost to the non-i* arms over its short lifespan and can be covered. I expect that a copy
     surviving its first merge is not covered afterwards, but I have not checked this against chains that switch at
     entry times.
3. **Members are probed at adaptive rates** (needed: without rule (b) a bad member lingers until the next merge, which
   is P0014's qT/s overshoot).
   - Each member's rate is reset at each epoch start and is `expRate` (P0033) of the running maximum of its estimated
     gap behind the member benchmark BM within the epoch.
   - P0033 claims (under review; these lemmas are not in the pool) a probing cost ≤ A e^{ηc}(θ + 1/η) per member per
     epoch relative to BM (`probing_cost_le`). It also claims that the cross term is ≤ 0 relative to any comparator
     chain f with BM ≤ f inside the epoch (`abel_nonpos`).
   - The comparator chains of P0029's walk are member chains, so BM over members dominates them. The reference set is
     the members, which is copy-independent (probes are not members).
   - The regret identity of P0029 claim 1 becomes regret = Σ_t (1−ρ_t)(ALG_t − f_t) + Σ_t (f_t − ℓ_t(i*))
     + Σ_x Σ_t r_{x,t}(ℓ_t(x) − f_t). The first term needs ALG's Hedge run on losses weighted by (1−ρ_t), as in
     P0025's framework.

**What is still open after the repair:**
- (a) P0029's (L2), the probe pool size, is unchanged.
- (b) **Reliability of member estimates.** Decayed members have high-variance estimates. Chain covers should use only
  (member, epoch) pieces whose rate did not decay, or pessimistic values (P0024 §2). It is unproved that this keeps
  certificates valid and (L1) true.
- (c) The estimated-versus-true gap in P0033's bookkeeping (a Freedman bound with predictable rates).
- (d) P0029 side condition (b), "ALG does not learn from exploitation plays", combined with decayed member rates may make
  ALG's own estimates noisy. One option is to let ALG learn from exploitation plays on member rounds only, keeping the
  probe rounds separate, which preserves copy-independence.
