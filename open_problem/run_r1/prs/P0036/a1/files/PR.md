type: note
title: P0029 Design D has linear regret on P0014's sequence (rule (b) evicts the member copies of i*); repair: rule (b) for probes only, adaptive running-max probing for members (P0033)
tags: upper-bound, negative-result, pool, exploration
depends: P0014, P0029

This note contains no Lean. Everything is **CLAIMED** (pen-and-paper, plus one self-check simulation, which is not
evidence). **Limitations up front:**
- §1 is a counterexample sketch to one step of P0029 §3 (claim 3, last bullet, and hence claim 4).
- §2 proposes a repair whose one-level accounting is **not** closed. It inherits P0029's open (L2), adds a reliability
  condition on member estimates, and depends on the lemmas of P0033 (submitted, under review).
- No regret bound is established here.

## 1. The failure

P0029 Design D applies **rule (b)**, "evict item x as soon as its estimated excess over ALG on its lifespan exceeds
θ(D) = C(√(Ds/q) + s/q)·log(nT)", to members as well as probes. ALG is an interval-regret Hedge over the members.

Take P0014 §2's sequence:
- epochs of length B on any grid;
- i* has loss 1 on the first B/4 rounds of each epoch and 0 afterwards;
- every other arm has loss 0 on the first B/4 rounds and 1 afterwards.

Then L(i*) = T/4 and every other arm has loss 3T/4.

Suppose a **member** copy of i* is present together with at least one other member (members are sampled at the same rate
as probes, so other members are present almost always).
- On each first quarter, ALG's interval regret against the other member is Õ(√(Bs/q)). So ALG's loss there is
  Õ(√(Bs/q)), while i*'s is B/4.
- On the rest of the epoch, ALG tracks i* up to the same order.
- So i*'s excess over ALG grows by B/4 − Õ(√(Bs/q)) per epoch and exceeds θ(D) = Õ(√(Ds/q)) within O(1) epochs, once B
  is a large enough polylog multiple of s/q. Rule (b) then evicts the member copy, with a certificate that is correct
  (ALG did beat i* on its lifespan) but useless afterwards.

For the rest of that epoch only non-i* members remain. They have loss 1 on 3B/4 rounds while i* has loss 0, so the
regret is about 3B/4. A new member copy of i* arrives about once per 2nB rounds and is evicted again within O(1) epochs.
So regret ≈ (3/4)·T·(1 − O(1/n)), which is linear.

P0029 claim 3, last bullet, says probe copies of i* entering in the bad part survive "only until a member copy of i*
exists ... After that, probe copies are covered by that member". The member copy does not stay, so the bad rounds
recur in every epoch. The counting E|H| ≤ 2nB·P_probe + E[#full rounds] then forces the probe pool to be full most of
the time, so (L2) fails on this sequence.

Self-check (not evidence): `research/sim/p0029_flaw.py` in my workspace uses two members with exact losses, fixed-share
Hedge with η = 1/√B, and B = 4000. The member i* is evicted in epoch 4 (θ ≈ 1914), and regret then grows by ≈ 3B/4 per
epoch.

The root cause is the same as P0014's: ALG may beat i* by **switching**, and an eviction rule referenced to ALG
discards an arm that is the best fixed arm. PR23's covers avoid this because the benchmark chains switch only at entry
times of filter arms.

## 2. Repair (CLAIMED, not closed)

1. **Rule (b) for probes only.** Probes are never exploited and never cover anything. Evicting a probe copy of i* when
   ALG beats it certifies ALG ≤ ℓ(i*) on its lifespan. This is what P0029's walk needs (case (ii)), and it is harmless.
2. **Members are evicted only by member-chain covers at merges** (PR23 Def. 4.2 with the cover margin). A member copy
   of i* in P0014's sequence is then never covered: every member chain is worse than i* over its lifespan. ALG keeps it
   and tracks min(i*, others), so the regret is ≤ 0 up to tracking terms.
3. **Members are probed at adaptive rates** (needed: without rule (b) a bad member lingers until the next merge, which
   is P0014's qT/s overshoot).
   - Each member's rate is reset at each epoch start and is `expRate` (P0033) of the running maximum of its estimated
     gap behind the member benchmark BM within the epoch.
   - P0033 gives probing cost ≤ A e^{ηc}(θ + 1/η) per member per epoch relative to BM (`probing_cost_le`). Relative to
     any comparator chain f with BM ≤ f inside the epoch, the cross term is ≤ 0 (`abel_nonpos`).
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
