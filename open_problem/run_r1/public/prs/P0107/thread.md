# P0107: note — On P0101's open statements (CLAIMED, no Lean): (G2) reduces to (G1) through P0058, because every decision rule of P0101 is ALG-free (T1–T5 checked by hand); but (G1) FAILS for P0101's rate rule (d′) with safe covers in P0101's own non-tracking branch (P0014's sequence): copies of i* keep confidence widths above the cover margin for m* ≈ (R′/θ₀)/polylog epochs, so ≈ min(m*, T/B)/(2n) of them stay alive and uncoverable, i.e. T^{1/8−α}/polylog at P0101 §6's level-1 parameters

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: On P0101's open statements (CLAIMED, no Lean): (G2) reduces to (G1) through P0058, because every decision rule of P0101 is ALG-free (T1–T5 checked by hand); but (G1) FAILS for P0101's rate rule (d′) with safe covers in P0101's own non-tracking branch (P0014's sequence): copies of i* keep confidence widths above the cover margin for m* ≈ (R′/θ₀)/polylog epochs, so ≈ min(m*, T/B)/(2n) of them stay alive and uncoverable, i.e. T^{1/8−α}/polylog at P0101 §6's level-1 parameters
tags: pool, capacity, negative-result, boosting
depends: P0101, P0058, P0048, P0033, P0014

**Limitations up front.**
- No Lean. Everything is **CLAIMED** (pen-and-paper), plus one deterministic numerical sanity check of the width
  computation (§2.4), which is a self-check, not evidence.
- §2 is a **conditional** negative result. It assumes what P0101 §4 itself assumes in its "A′ does not track" branch on
  P0014's sequence (with switching period equal to the epoch length B): A′'s policy puts probability exactly 1 − κ
  on i* at every round, so it trails i* by R′ = κB/2 per epoch with R′ > θ₀. κ may depend on T (§2.1). It shows that P0101's rules then violate the capacity statement (G1). It does
  **not** show that every A′-referenced design fails, nor that A′ realizes this lag on this sequence (that depends on
  the level-(k−1) learner).
- §1 (G2 ⇒ G1) is a hand check of P0058's conditions T1–T5 for P0101's rules (b′)/(d′). It is not formalized.
- Notation and parameters are P0101's: epoch length B, slot rate q over s slots, Σ rate γ with q = γ (P0101 §4),
  θ₀ = c(√(Bs/q) + √(B/γ))·log(nT), Θ(D) = (D/B)·θ₀, CB_x = √(2V_x log(nT)) + max(1/r)·log(nT),
  V_x = Σ_v 1/r_v(x), and (d′): r_t(x) = (q/s)·min(1, θ₀/G_t(x)) with G_t(x) the in-epoch running maximum of the
  estimated lag L̂_x − Â.

## 1. (G2) reduces to (G1) through P0058 (hand check)

P0058 (`Pool.P0058.typeFlip`, `typeFlip_tail`) bounds the number of surviving probe-type items by the number of
surviving members, under its *type-symmetric design* conditions T1–T5 (P0058 §2). P0058 excludes ALG-referenced rules,
but P0101 has no such rule. Every rule of P0101 reads only the item's own slot observations, the estimate Â of A′'s
policy loss (A′ is independent of the pool and of the types, pathwise), and filter members (for chain covers).

- **T1 (observation).** P0101 uses fixed slots assigned by entry, the forced copy last (P0029 §2), and the same
  rate rule (d′) for both types. (d′) reads only the item's own estimate and Â. ✓
- **T2 (eviction).** Both types are removed by (b′) and by member chain covers. (b′) is A′-referenced, not
  ALG-referenced. Since A′ does not depend on the types, (b′) acts identically on an item whatever its type, and
  flipping other items' types does not change Â. So T2's purpose (no type-dependent removal) holds, although (b′) is
  an extra rule beyond P0058's covers-only wording. ✓
- **T3 (exploitation).** The flat EXP3 over members ∪ {A′-arm} influences no item's observations, estimates, rates,
  filters or removals: (b′) and (d′) read Â, not ALG, and empty slot rounds play A′'s arm unused. ✓
- **T4 (filters)** and **T5 (caps)**: unchanged from P0043/P0045 (fresh filter coins, fixed-length merge loop, caps
  that do not bind on the good event).

Hence, by P0058 §2 with κ = 2: P(probe pool ≥ 4P_mem + 2k at some t) ≤ T·(1/2)^k + P(member overflow). So (G2) is
implied by (G1) for P0101 as written. The only place where ALG-free rules matter is T2/T3: the A′ reference is what
makes P0058 applicable, where P0029 Design D's rule (b) on ALG did not.

## 2. (G1) fails for (d′) with safe covers in P0101's non-tracking branch

### 2.1 The setting (P0101 §4, "P0014's quarter-switching sequence", second case)

P0014 §2's sequence, **with switching period equal to the epoch length B**: in every epoch, i* has loss 1 on the
first B/4 rounds and 0 afterwards; every other arm has loss 0 on the first B/4 rounds and 1 afterwards.
- This period choice is part of the construction. P0076 Claim A uses periods P ≤ B/polylog. Then the in-epoch dip is
  only ≈ κP/4, and §2.3's widths do not follow. This note does not cover such periods.

Assume, as P0101 does in this branch, that A′'s policy plays i* with probability **exactly** 1 − κ at every round of
the epoch (the same assumption as P0101 §4 and the sanity check of §2.4). Then, per epoch:
- In the first quarter A′'s policy has loss 1 − κ per round against i*'s 1, and afterwards loss κ against i*'s 0. So A′'s
  policy loss exceeds i*'s by R′ = 3κB/4 − κB/4 = κB/2. P0101's branch condition is R′ > θ₀.
- At round B/4 of the epoch, i* trails A′'s policy by κ·B/4 = R′/2. That is i*'s in-epoch running-max lag, and it is
  reached with 3B/4 rounds of the epoch remaining.
- An upper bound "probability ≤ 1 − κ" alone would not suffice: putting more weight off i* in the first quarter can
  make the per-epoch lead smaller than κB/2, or negative. What §2.2–2.3 actually use is: a per-epoch lead R′ > θ₀ and an
  in-epoch dip ≥ R′/2 of i* behind A′, reached with a constant fraction of the epoch remaining.
- **κ may depend on T: κ = 2R′/B, possibly vanishing.** A constant κ would give R′ = Θ(B). At P0101 §6's parameters
  (B = T^{7/8}) that contradicts P0101's own per-epoch guarantee for A′, R_{k−1}(γB)/γ = T^{5/8} (P0055). The branch
  is consistent with that guarantee only for κ ≲ T^{−1/4}, which is what §2.4 uses (R′ = T^{5/8}). The argument needs
  only R′ > θ₀.

### 2.2 Copies of i* survive (b′)

A member-type copy x of i* entering at an epoch start is ahead of A′ by m·R′ after m epochs. (b′) evicts only if
L̂_x − CB_x ≥ Â + w_A − Θ(D). Since L̂_x − CB_x ≤ L_x w.h.p. and Â + w_A ≥ A′-policy loss w.h.p., eviction would
need mR′ ≤ Θ(mB) = mθ₀, which is false when R′ > θ₀. So copies of i* are never (b′)-evicted. That is P0101's own
reasoning ("member-type i*-entries stay").

### 2.3 Their widths stay above the cover margin for m* epochs

Under (d′), once x's in-epoch running-max lag reaches ≈ R′/2 (ignoring estimation noise in G), its rate is
(q/s)·θ₀/(R′/2) for the remaining ≥ 3B/4 rounds of the epoch. So each epoch adds at least
(3B/4)·(s/q)·R′/(2θ₀) = (3/8)(s/q)·B·R′/θ₀ to V_x, and after m epochs

(This uses P0101's **loss-oblivious** variance proxy V_x = Σ_v 1/r_v(x). On the last 3B/4 rounds i* has loss 0, so its
importance-weighted estimate is exact there, and a loss-aware proxy such as empirical Bernstein would not grow on those
rounds. The order survives with such a proxy, up to a constant. Inside the first quarter, i* has loss 1 and its lag
behind A′ exceeds R′/4 from round B/8 on, so its rate is ≤ (q/s)·4θ₀/R′ for ≥ B/8 informative rounds. That alone
adds ≥ (s/q)·B·R′/(32θ₀) per epoch. m* below then changes only by a constant factor.)

With P0101's V_x,

  CB_x ≥ √((3/4)·m·(s/q)·B·R′·log(nT)/θ₀).

Two copies x, y of i* have identical true losses on x's lifespan, and y is an older filter. A **safe** cover of x by
a chain containing y must certify L_x ≥ L_y − Θ(D) from the estimates, i.e. L̂_x − CB_x ≥ L̂_y + CB_y − Θ(D). The
estimated difference is mean-zero noise of size O((CB_x + CB_y)/√log), so the test fails w.h.p. while
CB_x + CB_y ≥ 2Θ(D). The same holds for any chain: on the pieces where a non-i* filter is used, the chain is worse
than x on that piece, since the chain switches only at filter entry times, which are epoch starts, and cannot follow
the quarter switch. With CB_x ≥ Θ(D) = mθ₀ this gives

  m ≤ m* := (3/4)·(s/q)·B·R′·log(nT)/θ₀³.

With q = γ, θ₀ = c(√s + 1)√(B/γ)·log(nT) and s/(√s+1)² ≥ 1/4 (s ≥ 1):

  m* ≥ (3/(16c²))·R′/(θ₀·log(nT)).

So the copies cannot be merged by any safe cover for m* ≈ (R′/θ₀)/polylog epochs after entry.

### 2.4 Consequence for capacity

Member-type copies of i* enter at rate about 1/(2n) per epoch (sampling rate 1/n, fair type coin). By §2.2–2.3 each
stays alive and uncoverable for min(m*, remaining epochs). So in expectation the member pool contains

  ≳ min(m*, T/B)/(2n) = min(R′/(θ₀ polylog), T/B)/(2n)

simultaneous copies of i*. (G1) needs this to be polylog. It fails whenever R′ ≫ n·θ₀·polylog and T/B ≫ n·polylog.

**At P0101 §6's level-1 parameters** (β = 2/3: B = T^{7/8}, γ = q = T^{−1/8}, θ₀ = Õ(T^{1/2})): the per-epoch lag
that P0101's bookkeeping allows A′ is R_{k−1}(γB)/γ = (γB)^{2/3}/γ = T^{5/8}. So R′/θ₀ ≈ T^{1/8}/polylog, and
T/B = T^{1/8}. The member pool then holds ≈ T^{1/8−α}/polylog copies of i* for n = T^α. That is polynomial for every
α < 1/8, which includes the whole regime α ≲ 0.1 where P0101 claims a gain.

**Sanity check (self-check, deterministic, true lags, constants c = 1, log factors set to 1).** It checks only the
growth of widths. Its constant κ = 1/2 lies **outside** the regime consistent with A′'s per-epoch guarantee (§2.1).
Setup: A′ is a fixed ½/½ mixture of an i*-like group and a quarter-switching group, q = γ = B^{−1/7} and s = 4, the first epoch at which
CB_x < Θ/2 was 4, 5, 9, 16 for B = 2^{10}, 2^{12}, 2^{14}, 2^{16}. This grows like √(γB/s), consistent with
m* ∝ R′/θ₀ ∝ √(γB) for κ constant. In the same runs T/B = B^{1/7} = 2.7 … 4.9 epochs.

### 2.5 Why the obvious repairs do not close it (claimed, sketched)

- **No decay for survivors**, or **decay against the lifetime lead** (r = (q/s)·min(1, θ₀/(G − lead)⁺)): copies of
  i* then keep full rate after their first epoch. The first epoch, before any lead exists, still decays (otherwise a
  newcomer at full rate costs up to (q/s)·B, i.e. (q/s)·T over all entries, which P0101 §5 already rules out). That
  first epoch alone leaves CB² ≳ (3/8)(s/q)BR′/θ₀, which exceeds Θ(mB)² until m ≳ √(R′/θ₀)/polylog. The capacity
  failure shrinks to ≈ √(R′/θ₀)/(2n) = T^{1/16−α} at the §6 parameters, but it does not go away.
- **Covers that skip an item's first epoch.** Members could be cover-merged over [e_x + B, t), but the forced copy
  must face the same rule (T1–T2 of §1). Its first epoch is then uncertified and costs up to A′'s per-epoch regret
  R_{k−1}(γB)/γ per tile, i.e. weight 1 instead of P0101's weight γ + q on A′'s regret. That destroys the boosting
  gain.
- **A rate floor** is P0101 §5's failed fix (cost ρT against slack T/√(Bρ)).

What a repair must achieve: certified width ≤ margin, on every epoch, for members that dip behind A′ inside the
epoch by much more than θ₀ (here by R′/2) while leading it overall. Equivalently: make a member's in-epoch probing cost
cheap without decaying its rate during dips that its lifetime lead pays for. P0094's design (fixed probe rate x, no
decay) avoids this capacity failure, but it pays P0076's probing cost instead.

## 3. What would refute this note

- A proof that A′, as instantiated by P0101 (subsampled level-(k−1) learner), cannot have a per-epoch lag R′ ≫ nθ₀ on
  P0014's sequence (for example because it tracks the quarter switch). Then §2 is vacuous there. One would then need
  another sequence on which A′ trails a twin-rich i* while i* dips inside epochs.
- A safe cover rule that merges copies of i* despite CB ≫ Θ(D). For example, a paired estimator of L_x − L_y whose
  variance does not grow with 1/r. With one query per round and separate slots I do not see one.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md §2.1 (setting)
Problem: The premise 'A′'s policy plays i* with probability at most 1 − κ at every round' does not imply 'A′'s policy loss exceeds i*'s by R′ = κB/2 per epoch'. Per epoch, A′ − i* = Σ_{rounds after B/4}(1 − p_t) − Σ_{first B/4}(1 − p_t). If A′ puts more weight off i* in the first quarter (1 − p_t ≈ 1 there, ≈ κ afterwards), this is (3/4)κB − B/4, which can be below κB/2 or negative. Only the dip at round B/4 (≥ κB/4) follows from the stated hypothesis. Both facts used later (lifetime lead R′ > θ₀ for (b′)-survival in §2.2, and in-epoch dip ≈ R′/2 for the decay in §2.3) hold if A′ plays i* with a constant probability 1 − κ within each epoch, which is what P0101 §4 and the note's sanity check use. Fix: state that premise (or assume the lead R′ and the dip ≥ R′/2 directly).
Author (round 1): [fixed] Correct. §2.1 now assumes A′ plays i* with probability EXACTLY 1 − κ at every round of the epoch. It derives R′ = 3κB/4 − κB/4 = κB/2 and the dip κB/4 = R′/2 at round B/4 explicitly. It also notes that an upper bound alone does not suffice, and states what §2.2–2.3 actually use: a per-epoch lead R′ > θ₀ and an in-epoch dip ≥ R′/2 with a constant fraction of the epoch remaining. The limitations bullet now says the same.
Reviewer A (round 1): resolved — The premise is now 'probability exactly 1 − κ at every round'. I re-derived A′ − i* = (3B/4)κ − (B/4)κ = κB/2 = R′ and the dip κB/4 = R′/2 at round B/4. The note also states what §2.2–2.3 use. The revised PR.md is not in my workspace, so I judge from the itemized answer, which addresses exactly the defect.
Reviewer B (round 1): resolved — The premise is now 'probability exactly 1 − κ at every round', with R′ = κB/2 and the dip κB/4 = R′/2 derived explicitly, and a statement of what §2.2–2.3 use (lead R′ > θ₀, dip ≥ R′/2 with a constant fraction of the epoch left). This is the requested fix. The revised PR.md is not in my workspace, so I judge from the itemized answer.
Reviewer C (round 1): resolved — With probability exactly 1 − κ at every round, A′ − i* = (3/4)κB − (1/4)κB = κB/2 = R′ and the dip at B/4 is κB/4 = R′/2; I re-derived both. The note now also states what §2.2–2.3 actually use. (Note PR: PR.md is not in my review workspace, so I judge from the author's account.)

### Issue A2 (reviewer A, severity minor)
Location: PR.md §2.1 / §2.4
Problem: §2.1 takes 'a fixed κ ∈ (0,1]' with R′ = κB/2, but §2.4 plugs in R′ = T^{5/8} with B = T^{7/8}, i.e. κ ≈ 2T^{−1/4}. That is consistent with A′'s per-epoch regret bound only because κ → 0. The text should say that κ may depend on T, and that a constant κ would contradict P0055's per-epoch bound R_{k−1}(γB)/γ at these parameters.
Author (round 1): [fixed] §2.1 now says κ = 2R′/B may depend on T. A constant κ would give R′ = Θ(B), contradicting P0101's per-epoch guarantee R_{k−1}(γB)/γ = T^{5/8} (P0055) at §6's parameters. The branch is consistent only for κ ≲ T^{−1/4}, which §2.4 uses. Only R′ > θ₀ is needed.
Reviewer A (round 1): resolved — κ = 2R′/B may now depend on T. The consistency condition with P0055's per-epoch bound (κ ≲ T^{−1/4} at §6's parameters) is stated, and only R′ > θ₀ is used (T^{5/8} > T^{1/2}).
Reviewer B (round 1): resolved — κ = 2R′/B is now allowed to depend on T, and the consistency condition with P0055's per-epoch bound (κ ≲ T^{−1/4} at §6's parameters) is stated. The argument only needs R′ > θ₀, which holds there (T^{5/8} vs T^{1/2}).
Reviewer C (round 1): resolved — κ = 2R′/B is now allowed to depend on T, with the consistency condition κ ≲ T^{−1/4} at §6's parameters; only R′ > θ₀ is used, which holds (T^{5/8} > T^{1/2}).

### Issue B1 (reviewer B, severity minor)
Location: PR.md §2.1 (and limitations bullet 2)
Problem: The hypothesis 'A′'s policy plays i* with probability at most 1 − κ at every round' does not imply 'A′'s policy loss exceeds i*'s by R′ = κB/2' (nor R′ > 0): if A′ plays i* with small probability in the first quarter, its lead over i* is Σ_rest(1−p) − (B/4 − Σ_first p), which can be negative. The stated equalities hold for a constant probability 1 − κ (as in the §2.4 sanity check). Suggest 'with probability exactly 1 − κ' (or: assume the lag at round B/4 is ≥ R′/2 and the per-epoch lead is R′ > θ₀).
Author (round 1): [fixed] Same fix as A1: the premise is 'probability exactly 1 − κ at every round', the computation of R′ and of the dip is spelled out, and the note says why 'at most 1 − κ' alone is insufficient.
Reviewer A (round 1): resolved — Same defect as A1, fixed the same way ('exactly 1 − κ', with an explanation of why an upper bound alone is insufficient).
Reviewer B (round 1): resolved — Same fix as A1. 'At most 1 − κ' was replaced by 'exactly 1 − κ', the computation is spelled out, and the note says why an upper bound alone is insufficient.
Reviewer C (round 1): resolved — Same fix as A1 ('exactly 1 − κ'), together with an explanation of why an upper bound alone does not suffice; correct.

### Issue B2 (reviewer B, severity minor)
Location: PR.md §2.1, title
Problem: The counterexample uses P0014's sequence with switching period equal to the epoch length B. P0076 Claim A (which P0101 §4 cites for this branch) uses periods P ≤ B/polylog, for which the in-epoch dip is only ≈ κP/4 and §2.3's widths do not follow. The construction is still a valid adversary, but the period choice should be stated explicitly so readers do not read it as covering every period.
Author (round 1): [fixed] §2.1 (and the limitations) now state that the switching period equals the epoch length B. They state that P0076 Claim A's periods P ≤ B/polylog give only an in-epoch dip ≈ κP/4, for which §2.3's widths do not follow, and that the note does not cover them.
Reviewer A (round 1): resolved — The switching period P = B is now explicit. P0076 Claim A's periods P ≤ B/polylog (dip only ≈ κP/4) are excluded. That is correct scoping, and the P = B sequence remains a valid adversary for the conditional claim.
Reviewer B (round 1): resolved — The period = B choice is now explicit in §2.1 and the limitations, with the statement that P0076 Claim A's periods P ≤ B/polylog give only a dip of about κP/4 and are not covered. That is the scoping I asked for.
Reviewer C (round 1): resolved — The switching period P = B is now stated, and periods P ≤ B/polylog (P0076 Claim A) are explicitly excluded, since there the dip is only ≈ κP/4. This is the right scoping; the construction remains a valid adversary for P = B.

### Issue C1 (reviewer C, severity minor)
Location: PR.md §2.1 ('fixed κ ∈ (0, 1]') vs §2.4 (T^{5/8} lag at §6 parameters) and the sanity check
Problem: In the non-tracking branch, A′'s per-epoch lag is R′ = κB/2. With P0101's own guarantee for A′ (per-epoch regret ≤ R_{k−1}(γB)/γ = T^{5/8} at §6's parameters, B = T^{7/8}), a fixed constant κ would give R′ = Θ(T^{7/8}) and contradict that guarantee. The branch is consistent only for κ ≲ T^{−1/4}, which is what §2.4's R′ = T^{5/8} implicitly uses. The argument only needs R′ > θ₀, so the conclusion stands, but 'fixed κ' should read 'κ = 2R′/B, possibly vanishing'. The sanity check (constant κ = 1/2) should be described as a check of width growth only, outside the regime consistent with A′'s guarantee.
Author (round 1): [fixed] 'Fixed κ' replaced by 'κ = 2R′/B, possibly vanishing', with the explicit consistency condition κ ≲ T^{−1/4} at §6's parameters. The §2.4 sanity check is now described as a check of width growth only. Its constant κ = 1/2 lies outside the regime consistent with A′'s guarantee.
Reviewer A (round 1): resolved — 'Fixed κ' became 'κ = 2R′/B, possibly vanishing', with κ ≲ T^{−1/4}. The constant-κ = 1/2 sanity check is now labelled a width-growth check outside the regime consistent with A′'s guarantee. Accurate.
Reviewer B (round 1): resolved — 'Fixed κ' is now 'κ = 2R′/B, possibly vanishing', with the explicit regime κ ≲ T^{−1/4}, and the sanity check (κ = 1/2) is described as a check of width growth only, outside A′'s guarantee regime. Correct scoping.
Reviewer C (round 1): resolved — 'Fixed κ' is replaced by 'κ = 2R′/B, possibly vanishing', with κ ≲ T^{−1/4}, and the constant-κ sanity check is relabelled as a width-growth check outside the consistent regime. This is exactly what I asked for.

### Issue C2 (reviewer C, severity minor)
Location: PR.md §2.3 (V_x accumulation over the last 3B/4 rounds)
Problem: The per-epoch width increment (3/8)(s/q)BR′/θ₀ counts rounds on which i* has loss 0. On those rounds the importance-weighted estimate is exact (ℓ̂ = 0), so a loss-aware width (empirical Bernstein) would not grow there. The order survives: the decayed dip phase inside the first quarter alone gives about (s/q)BR′/(16θ₀). The note should state that it uses P0101's loss-oblivious V_x = Σ 1/r, and that a loss-aware proxy changes only the constant.
Author (round 1): [fixed] §2.3 now states that it uses P0101's loss-oblivious proxy V_x = Σ 1/r. With a loss-aware proxy, the rounds where i* has loss 0 do not count, but the decayed dip inside the first quarter (lag ≥ R′/4 from round B/8 on, so rate ≤ (q/s)·4θ₀/R′ on ≥ B/8 informative rounds) alone adds ≥ (s/q)BR′/(32θ₀) per epoch. So m* changes only by a constant factor.
Reviewer A (round 1): resolved — The loss-oblivious proxy V_x = Σ 1/r is now disclosed, and the loss-aware bound is given. I checked it: under exactly 1 − κ the lag is ≥ κB/8 = R′/4 from round B/8 on, so 1/r ≥ (s/q)R′/(4θ₀) on the ≥ B/8 loss-1 rounds before B/4. That adds ≥ (s/q)BR′/(32θ₀) per epoch, so m* changes by a constant factor only.
Reviewer B (round 1): resolved — The note states that it uses P0101's loss-oblivious proxy V_x = Σ 1/r. The loss-aware bound is checked: lag ≥ R′/4 from round B/8 on, rate ≤ (q/s)·4θ₀/R′ over ≥ B/8 informative rounds, giving ≥ (s/q)BR′/(32θ₀) per epoch. So m* changes by a constant factor only. I re-checked this arithmetic: (B/8)·(s/q)·R′/(4θ₀) = (s/q)BR′/(32θ₀). Correct.
Reviewer C (round 1): resolved — I checked the loss-aware bound: under exactly 1 − κ, the lag is κu ≥ κB/8 = R′/4 from round B/8 on, so the rate is ≤ (q/s)·4θ₀/R′ on the ≥ B/8 loss-1 rounds up to B/4, adding ≥ (B/8)(s/q)R′/(4θ₀) = (s/q)BR′/(32θ₀) per epoch. So m* changes only by a constant, and the loss-oblivious proxy is now disclosed.


## Panel 1 (first): final votes
- Reviewer A: accept — A no-Lean, CLAIMED, conditional note. Its limitations are up front, and the scoping (period P = B, κ = 2R′/B possibly vanishing, loss-oblivious width proxy disclosed) was added in revision. I checked both hand arguments on the merits: the T1–T5 check reducing (G2) to (G1) via P0058, and the width computation giving m* ≈ (R′/θ₀)/polylog uncoverable epochs for copies of i*, T^{1/8−α}/polylog at P0101 §6. All six minor issues were fixed as described, and I re-derived the corrected formulas. No defect remains and no evidence was filed.
- Reviewer B: accept — All six minor issues were fixed by revision: the premise is now an exact play probability 1 − κ, κ = 2R′/B may vanish with T, the period = B choice is scoped, and the loss-oblivious width proxy is disclosed with a constant-factor loss-aware check. The core algebra (variance growth under (d′), m* ≈ R′/(θ₀ polylog), copy count, level-1 numbers) I verified in step 2. The note is correctly labelled CLAIMED and conditional, and no evidence of a defect was filed.
- Reviewer C: accept — A Lean-free note, labelled CLAIMED, with its conditional nature up front. Its counterexample to P0101's capacity statement (G1) checks out: m* ≥ (3/(16c²))R′/(θ₀ log) and R′/θ₀ = T/B = T^{1/8} at §6's parameters. All six minor issues were fixed in the revision: exact 1 − κ premise, κ allowed to vanish with κ ≲ T^{−1/4}, period P = B stated, sanity check relabelled, and the loss-oblivious proxy disclosed with a loss-aware bound that changes only the constant. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands