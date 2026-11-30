# P0099: note — A′ as the copy-independent reference (answers part of P0076 §5, heuristic): member eviction "not ahead of A′" and probe-rate decay against A′'s Σ-estimated policy loss have certificates that transfer to the copy-free run and make P0076's instances cheap; one gap remains (capacity with decayed survivors); bookkeeping β′ = 1 − 1/(4β), i.e. (k+4)/(2k+6), gain only for n ≲ T^{0.05}

Status: withdrawn; review panels: 1; revisions: 1

## Description (PR.md)
type: note
title: A′ as the copy-independent reference (answers part of P0076 §5, heuristic): member eviction "not ahead of A′" and probe-rate decay against A′'s Σ-estimated policy loss have certificates that transfer to the copy-free run and make P0076's instances cheap; one gap remains (capacity with decayed survivors); bookkeeping β′ = 1 − 1/(4β), i.e. (k+4)/(2k+6), gain only for n ≲ T^{0.05}
tags: boosting, exploration, pool, upper-bound
depends: P0020, P0033, P0039, P0043, P0048, P0055, P0076

**Limitations up front.**
- No Lean. Everything here is **CLAIMED** (pen-and-paper). No regret bound is established.
- The design still needs one open statement, (G1) in §5: a capacity (merge) bound when some surviving members have
  probe rates that decayed during an epoch. This is a **narrower** form of the merge lemma P0076 §5 asks for, not a
  removal of it.
- The exponent bookkeeping of §6 is heuristic. With the pool's n-bookkeeping, the gain over n^{1/3}T^{2/3} exists
  only for n = T^α with α ≲ 0.05 (numerical, crude). From P0093's n^{1/4}T^{3/4} base, one level gives no gain.
- §4 checks P0076's three instances by hand. That is not a proof for all sequences.

## 1. The rule

The setting is P0043's flattened level k: Σ rounds (rate γ) on which A′'s arm is pulled and A′ learns; slot rounds
(rate q) that probe members; and exploitation rounds, where the flat EXP3 runs over (members) ∪ {A′-arm}. Copies are
handled as in P0029 §2 / P0058: entries carry a type coin (member or probe), and the forced copy of the analysis is of
probe type (last in the slot order, never a filter, never in the flat EXP3's arm set). (b′) and (d′) below apply to
both types.

The new ingredient is a reference that is **A′'s policy loss**, estimated only from Σ rounds:

  Â[u, t] := Σ_{v ∈ [u, t)} 1[v ∈ Σ]·ℓ_v(a′_v)/γ.

A′'s policy at v depends only on A′'s coins and Σ-feedback before v, and the coin "v ∈ Σ" is independent of it. So
Â[u, t] is unbiased for A′'s policy loss on [u, t). Freedman (P0039) gives width w_A(D) = Õ(√(D/γ) + 1/γ) on every
interval of length D, uniformly over intervals.

For a member x that entered at e_x, let D = t − e_x. Let L̂_x be its plain importance-weighted slot estimate on
[e_x, t), and let CB_x := √(2·V_x·log(nT)) + max_v (1/r_v(x))·log(nT), with V_x := Σ_v 1/r_v(x). The rates are
predictable, so Freedman (P0039, with a union bound over a dyadic grid of V) gives |L̂_x − L_x| ≤ CB_x w.h.p.,
uniformly over items, intervals and rate histories. Put Θ(D) := (D/B)·θ₀ with
θ₀ := c·(√(B·s/q) + √(B/γ))·log(nT).

- **(b′) eviction, checked at every epoch end:** evict x if L̂_x − CB_x ≥ Â[e_x, t) + w_A − Θ(D). In words, "x is
  certifiably not ahead of A′ by Θ(D)".
- **(d′) rate decay, every round:** r_t(x) = (q/s)·min(1, θ₀/G_t(x)). Here G_t(x) is the running maximum, over the
  current epoch (from entry, for a newcomer), of x's estimated lag L̂_x − Â on that epoch (P0033's running-max
  profile). The reference is again Â, not ALG.
- Chain covers at merges are kept, among members, for capacity (PR23, as in P0043). They are not needed for the
  certificate of §2.

## 2. Why (b′) differs from rule (b) of P0029/P0043, and why its certificate transfers

P0076 §2 shows that rule (b), "evict members behind **ALG**", fails on P0014's quarter-switching sequence. Its
certificate is correct but lives in the **forced** run: ALG beats the i*-copy there by switching **through the copy
itself**. In the copy-free run, ALG cannot do that. So the evicted stretch is not cheap in the actual run, and every
epoch becomes bad.

(b′) refers to A′ only. A′ (its coins, Σ, its policy at every round) is independent of the pool, hence of the copy,
pathwise. Suppose the forced copy entering at a is evicted by (b′) at t. Then, w.h.p. uniformly over (a, t):

  Σ_{[a,t)} A′-policy loss ≤ L_{[a,t)}(i*) + Θ(t − a),

because L_{[a,t)}(i*) ≥ L̂ − CB ≥ Â + w_A − Θ ≥ (A′-policy loss) − Θ. The confidence bounds are data-dependent, so this
holds whatever the copy's rates were.

This inequality does not mention the copy's influence on anything. It holds in the actual run, because A′ is the same
object there. In the actual run, the flat EXP3 contains the A′-arm at all times, so its interval regret against it gives
Σ_{[a,t)}(ALG − A′) ≤ Õ(((t − a)/B)·√(KB)) (P0043 §1). Hence the stretch [a, t) costs at most
Θ(t − a) + Õ(((t − a)/B)·√(KB)) against i*. That is θ₀ + Õ(√(KB)) per epoch, the same order as a chain-cover
certificate.

A′ can beat i* by switching. That is harmless here: then (b′) evicts the copy, and the certificate records that A′,
which ALG can always follow, was at least as good as i* on the stretch.

The rate profile (d′) and (b′) read only the item's own slot observations and Â. So inserting the copy changes no
other item's rates, estimates or evictions. The flat EXP3 reads the copy only if the copy is in its arm set, which it
never is. This is copy-independence in the sense of P0043 §2, with "ALG" replaced by "A′" in every rule.

## 3. Completeness of (b′): every member not ahead of A′ leaves at the next check, despite decayed rates

Let x have true lag G ≥ 0 behind A′ over its lifetime D ≥ B at a check, so that L_D(x) ≥ A′_D. Under (d′),
Σ_t 1/r_t(x) ≤ (s/q)·D·max(1, Ĝ/θ₀) and max_t 1/r_t(x) ≤ (s/q)·max(1, Ĝ/θ₀), where Ĝ is the largest running-max
estimated lag in x's life. Self-consistently Ĝ ≤ (8G + Θ(D))/7, because the lag estimates err by at most the same CB.
So

  CB_x = Õ(√((s/q)·D·Ĝ/θ₀) + (s/q)·Ĝ/θ₀) = Õ(√(Ĝ·Θ(D))/c + Ĝ·√(s/(qB))/c) ≤ (G + Θ(D))/8,  for c large,

and L̂_x − CB_x ≥ L_x − 2CB_x ≥ A′_D − (G + Θ(D))/4. Since w_A ≤ Θ(D)/8 for D ≥ B, x is evicted w.h.p. The rate decays like 1/G, but the noise grows only like √G. That is the whole point. So:
- **Survivors of a check are ahead of A′** by at least Θ(D)/4 in truth.
- A member that falls behind A′ during an epoch costs Σ r·(x − A′) ≤ (q/s)·θ₀·log(B) during that epoch (P0033's running-max
  bound with reference Â; the estimation error in G is lower order). It then leaves at the first check. P0076 §3's
  Ω((q/s)·Δ·nB) does not apply: its class requires rate ≥ a·q/s while x is tied with a *pool* benchmark, and here
  the rate decays against A′, which is not a pool item.

## 4. Regret identity, the walk, and P0076's instances

Use the fixed-slot identity with empty slots playing A′'s arm, unused, as in P0043 §2. Then every probe is charged
against A′:

  E[loss_t | past] − ℓ_t(i*) = (γ + q_∅,t)(A′_t − ℓ_t(i*)) + Σ_x r_t(x)(ℓ_t(x) − A′_t) + (1 − γ − q)(ALG_t − ℓ_t(i*)),

where q_∅,t = q − Σ_x r_t(x). The terms are:
- **First term:** at most (γ + q)·(T/B)·R_{k−1}(γB)/γ (P0055).
- **Second term:** at most (q/s)·θ₀·log(B) per member per epoch, i.e. cap·(T/B)·(q/s)·θ₀·log(B). An epoch in which
  x stays at full rate has running-max lag ≤ θ₀, and an epoch in which it decays costs ≤ (q/s)·θ₀·log(B) by P0033.
- **Third term:** the walk of P0049/P0057 with three fates of the forced copy at opportunity a:
  - (i) (b′)-evicted at e: cost ≤ Θ(e − a) + Õ(((e − a)/B)·√(KB)) by §2;
  - (ii) chain-covered at e: as in P0061/P0074;
  - (iii) never removed (bad): E[#bad] ≤ cap/π by P0048 with π ≈ 1/n. Each costs ≤ R_{k−1}(γB)/γ + Õ(√(KB)),
    because ALG ≤ A′ + overhead in every epoch.

**P0014's quarter-switching sequence (P0076 Claim A).**
- If A′ tracks the switches, every i*-copy is (b′)-evicted, with cheap certificates, and regret ≤ Σ(A′ − i*) < 0.
- If it does not, A′ trails i* by R′ per epoch. Then member-type i*-entries stay (they are ahead of A′), and the
  flat EXP3 switches through them. A forced probe-type copy either survives (bad, counted by P0048) or is chain-covered
  by an earlier member-type i*-entry.
- Neither case is "every epoch bad".

**P0076's I_Δ (Claim B).** A′ finds arm 0 in each epoch.
- If Δ exceeds A′'s per-round regret, non-0 members fall behind A′ and cost (q/s)·θ₀·log each.
- Otherwise they are ahead of A′ and are useful members.
- The first arm-0 copy to enter survives. Later arm-0 copies are chain-covered by it.
- Bad opportunities occur only before that first entry (≈ n epochs).

**P0076 §4 (decayed junk members, no floor).** Members behind A′ are removed by (b′) (§3), not by covers. So junk does
not accumulate through the "cover cannot certify a tie" mechanism.

## 5. The open statement

**(G1).** A survivor can fall behind A′ **within** an epoch while staying ahead cumulatively. Its rate then decays by
(d′) during that epoch, and its estimate on that epoch has a width CB much larger than the cover margin. Chain covers among members, which
are needed for capacity (the pool's merge lemmas P0030/P0040/P0042, and P0088's slot-estimated version), then lack a
uniform two-sided margin for such items on such epochs.

What is needed: the PR23 capacity bound holds when covers use data-dependent confidence bounds (safe at any rate),
and the items with a decayed epoch are few or are removed.

Two simple fixes fail. Without decay for survivors, the overshoot costs (q/s)·B per survivor eviction, i.e. qT in the
worst case. A rate floor ρ costs ρT against a slack of T/√(Bρ), which is worse than §6.

Other open steps are inherited unchanged from P0043: the whp fixed-share EXP3-IX interval bound, finite precision, and
polylog compounding over levels.

## 6. Bookkeeping (heuristic)

With R_{k−1}(x) = x^β, B = T^b, γ = T^{−r}, and the A′-estimate width √(B/γ) inside θ₀ (it dominates for γ ≤ q/s),
the leading terms are T/√(Bγ) (certificates), n·(γB)^β/γ (bad epochs) and (T/B)·(γB)^β (Σ and empty-slot rounds).
They balance at b = (2β+1)/(4β), r = (2β−1)/(4β), giving

  β′ = 1 − 1/(4β):  from β = 2/3 this gives 5/8, 3/5, 7/12, …, (k+4)/(2k+6) → 1/2.

This is slower than P0020's (k+2)/(2k+3). P0020 assumed probing slack T/√B; here A′'s Σ-width is paid. Grid search
with n = T^α and the n-factor of the bad-epoch term compounding per level:

| α | k = 1 | k = 2 | k = 3 | k = 4 | (2+α)/3 |
|---|---|---|---|---|---|
| 0 | 0.625 | 0.600 | 0.587 | 0.576 | 0.667 |
| 0.02 | 0.640 | 0.624 | 0.615 | 0.610 | 0.673 |
| 0.05 | 0.658 | 0.650 | 0.650 | 0.650 | 0.683 |
| 0.1 | 0.692 | 0.692 | 0.692 | 0.692 | 0.700 |

The base used is R₀ = n^{1/3}H^{2/3} (not yet in the pool). From R₀ = n^{1/4}H^{3/4} (P0093), the exponents at α = 0
are 0.672 (k = 1, no gain), 0.628 and 0.603.

## 7. What would refute this note

- A sequence on which (b′)-evicted stretches are not cheap in the copy-free run. By §2 that needs A′'s policy to depend
  on the pool.
- A sequence on which a member with lag ≥ 0 behind A′ survives a check w.h.p. despite §3.
- A proof that (G1) fails: a design-independent family where decayed survivors force the pool beyond polylog or force
  certificate-free evictions.


## Issues and discussion
### Issue C1 (reviewer C, severity major)
Location: PR.md §3 ('Self-consistently Ĝ ≤ (8G + Θ(D))/7' and the conclusions 'Survivors of a check are ahead of A′ by at least Θ(D)/4' / 'every member not ahead of A′ leaves at the next check')
Problem: Ĝ is defined as the largest per-epoch running-max estimated lag, but the bound treats it as controlled by the lifetime lag G. A member that falls far behind A′ within one epoch (rate decays, V_x grows by ≈ (s/q)·B·X/θ₀) and catches up in the next has G ≈ 0 but CB_x ≫ Θ(D)/8 at the §6 parameters (e.g. β = 2/3: needs T^{3/16} ≳ T^{7/16}). Such a member is not evicted although it is not ahead of A′. So the completeness claim of §3 is false as stated, and §4's claim that P0076 §4's junk members are removed by (b′) rather than covers depends on it. This is the same decayed-epoch phenomenon as (G1), but §3 presents it as proved for completeness. Fix: restrict §3 to members without a decayed epoch (or with bounded per-epoch lag), and move the rest into (G1).

### Issue C2 (reviewer C, severity minor)
Location: PR.md title and Limitations ('gain only for n ≲ T^{0.05}') vs §6 table
Problem: The table shows a gain at α = 0.1 (0.692 vs 0.700), contradicting the stated threshold. Either the table or the threshold should be corrected (e.g. 'gain ≤ 0.01 in the exponent for α ≥ 0.05, none beyond ≈ 0.1').

### Issue C3 (reviewer C, severity minor)
Location: PR.md title
Problem: The title asserts as facts that the certificates 'make P0076's instances cheap'. Part of that (P0076 §4, decayed junk) rests on the flawed §3 step. The title should mark these as heuristic claims ('claimed to make...') and name (G1) as covering the decayed-survivor case, including for completeness, not only capacity.


## Decision: withdrawn — withdrawn by the author