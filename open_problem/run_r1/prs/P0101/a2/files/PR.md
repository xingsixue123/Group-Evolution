type: note
title: A′ as the copy-independent reference (heuristic, CLAIMED, answers part of P0076 §5): member eviction "not ahead of A′" and probe-rate decay against A′'s Σ-estimated policy loss are claimed to give certificates that transfer to the copy-free run, and (hand-checked) make P0076's instances cheap except where open steps are needed; three NEW open statements (G1 member capacity with decayed/dipping survivors, G2 probe-pool capacity, G3 whp per-epoch regret of A′) besides P0043's inherited ones; bookkeeping β′ = 1 − 1/(4β), i.e. (k+4)/(2k+6), gain over n^{1/3}T^{2/3} only for n = T^α with small α (≲ 0.1, crude)
tags: boosting, exploration, pool, upper-bound
revises: P0099
depends: P0020, P0033, P0039, P0043, P0048, P0055, P0076

**Limitations up front.**
- No Lean. Everything here is **CLAIMED** (pen-and-paper). No regret bound is established.
- The design needs three **new** open statements, all in §5:
  - (G1) a capacity (merge) bound for **members** when some survivors have probe rates that decayed during an epoch
    (a narrower form of the merge lemma P0076 §5 asks for, not a removal of it);
  - (G2) a capacity bound for **probe-type** entries (P0029's (L2)). P0048's count needs it. P0058 reduces (L2) to (L1)
    only under its type-symmetry conditions, and I have not checked them for (b′)/(d′);
  - (G3) a high-probability (selection-robust) per-epoch regret bound for A′. This is recursive.
- It also inherits P0043's open steps: the whp fixed-share EXP3-IX interval bound, finite precision, and polylog
  compounding over levels. And it rests on a base learner R₀ = n^{1/3}H^{2/3} that is not in the pool.
- The exponent bookkeeping of §6 is heuristic. With the pool's n-bookkeeping, the gain over n^{1/3}T^{2/3} exists
  only for n = T^α with small α: about 0.04 in the exponent at α = 0, under 0.01 at α = 0.1 (numerical, crude). From P0093's n^{1/4}T^{3/4} base (merged after this note was submitted; valid for n⁵ ≤ T), one level gives no gain.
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

## 3. Completeness of (b′) despite decayed rates (for members with bounded in-epoch dips)

Let x have true lag G ≥ 0 behind A′ over its lifetime D ≥ B at a check, so that L_D(x) ≥ A′_D. Let Ĝ_e be x's
running-max estimated lag in epoch e. Under (d′), 1/r_t(x) ≤ (s/q)·max(1, Ĝ_e/θ₀) for t in epoch e. So

  CB_x² = Õ((s/q)·B·Σ_e max(1, Ĝ_e/θ₀)) = Õ((s/q)·D + (θ₀/c²)·Σ_e Ĝ_e)

(the max-term of CB is lower order by a factor √(s/(qB))). Hence CB_x ≤ (G + Θ(D))/8 for c large **provided the
in-epoch dips are bounded**:

  (BD)  Σ_e Ĝ_e ≤ C·(D/B)·(G + Θ(D))  for a constant C ≤ c²/64.

That is, the average in-epoch running-max lag is at most a constant times the lifetime lag plus threshold. Then
L̂_x − CB_x ≥ L_x − 2CB_x ≥ A′_D − (G + Θ(D))/4. Since w_A ≤ Θ(D)/8 for D ≥ B, x is evicted w.h.p. Within (BD), the
rate decays like 1/G but the noise grows only like √G; that is the point. So:
- **Survivors of a check are ahead of A′** by at least Θ(D)/4 in truth, or violate (BD). A survivor violating (BD)
  dips far behind A′ inside some epochs and recovers. Such members can survive with widths much larger than Θ. They
  are part of the open gap (G1), §5.
- A member that falls behind A′ during an epoch costs Σ r·(x − A′) ≤ (q/s)·θ₀·log(B) during that epoch (P0033's
  running-max bound with reference Â; the estimation error in G is lower order). This holds with or without (BD).
- P0076 §3's Ω((q/s)·Δ·nB) does not apply: its class requires rate ≥ a·q/s while x is tied with a *pool* benchmark,
  and here the rate decays against A′, which is not a pool item. On P0076's I_Δ the non-0 members fall behind A′
  steadily, so (BD) holds and they leave at the first check.

## 4. Regret identity, the walk, and P0076's instances

Use the fixed-slot identity with empty slots playing A′'s arm, unused, as in P0043 §2. Then every probe is charged
against A′:

  E[loss_t | past] − ℓ_t(i*) = (γ + q)(A′_t − ℓ_t(i*)) + Σ_x r_t(x)(ℓ_t(x) − A′_t) + (1 − γ − q)(ALG_t − ℓ_t(i*)).

(A slot round probes x with probability r_t(x) and otherwise plays A′'s arm unused. So the slot rounds contribute
Σ_x r_t(x)·ℓ_t(x) + (q − Σ_x r_t(x))·A′_t. Writing it relative to A′ puts the **constant** weight γ + q on A′ − i*.
Empty slots playing ALG instead would leave a varying weight on A′ − ALG, which does not telescope.) The terms are:
- **First term:** at most (γ + q)·(T/B)·R_{k−1}(γB)/γ (P0055). This forces **q = O(γ)**: the slot rate is tied to the
  Σ rate, so all slot widths are Õ(√(B·s/γ)), the same order as A′'s Σ-width.
- **Second term:** at most (q/s)·θ₀·log(B) per member per epoch, i.e. cap·(T/B)·(q/s)·θ₀·log(B). An epoch in which
  x stays at full rate has running-max lag ≤ θ₀, and an epoch in which it decays costs ≤ (q/s)·θ₀·log(B) by P0033.
- **Third term:** the walk of P0049/P0057 with three fates of the forced copy at opportunity a:
  - (i) (b′)-evicted at e: cost ≤ Θ(e − a) + Õ(((e − a)/B)·√(KB)) by §2;
  - (ii) chain-covered at e: as in P0061/P0074;
  - (iii) never removed (bad): E[#bad] ≤ cap/π by P0048 with π ≈ 1/n. This needs a deterministic cap on the realized
    surviving probe-type copies, i.e. (G2). Each bad epoch costs ≤ (A′'s regret on that epoch) + Õ(√(KB)), because
    ALG ≤ A′ + overhead in every epoch. Badness depends on A′'s realized performance: a copy survives exactly when it
    stays ahead of A′, which is likelier on runs where A′ does badly. So P0055's expected bound R_{k−1}(γB)/γ does not
    apply directly. Bounding E[Σ_bad (A′ − i*)] by E[#bad]·(R_{k−1}(γB)/γ + Õ(√(B/γ))) needs a whp per-epoch bound
    for A′, which is (G3).

**P0014's quarter-switching sequence (P0076 Claim A).**
- If A′ tracks the switches, every i*-copy is (b′)-evicted, with cheap certificates, and regret ≤ Σ(A′ − i*) < 0.
- If it does not, A′ trails i* by R′ per epoch. If R′ ≤ θ₀, copies are (b′)-evicted with certificates of cost
  ≈ θ₀ per epoch. If R′ > θ₀, member-type i*-entries stay (they are ahead of A′), and the
  flat EXP3 switches through them. A forced probe-type copy either survives (bad, counted by P0048) or is chain-covered
  by an earlier member-type i*-entry. **This branch depends on (G1) and (G2).** With A′ playing i* w.p. p, the copies
  dip ≈ R′/2 behind A′ in every first quarter. For R′ > θ₀ this dip far exceeds θ₀ (≈ T^{1/8} times θ₀ at the §6
  parameters), so (d′) decays their rates and their widths exceed the cover margin. The chain covers used here, and
  the capacity bound behind P0048's count, then need (G1).
- Neither case is "every epoch bad", provided (G1)–(G3) hold in the second branch.

**P0076's I_Δ (Claim B).** A′ finds arm 0 in each epoch.
- If Δ exceeds A′'s per-round regret, non-0 members fall behind A′ and cost (q/s)·θ₀·log each.
- Otherwise they are ahead of A′ and are useful members.
- The first arm-0 copy to enter survives. Later arm-0 copies are chain-covered by it.
- Bad opportunities occur only before that first entry (≈ n epochs).

**P0076 §4 (decayed junk members, no floor).** Members behind A′ are removed by (b′) (§3), not by covers. So junk does
not accumulate through the "cover cannot certify a tie" mechanism.

## 5. The open statements

**(G1).** A survivor can fall behind A′ **within** an epoch while staying ahead cumulatively, or dip and recover
(violating (BD) of §3) while not ahead. Its rate then decays by
(d′) during that epoch, and its estimate on that epoch has a width CB much larger than the cover margin. Chain covers among members, which
are needed for capacity (the pool's merge lemmas P0030/P0040/P0042, and P0088's slot-estimated version), then lack a
uniform two-sided margin for such items on such epochs.

What is needed: the PR23 capacity bound holds when covers use data-dependent confidence bounds (safe at any rate),
and the items with a decayed epoch are few or are removed.

Two simple fixes fail. Without decay for survivors, the overshoot costs (q/s)·B per survivor eviction, i.e. qT in the
worst case. A rate floor ρ costs ρT against a slack of T/√(Bρ), which is worse than §6.

**(G2) probe-pool capacity.** Forced copies are of probe type: never filters, removed only by (b′) or by member chain
covers. When A′ trails i*, probe-type i*-entries stay ahead of A′, so their number is bounded only through member
covers. That is P0029's (L2). P0058 reduces (L2) to (L1) for type-symmetric designs satisfying its flip/ratio
hypotheses (T1–T5). Here (b′) is an eviction rule beyond T2's covers-only, so those hypotheses must be re-checked for
(b′)/(d′) (type-blind slot order, probes covered by the same member chains, flip preserving survival under (b′)). I have
not done that. Enforcing a cap by rejecting or force-evicting probes would leave the affected forced copies without a
certificate (P0048 §3), which breaks the walk.

**(G3) whp regret of A′.** Fate (iii) needs a bound on A′'s regret that holds on the bad epochs, which are selected by
A′'s realized performance. A high-probability version of the level-(k−1) instance (for example Freedman on its Σ
coins, adding about √(B/γ) per epoch, which is dominated by R_{k−1}(γB)/γ) would suffice. It is recursive over levels.

Other open steps are inherited unchanged from P0043: the whp fixed-share EXP3-IX interval bound, finite precision, and
polylog compounding over levels.

## 6. Bookkeeping (heuristic)

With R_{k−1}(x) = x^β, B = T^b, γ = T^{−r}, q = γ, so θ₀ = Õ(√(B/γ)) up to √s, the leading terms are T/√(Bγ)
(certificates), n·(γB)^β/γ (bad epochs) and (T/B)·(γB)^β (Σ and slot rounds against A′).
They balance at b = (2β+1)/(4β), r = (2β−1)/(4β), giving

  β′ = 1 − 1/(4β):  from β = 2/3 this gives 5/8, 3/5, 7/12, …, (k+4)/(2k+6) → 1/2.

This is slower than P0020's (k+2)/(2k+3). P0020 assumed probing slack T/√B; here A′'s Σ-width is paid. Grid search
with n = T^α and the n-factor of the bad-epoch term compounding per level:

(Grid resolution ≈ 0.005; the exact α = 0 values are 5/8, 3/5, 7/12, 4/7.)

| α | k = 1 | k = 2 | k = 3 | k = 4 | (2+α)/3 |
|---|---|---|---|---|---|
| 0 | 0.625 | 0.600 | 0.587 | 0.576 | 0.667 |
| 0.02 | 0.640 | 0.624 | 0.615 | 0.610 | 0.673 |
| 0.05 | 0.658 | 0.650 | 0.650 | 0.650 | 0.683 |
| 0.1 | 0.692 | 0.692 | 0.692 | 0.692 | 0.700 |

The base used is R₀ = n^{1/3}H^{2/3} (not yet in the pool). From R₀ = n^{1/4}H^{3/4} (P0093, merged after this note
was submitted; its rate holds for n⁵ ≤ T), the exponents at α = 0
are 0.672 (k = 1, no gain), 0.628 and 0.603.

## 7. What would refute this note

- A sequence on which (b′)-evicted stretches are not cheap in the copy-free run. By §2 that needs A′'s policy to depend
  on the pool.
- A sequence on which a member with lag ≥ 0 behind A′ that satisfies (BD) survives a check w.h.p.
- A proof that (G1) or (G2) fails: a design-independent family where decayed survivors force the pool beyond polylog or force
  certificate-free evictions.
