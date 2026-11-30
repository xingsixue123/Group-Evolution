type: note
title: A candidate probe rule for P0108's hypothesis (P) (CLAIMED, no Lean; the first version's certificate was false and is repaired here): personal EXP3-IX on slot rounds, mixed toward its ALG arm (r ≤ 1 − p_min), evicted at own-thread boundaries when r ≤ p_min (p_min = 1/polylog ≫ γ′ = Θ(1/√m)); a stalling junk probe is evicted at its next boundary; claimed (i), and (iii) via two-sided control of the ALG arm on the whole record; (ii) only in the weaker form Λ(D) = Õ(√(D/x)), with near-tie completeness conditional on an unchecked dip bound; leftover = P0108's (L2)
tags: exploration, pool, upper-bound, certificate
depends: P0108, P0047, P0100, P0092, P0057, P0086

**Limitations up front.**
- No Lean. Everything is **CLAIMED** (pen-and-paper). The simulations of §4 are **sanity checks only**: i.i.d. or
  two-phase sequences, not adversarial or switching ones (P0014's quarter sequence is not simulated).
- **Revision.** The first version (no mixing) had a **false certificate** (review issues B1, C1). When x is strongly
  preferred (r → 1), the IX estimate of the ALG arm stalls, so x's estimated lead is capped near log(1/γ′)/η′. A short
  bad stretch then evicts x although it is ahead of ALG by Θ(m). The rule is now repaired by mixing toward the ALG arm
  (§2), and the certificate is re-argued (§3(iii)), still CLAIMED.
- It addresses only P0108's hypothesis (P). P0108's other open steps ((L2), the threaded walk with (b)-ends,
  concentration, member capacity on L̃, finite precision) are untouched.
- **(ii) is weaker than P0108's statement.** A probe behind ALG is removed once its lag reaches Λ(D) = Õ(√(D/x))
  (x = q/s, all-round units), not Õ(√D). The near-tie part (ii-b) depends on an **unchecked** dip-length condition
  (§3(ii-b)). The step from slot units to all-round units in (iii) is argued, not checked in detail.
- **Constants** K, K′, K″ are polylog. (iii) needs K″·log(K−1) ≥ c·(K′·log(1/δ) + K·√log(1/δ) + K/K′), so
  K″ = Θ(K′·log(1/δ)/log(K−1)) (up to the other terms). This factor enters (i)'s cost, as stated there.

## 1. The conflict, restated

In P0108 §2.1, a probe x's personal learner cuts its play rate r. Once r falls to the order of the IX parameter, the IX
estimate of x stalls, and neither rule (b) nor a member cover fires: x lingers as a zombie. The proposal here has two
parts:
- evict on the personal probability itself, at a threshold p_min far above the IX parameter;
- keep the other (ALG) arm observed at rate ≥ p_min at all times, so that its estimate never stalls.

## 2. The rule

Probe x has a personal two-armed learner {play x, play ALG (unused)} acting on x's slot rounds only. m is the number
of x's slot rounds since x's entry, and all quantities are in slot-round units.
- **IX parameter** γ′_m := 1/(K′√m). **Learning rate** η′_m := 1/(K″√m). **Threshold** p_min := 1/K.
- **EXP3 weights:** ρ_u := e^{−η′_u L̂_x}/(e^{−η′_u L̂_x} + e^{−η′_u L̂_ALG}).
- **Played probability of x (mixed toward ALG):** r_u := (1 − p_min)·ρ_u. So the ALG arm has probability
  1 − r_u ≥ p_min at every slot round.
- **Estimates** (with the played probabilities):
  L̂_x := Σ ℓ_u(x)·1[x played]/(r_u + γ′_u) and L̂_ALG := Σ ℓ_u(ALG)·1[ALG played]/(1 − r_u + γ′_u).
- **Rule (b′)**, checked at x's own-thread boundaries (P0057's ev_dvd): evict x if r ≤ p_min. Since
  r = (1 − p_min)ρ, this is ρ ≤ p_min/(1 − p_min), i.e. η′(L̂_x − L̂_ALG) ≥ log((1 − p_min)/p_min) − O(1).
- **Member covers** are unchanged (P0108 §2), with margin θ(D) + C₂√(D/x) (§3(ii-b)).

## 3. Arguments (CLAIMED)

**(i) Cost.**
- x's probing cost relative to ALG is Σ_slot r_u(ℓ_u(x) − ℓ_u(ALG)) = (1 − p_min)·Σ ρ_u(ℓ_u(x) − ℓ_u(ALG)). Mixing toward
  the ALG arm costs nothing relative to that arm.
- The ALG arm's loss sequence does not depend on x's learner, because ALG never reads probes (P0108 §2). So it is
  oblivious for the personal learner.
- Σ ρ_u(ℓ(x) − ℓ(ALG)) is the regret of anytime EXP3-IX (with exploration on one arm) against the ALG arm:
  O(log 2/η′ + η′·m/p_min + γ′m/p_min).
- With η′ = 1/(K″√m) and γ′ = 1/(K′√m), the cost is O((K″ + K/K″ + K/K′)·√m) = Õ(√(x·D_x)) slot-units, as (P)(i)
  asks. The constants include the K″ factor named in the limitations.

**(iii) Certificates.** Let x be (b′)-evicted at a boundary e, with entry a and m slot rounds.
- *Threshold.* L̂_x − L̂_ALG ≥ (log((1−p_min)/p_min) − O(1))/η′ = Θ(K″ log K)·√m.
- *Copy side (one-sided).* Neu's one-sided bound gives L̂_x ≤ L_x^slot + (K′/2)·√m·log(m/δ). Here γ′ varies with m.
  The extension of P0047 (stated there for one fixed γ) to a nonincreasing schedule is the standard one: Neu's lemma
  with α_t = 2γ′_t, plus a union bound over m. It is **not** proved in P0047, and is CLAIMED here.
- *ALG side (two-sided, on the whole record).* Because 1 − r_u ≥ p_min at every slot round:
  - the IW increments of L̂_ALG have conditional second moment ≤ 1/p_min;
  - its downward IX bias is Σ ℓγ′_u/(1 − r_u + γ′_u) ≤ Σ γ′_u/p_min ≤ (2K/K′)√m.
  Freedman (P0100, applied over the whole record, with no splitting) gives
  L̂_ALG ≥ L_ALG^slot − (2K/K′)√m − O(√(K·m·log(1/δ))). This replaces the first version's splitting step, which was
  wrong: it bounded only the estimated difference on the early stretch, not the true L_ALG there (issues B1, C1).
- *Combination.* L_ALG^slot − L_x^slot ≤ −Θ(K″ log K)√m + (K′/2)√m·log(m/δ) + (2K/K′)√m + O(√(K m log(1/δ))),
  which is ≤ 0 under the constant condition of the limitations.
- *All rounds.* The slot rounds are an independent x-fraction of [a, e), so Azuma on the slot coins (P0092) gives
  ALG − L_{i*} ≤ O(√(D·log(1/δ)/x)) in all-round units. That is the same order as the margin Θ(K″log K)·√(D/x), and is
  absorbed by a constant in K″. Hence (b′)-records cost ≤ 0. This step is argued, not checked in detail.
- **Counterexample of the first version, now handled** (B1/C1): x = 0, ALG = 1 for m₁ slot rounds, then x = 1,
  ALG ~ Bernoulli(1/2). With mixing, the ALG arm keeps being observed at rate ≥ p_min while x leads. So L̂_ALG tracks
  L_ALG, the estimated lead tracks the true lead, and x can be evicted only once the true cumulative lead has reversed
  by Θ(K″ log K)√m. §4 table 2 illustrates this.

**(ii-a) Probes behind ALG are removed.**
- While r ≥ p_min, the relative IX bias of L̂_x is ≤ γ′/(r + γ′) ≤ K/(K′√m). If x's true slot-lag behind ALG is g·m with
  g√m ≥ C₁, then L̂_x − L̂_ALG reaches the threshold, where C₁ = c·(K″ log K + K/K′ + √(K log(1/δ))).
- If r dips below p_min between boundaries, L̂_x may stall. Its rate then settles near r* ≈ γ′·ℓ_ALG/g, which is
  ≤ p_min whenever g√m ≥ K/K′. So **a stalling junk probe is evicted at its next boundary** (up to a constant in K).
- In all-round units the resolution is Λ(D) = C₁√(D/x): the weaker form.

**(ii-b) Near-ties of a member chain are covered: CONDITIONAL.**
- The argument needs r ≥ p_min/2 on all but a negligible fraction of the record's slot rounds. Then L̂_x has relative
  bias ≤ O(K/(K′√m)) and two-sided deviation O(√(K m log)), and a point-estimate cover with margin θ(D) + C₂√(D/x) fires
  when x is truly within θ(D) of a member chain.
- **This dip condition is not checked.** A dip ends only when L̂_ALG catches up, and its length is not bounded here.

**Leftover.** The surviving probes are within Λ(D) = Õ(√(D/x)) of ALG and, subject to (ii-b), more than θ(D) ahead
of every member chain. Bounding them is P0108 §5.1's (L2).

**Fit with P0108 §4.** With anytime γ′, P0108 §4's IX-slack and completeness-bias terms become Õ(√(|I|/x)) per
covered record. Summed over Õ(n) records this is Õ(√(nT/x)), which is already a §4 term. So, conditional on (ii-b) and
§4's other open steps, the exponent (3+2α)/5 is unchanged. The coarser Λ(D) enters no cost term, because
(b′)-records cost ≤ 0. It enters only (L2).

## 4. Simulations (sanity checks only)

**Table 1** (first version, no mixing; i.i.d. Bernoulli: ALG 1/2, x 1/2 + g; K = 8, K′ = 4, K″ = 6; these constants are too
small for (iii)): eviction happens at g√m ≈ 11, and the cost at eviction is ≈ 30/g.

| g | eviction slot round m (3 seeds) |
|---|---|
| 0.3 | 2668, 1296, 1700 |
| 0.1 | 11770, 18622, 7304 |
| 0.03 | 156155, 126761, alive at 2·10⁵ |
| 0.01, 0 | alive at 2·10⁵ |

**Table 2** (C1's two-phase counterexample: x = 0, ALG = 1 for m₁ = 2·10⁴ slot rounds, then x = 1, ALG ~ Bernoulli(1/2);
same constants; eviction checked every 1000 rounds; L_ALG − L_x is true slot losses at eviction, positive = x ahead):

| rule | m₂ | outcome | L_ALG − L_x at eviction |
|---|---|---|---|
| no mixing (first version) | 2·10⁴ … 2·10⁵ | evicted at m = 36000 | +12059 (**certificate fails**) |
| mixing r ≤ 1 − p_min | 2·10⁴ | alive at 4·10⁴ | — (x still ahead by 10115) |
| mixing r ≤ 1 − p_min | 6·10⁴, 2·10⁵ | evicted at m = 66000 | −2884 (x behind, ≈ 11√m) |

Adversarial and switching sequences (e.g. P0014's) are not simulated.

## 5. What would refute this note

- A loss sequence on which the repaired rule (b′) evicts x while L_ALG − L_x > 0 on the record, beyond the stated
  O(√(D log/x)) slack (a failure of (iii)).
- A sequence where a probe has r > p_min at every boundary while its true lag behind ALG exceeds C·√(D/x)·polylog (a
  failure of (ii-a)).
- A sequence where dips below p_min/2 occupy a constant fraction of a near-tie's lifetime (a failure of (ii-b)'s
  condition).
