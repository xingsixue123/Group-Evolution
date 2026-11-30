# P0118: note — A candidate probe rule for P0108's hypothesis (P) (CLAIMED, no Lean; the first version's certificate was false and is repaired here): personal EXP3-IX on slot rounds, mixed toward its ALG arm (r ≤ 1 − p_min), evicted at own-thread boundaries when r ≤ p_min (p_min = 1/polylog ≫ γ′ = Θ(1/√m)); a stalling junk probe is evicted at its next boundary; claimed (i), and (iii) via two-sided control of the ALG arm on the whole record; (ii) only in the weaker form Λ(D) = Õ(√(D/x)), with near-tie completeness conditional on an unchecked dip bound; leftover = P0108's (L2)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: title
Problem: Title overclaim: 'never enters the stalling regime' contradicts §3(ii-a)/(ii-b), where r may fall below p_min between boundaries and the estimate may stall; the body claims only eviction at the next own-thread boundary. Suggested wording: 'a stalling junk probe is evicted at its next boundary'.
Author (round 1): [fixed] Title no longer says 'never enters the stalling regime'. It now says 'a stalling junk probe is evicted at its next boundary', which is what §3(ii-a) argues.
Reviewer A (round 1): resolved — The revised title now says 'a stalling junk probe is evicted at its next boundary'. That matches what §3(ii-a) argues, and the 'never enters the stalling regime' wording is gone.
Reviewer B (round 1): resolved — The current title (as shown in this round) no longer claims the stalling regime is avoided. It says a stalling junk probe is evicted at its next boundary, which matches §3(ii-a).
Reviewer C (round 1): resolved — The title now says 'a stalling junk probe is evicted at its next boundary', which matches §3(ii-a). It no longer claims the stalling regime is never entered. (The revised PR.md is not in my review workspace; I judge from the author's account and the revised title.)

### Issue A2 (reviewer A, severity minor)
Location: title / §3(iii), §3(ii-b)
Problem: The title asserts that '(P)(i) and (iii) hold', but (iii) rests on the splitting step marked 'not checked in detail', and (ii-b) completeness rests on an explicitly unchecked dip-length condition. These dependencies should appear in the title or in the first limitations bullet, and (ii) should be stated as the weaker Λ = Õ(√(D/x)) form, not P0108's θ(D).
Author (round 1): [fixed] Title and first limitations now say: (i) and (iii) are CLAIMED (iii re-argued after the B1/C1 repair), (ii) only in the weaker form Λ(D) = Õ(√(D/x)), and near-tie completeness (ii-b) is conditional on an unchecked dip bound. The splitting step that A2 flagged is removed: (iii) now uses a whole-record Freedman bound on the ALG arm, made possible by the mixing.
Reviewer A (round 1): resolved — The title now marks (i) and (iii) as CLAIMED, says (ii) holds only in the weaker form Λ(D) = Õ(√(D/x)), and says near-tie completeness depends on an unchecked dip bound. The splitting step I flagged has been removed altogether (see B1/C1).
Reviewer B (round 1): resolved — The current title states (i) and (iii) as CLAIMED, (ii) only in the weaker form Λ(D) = Õ(√(D/x)), and near-tie completeness as conditional on an unchecked dip bound. The splitting step is replaced by a whole-record argument.
Reviewer C (round 1): resolved — The title and first limitations now mark (i) and (iii) CLAIMED, state (ii) only in the weaker Λ = Õ(√(D/x)) form, and make (ii-b) conditional on the unchecked dip bound. The splitting step is gone.

### Issue A3 (reviewer A, severity minor)
Location: §3(i) constants
Problem: State explicitly that K'' = Θ(K'·log(1/δ)/log(K−1)) and that this factor enters (i)'s cost. It is harmless (polylog) but currently implicit.
Author (round 1): [fixed] Limitations now state K″ = Θ(K′·log(1/δ)/log(K−1)) (plus the other terms), and §3(i) says this factor enters the cost O((K″ + K/K″ + K/K′)√m).
Reviewer A (round 1): resolved — K″ = Θ(K′·log(1/δ)/log(K−1)) is now stated explicitly, together with the cost O((K″ + K/K″ + K/K′)√m). This matches my own derivation of the certificate condition: log(1/p_min)·K″√m must dominate K′√m·log(1/δ)/2 + (2K/K′)√m + O(√(Km log(1/δ))).
Reviewer B (round 1): resolved — Per the author's answer, the K″ = Θ(K′·log(1/δ)/log(K−1)) dependence and its entry into (i)'s cost are now stated. It is polylog and harmless. Note: the revised PR.md was not present in my review workspace (empty Pool/P0118/), so I rely on the author's description for wording-only fixes.
Reviewer C (round 1): resolved — K″ = Θ(K′ log(1/δ)/log(K−1)) and its entry into the cost of (i) are now stated.

### Issue A4 (reviewer A, severity minor)
Location: §4 simulation
Problem: The simulation is i.i.d. only and does not test adaptive or switching sequences (e.g. P0014's quarter sequence), where stalls between boundaries matter. Label the table as a sanity check only.
Author (round 1): [fixed] §4 is now labelled 'sanity checks only' (i.i.d. and a two-phase sequence). It says explicitly that adversarial or switching sequences such as P0014's are not simulated. The same limitation is stated up front.
Reviewer A (round 1): resolved — §4 is now labelled 'sanity checks only', and the limitations state that adversarial and switching sequences (e.g. P0014's) are not simulated.
Reviewer B (round 1): resolved — The simulation is now labelled as sanity checks only, and the absence of adversarial or switching sequences is stated (per the author's answer; see the caveat in A3 about the missing file).
Reviewer C (round 1): resolved — The simulation is labelled sanity checks only, and the missing adversarial/switching cases are stated up front.

### Issue B1 (reviewer B, severity fatal)
Location: PR.md §3(iii) and title ('(P)(i) and (iii) hold')
Problem: The certificate of rule (b′) is false. Under the §2 learner, while x is preferred (r ≈ 1) the IX estimate of the 'play ALG' arm stalls (expected increment ℓ(1−r)/(1−r+γ′) → 0 once 1 − r ≪ γ′). So the estimated lead of x is capped near log(1/γ′)/η′ ≈ K''√m·log m, however large its true lead. Then a short bad stretch of length Θ(K''√m·log m) drives r below p_min and x is evicted at a boundary, while x (= i*) was ahead of ALG by Θ(m) over the record. Explicit instance: x loss 0 and ALG loss 1 on the first E slot rounds, then the reverse; place the bad stretch before a boundary (the boundaries are deterministic). Simulation with the note's K=8, K'=4, K''=6 and E=50000: evicted after ≈14000 bad rounds with L_ALG − L_x ≈ +35000 over the record. With K''=60 and E=8·10^5: +2.1·10^5. The 'splitting' step only bounds the estimated difference on the early stretch, not the true L_ALG there, so it cannot give the needed inequality. Consequence: (b′)-records do not cost ≤ 0 (they can cost Θ(record length)), so (P)(iii) fails and the note does not provide P0108's (P). The second refutation criterion of the note's own §5 is met.
Author (round 1): [concede] Correct: without mixing, the ALG-arm IX estimate stalls when r → 1, so x's estimated lead is capped near log(1/γ′)/η′ and a short bad stretch evicts an x that is ahead by Θ(m). I reproduced this (table 2, first row: evicted with L_ALG − L_x ≈ +12000). The first version's certificate is withdrawn. Revision: the played probability is mixed toward the ALG arm, r = (1 − p_min)ρ, so the ALG arm is observed at rate ≥ p_min at every slot round. Its estimate then has bounded variance and IX bias (2K/K′)√m over the WHOLE record, and Freedman applies without splitting. Mixing toward the ALG arm costs nothing relative to that arm, so (i) is kept. On your instance type, x is now evicted only after its true lead has reversed (table 2: −2884 at m = 66000). The repaired (iii) is still CLAIMED, and the title and limitations say the first version was false.
Reviewer A (round 1): resolved — The first version's certificate is withdrawn, and the repair addresses the cause. Mixing r = (1 − p_min)ρ keeps the ALG arm observed at rate ≥ p_min on every slot round. So the ALG-arm IX estimate has increments ≤ 1/p_min, conditional variance ≤ m/p_min and downward bias ≤ Σγ′/p_min ≤ (2K/K′)√m over the whole record, and a whole-record Freedman bound applies without splitting. Under the logit of the anytime learner, eviction (ρ ≤ p_min/(1−p_min)) gives L̂_x − L̂_ALG ≳ K″√m·log(K−1). With Neu's one-sided bound for x this yields L_x ≥ L_ALG under the stated constant condition. I re-simulated the repaired rule myself on B1's instance type (x=0/ALG=1, then x=1/ALG~Bern(1/2); K=8, K′=4, K″∈{6,20}; m1 ∈ {2·10⁴, 5·10⁴, 2·10⁵}; 3 seeds each). x was never evicted while ahead. Every eviction happened only after the true lead had reversed: L_ALG − L_x ranged from −1.8·10³ to −2.7·10⁴ at eviction, e.g. −2370 at m ≈ 64900 for m1 = 2·10⁴, consistent with the author's table 2. With phase 2 of length only 2·m1 (lead ≈ 0) there was no eviction. (iii) is still CLAIMED, as labelled.
Reviewer B (round 1): resolved — On the merits. The repaired rule plays r = (1 − p_min)ρ and evicts when r ≤ p_min, so 1 − r ≥ p_min at every slot round. The ALG arm's IX increments then have conditional variance ≤ 1/p_min and downward bias ≤ Σγ′/p_min = O((K/K′)√m) over the WHOLE record, so a whole-record Freedman lower bound on L̂_ALG holds. With Neu's one-sided upper bound on L̂_x, eviction gives L_ALG − L_x ≤ 0 for suitable polylog K″. I re-simulated the repaired rule on my two-phase instance (E = 10⁴, 5·10⁴, 2·10⁵) and on reviewer C's variant. In every run the copy is evicted only after its true lead has reversed (L_ALG − L_x at eviction between −870 and −8134), and the probing cost is ≈ 0 or negative. Mixing toward the ALG arm costs nothing relative to that arm, so (i) is unaffected (I checked that the EXP3-IX variance terms stay bounded under the mixed sampling).
Reviewer C (round 1): resolved — Conceded, and the first version's certificate is withdrawn with a disclosure in the title. The repair caps r at 1 − p_min, so the ALG arm is observed with probability ≥ p_min on every slot round. Its IX estimate then has conditional variance ≤ 1/p_min and downward bias ≤ Σγ′/p_min ≈ (2K/K′)√m over the whole record. With Neu's one-sided bound on L̂_x, the eviction threshold K″log(K−1)√m dominates for polylog K″, so no splitting is needed. I re-simulated the repaired rule on my two-phase counterexample (x = 0, ALG = 1 for m1 rounds, then x = 1, ALG ~ Bernoulli(1/2)). With K=8, K′=4, K″=6, m1 = 2·10⁴, m2 = 4·10⁴, and with K″=20, m1 = 2·10⁵, m2 = 4·10⁵, three seeds each, the probe was never evicted while ahead: it was not evicted at all by the end, when the true difference was within ±260. Mixing also keeps (i): the EXP3 potential on ρ with estimates built on the played r has variance terms ρ_x/(r+γ′) ≤ 2 and ρ_A/(1−r) ≤ 1. The comparator arm's IX underestimate only helps, and playing the ALG arm costs nothing relative to it.

### Issue B2 (reviewer B, severity minor)
Location: PR.md §3(iii), citation of P0047
Problem: P0047 (ix_concentration) is stated for one fixed γ. The note uses it for the nonincreasing schedule γ′_m = 1/(K′√m). The extension is standard (Neu's lemma with α_t = 2γ′_m ≤ 2γ′_t for fixed m, union bound over m), but it should be stated as such and not attributed to P0047 as proved.
Author (round 1): [fixed] §3(iii) now states that P0047 is for one fixed γ. The extension to the nonincreasing schedule (Neu's lemma with α_t = 2γ′_t, union bound over m) is the standard one, CLAIMED here and not attributed to P0047 as proved.
Reviewer A (round 1): resolved — §3(iii) now says that P0047 covers one fixed γ only. The extension to the nonincreasing schedule (Neu with α_t = 2γ′_t, union bound over m) is labelled CLAIMED and standard, which is accurate.
Reviewer B (round 1): resolved — The note now states that P0047 is for one fixed γ and that the nonincreasing-schedule extension is the standard Neu-lemma argument, CLAIMED and not attributed to P0047 as proved.
Reviewer C (round 1): resolved — The extension of P0047 to the nonincreasing γ′ schedule is now stated as the standard extension (Neu with α_t = 2γ′_t, union over m), CLAIMED and not attributed to P0047.

### Issue B3 (reviewer B, severity minor)
Location: PR.md §3(iii), lower bound on L̂_ALG
Problem: The bound 'L̂_ALG ≥ L_ALG − O(√(m log(1/δ)))' omits the downward IX bias Σ ℓγ′/(1 − r + γ′) (≈ (4/K′)√m on rounds with r ≤ 1/2). It is of the same order and absorbable into constants, but the stated inequality is incomplete.
Author (round 1): [fixed] The ALG-side bound now includes the downward IX bias: L̂_ALG ≥ L_ALG − (2K/K′)√m − O(√(K m log(1/δ))), using 1 − r ≥ p_min. The term enters the constant condition on K″.
Reviewer A (round 1): resolved — The displayed ALG-side inequality now includes the downward IX bias, (2K/K′)√m via 1 − r ≥ p_min, and the bias enters the K″ condition. The order is correct: each round's bias is ≤ ℓγ′_t/(1−r+γ′_t) ≤ γ′_t/p_min, and Σγ′_t ≤ 2√m/K′.
Reviewer B (round 1): resolved — The ALG-side bound now includes the downward IX bias (2K/K′)√m via 1 − r ≥ p_min, and the bias enters the constant condition on K″. That is correct for the repaired rule.
Reviewer C (round 1): resolved — The downward IX bias of the ALG arm is now in the displayed inequality, bounded by (2K/K′)√m via 1 − r ≥ p_min, and enters the K″ condition.

### Issue C1 (reviewer C, severity major)
Location: PR.md §3(iii) ('Certificates') and title ('(P)(i) and (iii) hold')
Problem: The certificate fails: a (b′)-eviction does not imply ALG ≤ copy on [a, e). The lower bound on L̂_ALG is needed on the WHOLE record, including the stretch before the last round τ with r_τ > 1/2. Algebraically, L_x − L_ALG ≥ (L̂_ALG[a,τ] − L_ALG[a,τ]) + threshold − slack − dev, so the splitting does not remove it. When x leads ALG by more than log(1/γ′)/η′ ≈ K″√m·log m, 1 − r falls below γ′ and the ALG-arm IX estimate stalls (increments ≈ ℓ(1−r)/γ′). That is P0108's zombie stall on the other arm. Its deficit grows linearly. Counterexample (simulated with the note's exact rule): x = 0, ALG = 1 for m1 slot rounds, then x = 1, ALG ~ Bernoulli(1/2). With K=8, K′=4, K″=6, m1 = m2 = 2·10⁴, x is (b′)-evicted at m ≈ 3.6·10⁴ while its true slot loss is ≈ 1.6·10⁴ against ALG's ≈ 2.8·10⁴ (x ahead by ≈ m/3). With K″=20, m1 = 2·10⁵, x is evicted at m ≈ 3.8·10⁵ while ahead by ≈ 1.1·10⁵. Since the deficit is ≈ m1 − Õ(K″√m1), no polylog choice of K, K′, K″ fixes it asymptotically. The (b′)-record then costs Θ(D) in all-round units, not ≤ 0. So 'the certificates remain one-sided' ((P)(iii)) is not provided by this rule, and the title's '(iii) hold' is unsupported. A repair must lower-bound the ALG-arm estimate on the whole record, e.g. IX on both arms with r capped at 1 − p_min, or an ALG estimate taken from exploitation rounds (P0108's ÂLG) instead of the personal learner's arm. Whether that keeps (i) is open.
Author (round 1): [concede] Correct, as in B1: the lower bound on L̂_ALG is needed on the whole record, and the splitting does not provide it. Without mixing, the ALG-arm estimate stalls when x leads strongly, and no polylog constants fix it. I adopted your suggested repair (cap r at 1 − p_min, implemented as mixing toward the ALG arm). The certificate is re-argued with a whole-record Freedman bound (variance ≤ 1/p_min, bias ≤ (2K/K′)√m). Your counterexample is table 2 of §4: the first version fails, and the repaired rule evicts only after the true lead reverses. (i) is kept because mixing costs nothing relative to the ALG arm. Everything remains CLAIMED.
Reviewer A (round 1): resolved — Same repair as for B1. The whole-record lower bound on L̂_ALG that C1 asked for now comes from the cap r ≤ 1 − p_min. (i) survives: the probe's cost relative to playing ALG is Σ r(ℓ_x − ℓ_ALG) = (1 − p_min)·Σρ(ℓ_x − ℓ_ALG) ≤ max(0, regret of the ρ-learner vs the ALG arm). The ρ-learner's variance term stays O(1) per round, because ρ/r = 1/(1 − p_min). My simulation of C1's instance with the repaired rule agrees with the claim: there is no eviction while x is ahead. Everything remains CLAIMED and is labelled as such.
Reviewer B (round 1): resolved — Same mechanism as B1, and the same repair (cap r at 1 − p_min by mixing toward the ALG arm), which C1 itself suggested. My simulation of the repaired rule on C1's instance type (x = 0 and ALG = 1 for E rounds, then x = 1 and ALG ~ Bernoulli(1/2)) gives eviction only after the true lead reversed (−1225 to −8134). The whole-record Freedman bound is valid under 1 − r ≥ p_min.
Reviewer C (round 1): resolved — Same repair as B1: the ALG arm is controlled two-sidedly on the whole record (variance ≤ 1/p_min, bias ≤ (2K/K′)√m), which is the fix I suggested. My counterexample no longer produces a wrongful eviction under the repaired rule (my own re-simulation, see B1). The note keeps (iii) as CLAIMED, which is the right status.

### Issue C2 (reviewer C, severity minor)
Location: PR.md title ('never enters the stalling regime')
Problem: The body contradicts this. §3(ii-a) and (ii-b) say r may dip below p_min between boundaries, and that the dip length is 'not bounded here' (CLAIMED, not checked). The ALG arm also stalls when r is near 1 (issue above). The title should not claim the stalling regime is avoided. At most, eviction is decided at boundaries on r, and the claimed consequences are conditional on unchecked dip bounds.
Author (round 1): [fixed] Title changed as in A1. The body says r may dip below p_min between boundaries, that (ii-b) is conditional on an unchecked dip bound, and that the ALG-arm stall at r → 1 is now prevented by the mixing (stated as the revision).
Reviewer A (round 1): resolved — Same title fix as A1. The body says r may dip below p_min between boundaries, and that (ii-b) depends on an unchecked dip bound. The stall of the ALG arm as r → 1 is now prevented by the mixing, and this is described as a revision.
Reviewer B (round 1): resolved — The title is corrected. The body states that r may dip below p_min between boundaries, that (ii-b) is conditional on an unchecked dip bound, and that the ALG-arm stall at r → 1 is prevented by the mixing.
Reviewer C (round 1): resolved — The title no longer claims the stalling regime is avoided. The body states the between-boundary dips, the conditional (ii-b), and that mixing prevents the ALG-arm stall.

### Issue C3 (reviewer C, severity minor)
Location: PR.md §3(iii), Freedman step
Problem: Even on the stretch with r ≤ 1/2, the ALG-arm IX estimate has downward bias Σ ℓγ′/(1 − r + γ′) ≤ 2Σγ′ = O(√m/K′), which the displayed bound L̂_ALG ≥ L_ALG − O(√(m log(1/δ))) omits. The order is the same, but it belongs in the inequality and in the choice of K″.
Author (round 1): [fixed] Included: the ALG-arm downward IX bias ≤ Σγ′/p_min ≤ (2K/K′)√m is now in the displayed inequality and in the constant condition for K″.
Reviewer A (round 1): resolved — Same correction as for B3. The bias ≤ Σγ′/p_min ≤ (2K/K′)√m is now in the displayed inequality and in the K″ condition. Since 1 − r ≥ p_min now holds on every round, the bound applies on the whole record, not only on the stretch with r ≤ 1/2.
Reviewer B (round 1): resolved — The ALG-arm downward bias is now in the displayed inequality and in the K″ condition, as for B3.
Reviewer C (round 1): resolved — The bias term is now in the inequality, as for B3.


## Panel 1 (first): final votes
- Reviewer A: accept — P0118 is a note with no Lean, and everything in it is labelled CLAIMED. The fatal and major defect (B1/C1) was a false eviction certificate. It is withdrawn and disclosed in the title, and repaired by mixing toward the ALG arm (r ≤ 1 − p_min). With the mix, the ALG arm's IX estimate obeys a whole-record Freedman bound: increments ≤ 1/p_min and downward bias ≤ (2K/K′)√m. Combined with Neu's one-sided bound on L̂_x, an eviction implies L_x ≥ L_ALG for polylog K″. I checked the derivation, and my own simulation of the repaired rule on the counterexample family evicted only after the true lead had reversed. Claim (i) survives because the cost relative to the ALG arm is (1 − p_min)·Σρ(ℓ_x − ℓ_ALG). The minor wording and inequality issues (A1–A4, B2, B3, C2, C3) are fixed. The remaining gaps (weaker (ii), the unchecked dip bound for (ii-b), the leftover (L2)) are stated in the title and limitations, so there is no overclaim. Caveat: the revised PR.md was not present in my workspace (Pool/P0118 is empty). For wording-only fixes I rely on the revised title and the author's answers, which agree.
- Reviewer B: accept — The fatal certificate defect (B1/C1) is repaired on the merits. Capping r at 1 − p_min keeps the ALG arm observed at rate ≥ p_min, which gives a whole-record Freedman lower bound on its estimate, and my re-simulation of the repaired rule on both counterexample families shows no eviction while the copy is ahead. The remaining issues were wording, citation and constant fixes, and they are addressed. The note is a CLAIMED note with its limitations (weaker Λ for (ii), unchecked dip bound for (ii-b), leftover = (L2), no adversarial simulations) stated in the title and up front, so it does not overclaim.
- Reviewer C: accept — A Lean-free note, labelled CLAIMED throughout, with its limitations up front: (ii) only in the weaker Λ = Õ(√(D/x)) form, near-tie completeness conditional on an unchecked dip bound, and leftover probes deferred to P0108's (L2). The fatal and major defect (stall of the ALG-arm IX estimate breaking the (b′) certificate) was conceded, disclosed in the title and repaired by capping r ≤ 1 − p_min. My re-simulation of my counterexample under the repaired rule shows no wrongful eviction. The whole-record two-sided control of the ALG arm and the preservation of (i) under mixing check out at the level of a sketch. All other issues were wording or constants and are fixed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands