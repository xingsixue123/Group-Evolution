type: note
title: A probe rule for P0108's hypothesis (P) (CLAIMED, no Lean, plus a simulation): anytime personal EXP3-IX with an eviction threshold p_min = 1/polylog far above the IX parameter γ′ = Θ(1/√m) never enters the stalling regime. (P)(i) and (iii) hold; (P)(ii) holds with Λ(D) = Õ(√(D/x)) instead of Õ(√D). The leftover probes (within Õ(√(D/x)) of ALG, more than θ ahead of every member chain) are exactly P0108's (L2) race question
tags: exploration, pool, upper-bound, certificate
depends: P0108, P0047, P0100, P0057, P0086

**Limitations up front.**
- No Lean. Everything is **CLAIMED** (pen-and-paper), plus a small simulation (§4) that is not evidence of anything
  beyond the dynamics it simulates.
- It addresses only P0108's hypothesis (P). P0108's other open steps (§5: (L2), the threaded walk with (b)-ends,
  concentration, member capacity on L̃, finite precision) are untouched, and P0108's rate stays conditional on them.
- (P)(ii) is obtained in a **weaker form** than P0108 states: a probe behind ALG is removed once its lag reaches
  Λ(D) = Õ(√(D/x)) (x = q/s, all-round units), not Õ(√D). §3 argues that this suffices for P0108 §4's bookkeeping, but
  it leaves more probes alive, and they must be handled by (L2).
- Constants (K, K′, K″ below) are polylog and not optimized.

## 1. The conflict, restated

In P0108 §2.1, a probe x's personal learner cuts its play rate r. Once r falls to the order of the IX parameter, the IX
estimate of x stalls: its expected increment is ℓ·r/(r + γ). Then neither rule (b) nor a member cover fires, and x
lingers as a zombie. The fix proposed here: **evict on the personal probability itself, at a threshold p_min far above
the IX parameter.** The learner then never needs an estimate taken in the stalling regime.

## 2. The rule

Probe x has a personal two-armed learner {play x, play ALG (unused)} acting on x's slot rounds only. Let m be the
number of x's slot rounds since x's entry. All quantities below are in slot-round units, and the learner is anytime:
- **IX parameter** γ′_m := 1/(K′√m). The estimates are L̂_x := Σ ℓ_u(x)·1[x played]/(r_u + γ′_u) and
  L̂_ALG := Σ ℓ_u(ALG)·1[ALG played]/(1 − r_u + γ′_u).
- **Learning rate** η′_m := 1/(K″√m), with r_u = e^{−η′_u L̂_x}/(e^{−η′_u L̂_x} + e^{−η′_u L̂_ALG}).
- **Rule (b′)**, checked at x's own-thread boundaries (as in P0108, for P0057's ev_dvd): evict x if r ≤ p_min := 1/K.
  Equivalently, if η′(L̂_x − L̂_ALG) ≥ log(K − 1).
- **Member covers** are unchanged (P0108 §2), with the margin θ(D) enlarged by the bias term of §3(ii-b).

## 3. Why (P) holds (CLAIMED)

**(i) Cost.** x's probing cost relative to ALG is Σ_{slot rounds} r_u(ℓ_u(x) − ℓ_u(ALG)).
- That is the personal learner's regret against its "ALG" arm.
- The "ALG" arm's loss sequence does not depend on x's learner: ALG never reads probes (P0108 §2). So it is an
  oblivious sequence for the personal learner.
- Anytime EXP3-IX regret is O(log 2/η′ + η′m + γ′m) = O((K″ + 1/K″ + 1/K′)√m). This is Õ(√(x·D_x)) slot-units, as
  (P)(i) asks. (In all-round units, divide by x where needed. P0108 §4 charges probing in slot units times the round
  rate, which gives the same Õ(√(x·D_x)).)

**(iii) Certificates.** Let x be evicted at a boundary e, with entry a and m slot rounds.
- Then L̂_x − L̂_ALG ≥ log(K−1)/η′ = K″·log(K−1)·√m.
- By Neu's one-sided bound (P0047, nonincreasing γ′ allowed), L̂_x ≤ L_x^slot + log(1/δ)/(2γ′) = L_x^slot + (K′/2)·√m·log(1/δ).
- Lower bound on L̂_ALG: its IW increments have conditional second moment ≤ 1/(1 − r_u + γ′) ≤ 1/(1 − r_u), which is
  ≤ 2 on rounds with r_u ≤ 1/2. Rounds with r_u > 1/2 have L̂_x < L̂_ALG at that time. A Freedman bound (P0100) with
  this predictable variance, restricted to the stretch after the last round with r_u > 1/2, gives
  L̂_ALG ≥ L_ALG^slot − O(√(m·log(1/δ))) on that stretch. The stretch before it contributes L̂_x − L̂_ALG < 0 at its
  end. (The splitting is CLAIMED, not checked in detail.)
- Hence L_ALG^slot − L_x^slot ≤ −K″ log(K−1)√m + (K′/2)√m·log(1/δ) + O(√(m log(1/δ))) ≤ 0, once
  K″ log(K−1) ≥ K′ log(1/δ).
- The slot rounds are an independent x-fraction of [a, e). Azuma on the slot coins (P0092) turns the slot-unit
  inequality into ALG − L_{i*} ≤ O(√(D·log(1/δ)/x)) on [a, e) in all-round units. That subsampling deviation is of the
  same order as the margin K″log(K−1)√m/x = K″log(K−1)√(D/x). So taking K″ larger by a constant absorbs it, and the
  record costs ≤ 0.
- So (b′)-records cost ≤ 0, as P0108's (b)-records do. The certificate uses only the one-sided bound on the copy and a
  bound on ALG, never a lower bound on L̂_x.

**(ii-a) Probes behind ALG are removed.**
- While r ≥ p_min, the relative IX bias of L̂_x is ≤ γ′/(r + γ′) ≤ K/(K′√m).
- So if x's true slot-lag behind ALG over [a, ·) is g·m with g√m ≥ C₁ := c·(K″ log K + K/K′ + √log(1/δ)), then
  L̂_x − L̂_ALG grows to the threshold. The bias is at most (K/K′)√m (loss ≤ m) and the deviations are O(√(m log)).
- If r dips below p_min between boundaries, the estimate may stall. But a stalled probe's rate settles near
  r* ≈ γ′·ℓ_ALG/g ≤ ℓ_ALG/(K′·g√m), which is ≤ p_min whenever g√m ≥ K/K′. So at the next boundary r ≤ p_min still
  (up to a constant in K), and x is evicted.
- In all-round units the resolution is Λ(D) = C₁·√(D/x). This is the weaker form named above.

**(ii-b) Near-ties of a member chain are covered.**
- A probe that is not (b′)-evicted has r > p_min at every boundary. Between boundaries r may dip lower. The
  completeness argument needs the relative IX bias of L̂_x to stay ≤ O(K/(K′√m)) over the record, which holds if
  r ≥ p_min/2 on all but a negligible fraction of its slot rounds. This is **CLAIMED, not checked**: a dip ends only
  when L̂_ALG catches up, and its length is not bounded here. Under that condition, L̂_x has two-sided deviation
  O(√(K·m·log)).
- So a point-estimate cover with margin θ(D) + C₂√(D/x) fires whenever x is truly within θ(D) of a member chain. Here
  C₂ = O(K/K′ + √(K log)).
- Since P0108's θ(D) = Õ(√(D·s/q)) = Õ(√(D/x)), the enlarged margin is of the same order.

**Leftover.** The probes that survive are within Λ(D) = Õ(√(D/x)) of ALG and more than θ(D) ahead of every member
chain. These are good arms that the members do not (yet) represent. Bounding how many are alive is P0108 §5.1's
(L2) "race" question, not (P).

**Fit with P0108 §4.** With anytime γ′, both P0108 §4 terms that came from the fixed γ_P become Õ(√(|I|/x)) per
covered record:
- the IX slack: log(1/δ)/(2γ′), divided by x for all-round units;
- the completeness bias: K/(K′√m)·m, divided by x.
Summed over Õ(n) records, each is Õ(√(nT/x)). That is already one of §4's terms, so the γ_P balancing is unnecessary
and §4's exponent (3+2α)/5 is unchanged. The coarser Λ(D) enters no cost term: (b′)-records cost ≤ 0 whatever Λ is. It
enters only (L2).

## 4. Simulation (illustration only)

The personal learner was simulated with i.i.d. Bernoulli losses: ALG at rate 1/2, x at rate 1/2 + g. Parameters were
K = 8, K′ = 4, K″ = 6 (too small for the certificate inequality of §3(iii), but the dynamics are the same), m ≤ 2·10⁵,
and three seeds.

| g | eviction slot round m (3 seeds) | g·√m at eviction | cost at eviction |
|---|---|---|---|
| 0.3 | 2668, 1296, 1700 | 15.5, 10.8, 12.4 | 222, 93, 140 |
| 0.1 | 11770, 18622, 7304 | 10.8, 13.6, 8.5 | 345, 404, 204 |
| 0.03 | 156155, 126761, alive | 11.9, 10.7, — | 1023, 1079, 1226 |
| 0.01 | alive ×3 | (< 4.5) | ≈ 700 |
| 0 | alive ×3 | — | 0 |

Eviction happens at g√m ≈ 11 (the resolution C₁). The cost at eviction is ≈ C₁²/g ≤ C₁√m. No probe hovered at a stalled
rate. This only illustrates §3 on a stationary instance; adversarial gap profiles are covered only by the argument.

## 5. What would refute this note

- A loss sequence on which a probe has r > p_min at every own-thread boundary while its true lag behind ALG exceeds
  C·√(D/x)·polylog (a failure of (ii-a)). For example, the stall argument fails because ALG's losses on slot rounds are
  too small to pull r back. Note that ℓ_ALG ≈ 0 makes r* small, which only helps; a careful check of the low-loss regime
  is still welcome.
- A failure of the certificate inequality in §3(iii) for some admissible schedule of r (for example, through the
  "ALG"-arm lower bound when r > 1/2).
