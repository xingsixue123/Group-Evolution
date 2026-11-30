type: note
title: P0127's open step O3 is a strongly-adaptive-regret requirement on bandit estimates (CLAIMED, no Lean): Squint/ML-Prod-type multi-η learners on IX estimates (ℓ̃ ≤ 1/γ) pay an additive log/γ per interval, which P0127's bookkeeping can afford (it lands exactly on T^{(3+2α)/5}), and a comparator-variance term √(V_I) with V_I up to len/γ, which it cannot (T^{(7+3α)/10}, the same as single-η); for true losses this guarantee is impossible with one query (Daniely–Gonen–Shalev-Shwartz 2015, Thm 3) and possible with two (Lu–Hazan 2024)
tags: adaptive-regret, upper-bound, negative-result, literature
depends: P0127, P0108, P0117, P0089, P0005

**Limitations up front.**
- No Lean. Everything is **CLAIMED** (pen-and-paper exponent bookkeeping, plus two cited literature results).
- This note does **not** prove that O3 is impossible. It shows two things:
  - (§2) the learners P0127 names ("Squint/MonocarpicExpert-type multi-η learner as in PR23") do not give O3 on IX
    estimates by their known analyses;
  - (§3) O3's true-loss analogue is a known impossibility for single-query bandits.

  What remains open is stated in §4.
- Parameters and notation are those of P0108 §4 / P0127 §2: target exponent E = (3+2α)/5 at n = T^α, slot rate
  x = T^{−(1−α)/5}, B_min = T^{3(1−α)/5}, member IX parameter γ, s = polylog slots/members, epoch ratio r,
  depth D = O(log T). Polylog factors are dropped throughout.

## 1. What O3 asks for

P0127 §2 needs ALG (the exploitation learner over members, which learns from exploitation-round IX estimates
ℓ̃ ∈ [0, 1/γ] as in P0108 §1) to have **in-estimate interval regret** ρ(len) = Õ(√(len·s/(1−q))) against every
member on every interval, simultaneously.
- Resynchronisation records of every length B_j occur, so no single learning rate fits all of them.
- A single-η learner (P0089) pays ≈ log N/η per interval whatever the length. P0127 O3 shows this gives
  T^{(7+3α)/10} > T^E.

So O3 is a **strongly adaptive** (all intervals, length-adaptive) regret requirement, stated for bandit estimates.

## 2. What known second-order adaptive learners give on IX estimates

The second-order learners that give length-adaptive interval regret are:
- Squint (Koolen–van Erven 2015, the source paper's §3.4);
- ML-Prod / Adapt-ML-Prod (Gaillard–Stoltz–van Erven 2014);
- AdaNormalHedge (Luo–Schapire 2015);
- PR23's MonocarpicExpert.

They are run on sleeping specialists (item, dyadic interval) with a grid of learning rates η_k. Their analyses use
a prod/exp potential with weights π·exp(η_k R_k − η_k² V_k), where R is the instantaneous regret
r_t(i) = ⟨p_t, ℓ̃_t⟩ − ℓ̃_t(i) summed over the specialist's awake rounds. These analyses need
**|η_k r_t(i)| ≤ 1/2**: the inequality e^{y−y²} ≤ 1 + y fails for y < −1/2. The guarantee they give is

  R_I(i) ≤ 3·√(V_I(i)·log(NK)) + 4·Λ·log(NK),  with V_I(i) = Σ_{t∈I} r_t(i)² and Λ ≥ sup |r|.

This is the hand derivation for the grid η_k = 2^{−k}/(2Λ): pick the grid point within a factor 2 of
√(log/V), or k = 0 when that exceeds 1/(2Λ). Dyadic decomposition of I multiplies it by O(log T).

On IX estimates, r_t(i) ∈ [−1/γ, 1]: ⟨p, ℓ̃⟩ ≤ 1, but ℓ̃(i) goes up to 1/γ. So Λ = 1/γ, and there are two extra
terms.

**(a) Additive log/γ per interval: affordable.**
- IX bias: ALG's bias is ≈ γ·s per round. Keeping γ·s·T ≤ T^E forces 1/γ ≳ T^{1−E} = T^{(2−2α)/5}.
- Main records: Õ(n)·(1/γ) = T^{(2+3α)/5} ≤ T^E. ✓
- P0127's bank: M_j gains r·D·(log/γ), so each junk probe's cost gains x·r·D·log/γ ≈ T^{(1−α)/5}.
- Junk probes: there are ≈ T/B_min = T^{(2+3α)/5} of them, so the total is T^{(3+2α)/5} = T^E, exactly the target
  up to polylogs. Inherited probes add P per boundary, which is the same order.

So the additive term alone would keep the exponent (3+2α)/5, with no slack.

**(b) Comparator variance √(V_I): not affordable.**
- E[ℓ̃_t(i)²] = ℓ·p_t(i)/(p_t(i)+γ)², which reaches 1/(4γ) when ALG plays i at rate ≈ γ. So V_I(i) can be
  ≈ len/γ for a chain member that ALG rarely plays on that piece. Nothing in P0108's design prevents this: chain
  members are good on their piece, not necessarily favoured by ALG there.
- Then ρ(B_j) ≈ √(B_j/γ). P0127's bank becomes M_j ≈ r·√(B_j/γ), and the finest-level junk cost is
  (T/B_min)·x·√(B_min/γ). Its exponent is (2+3α)/5 − (1−α)/5 + (3(1−α)/5 + (2−2α)/5)/2 = **(7+3α)/10 > (3+2α)/5**
  for α < 1. This is exactly P0127's single-η exponent: switching to Squint does not help unless V_I is controlled.
- What O3 would need is a **local-norm** variance (p-weighted, Σ_t ⟨p_t, ℓ̃_t²⟩ ≤ s/(1−q) per round, as in EXP3's
  analysis) together with length adaptivity. Exponential weights give local norms for one η, because the losses are
  nonnegative. The multi-η constructions above give comparator variance instead. I know of no learner that gives
  both on bandit estimates.
- Aggregating single-η Hedge instances with a meta-learner reproduces the problem one level up. The meta-learner
  needs its own length-adaptive rate, and its fixed-η penalty is log K/η_meta per interval.

## 3. The true-loss analogue is a known single-query impossibility

- **Daniely, Gonen, Shalev-Shwartz, "Strongly Adaptive Online Learning", ICML 2015 (arXiv 1502.07073), Thm 3:** for
  every ε > 0, no multi-armed-bandit algorithm with one query per round has strongly adaptive regret
  O(τ^{1−ε}·polylog T) on every interval of length τ. (The source paper's [DGS15] cites the interval-regret form of
  this result.)
- **Lu, Hazan, "Adaptive Regret for Bandits Made Possible: Two Queries Suffice", ICLR 2024:** with a second query
  per round (an observation drawn from a designed distribution, not played), StABL achieves Õ(√(n|I|)) on every
  interval. It uses multiplicative updates with varying step sizes and a variance-controlled observation
  distribution.

O3 is stated **in estimates**, so DGS15 does not refute it directly. The gap between ALG's estimated and true
interval losses (IX bias ≈ γ·s·len, the comparator's IX slack log/γ, Freedman terms) is what separates the two.
But it means that any proof of O3 must use the estimates in an essential way, and that bounds a learner would also
satisfy in true losses cannot be the route.

## 4. What this suggests (open)

- The slot channel of P0108/P0117 is a fractional second query: each member slot is observed at rate x
  independently of ALG.
  - If ALG learned members from **slot** (label-efficient) estimates, then ℓ̃ ≤ 1/x and E[ℓ̃(i)²] ≤ 1/x for every
    member, whatever ALG plays.
  - A Squint-type learner would then give ρ(len) = Õ(√(len/x) + 1/x). This fits P0127's bookkeeping: the √ part is
    P0127's own M_j, and the additive part is n/x ≤ T^E and x·(1/x)·T/B_min ≤ T^E.
  - **But** it requires probing members, which P0108 §1 removed on purpose. Member probing costs
    x·Σ_m (L_m − A)⁺ over member lifetimes. P0036 shows that evicting members behind ALG (to bound that cost) loses
    the comparator's member copies. Whether member probing can be made cheap in another way is open. It is the
    member side of P0108's (P).
- Alternatively, a StABL-style observation design inside the slot channel, which is Lu–Hazan's mechanism, might give
  local-norm, length-adaptive regret in estimates. I have not checked this.

## 5. What would refute this note

- §2(a)/(b): an error in the exponent bookkeeping, or a multi-η learner on IX estimates whose interval regret has
  local-norm variance (Σ⟨p, ℓ̃²⟩ rather than Σ r(i)²) and an additive term o(√(T/n)).
- §3: a misreading of DGS15 Thm 3 or of Lu–Hazan's setting.
