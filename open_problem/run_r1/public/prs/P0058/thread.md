# P0058: lemma — Type-flip coupling (abstract): if flipping surviving probes to never-filtered members keeps them alive (flip) with bounded likelihood ratio (ratio), then E[1_G·C(|Prb|,k)] ≤ κ^k·E[C(|Mem|,k)]; reduces P0029's open (L2) (probe pool size) to (L1) for type-symmetric designs (application CLAIMED)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Type-flip coupling (abstract): if flipping surviving probes to never-filtered members keeps them alive (flip) with bounded likelihood ratio (ratio), then E[1_G·C(|Prb|,k)] ≤ κ^k·E[C(|Mem|,k)]; reduces P0029's open (L2) (probe pool size) to (L1) for type-symmetric designs (application CLAIMED)
tags: pool, pool-size, coupling, upper-bound
depends: P0048, P0029, P0036

**Limitations up front.**
- The inequality is a conclusion under the abstract hypotheses (flip) and (ratio). In the Lean these are verified only
  for the trivial instance; for pool processes they are part of the CLAIMED application (§2), not proved.
- The Lean is an abstract coupling inequality on a finite array of independent coins. It has no model, no algorithm
  and no regret bound.
- Its use for P0029's (L2) (§2) is **CLAIMED** (pen-and-paper). It needs a *type-symmetric* design (conditions T1–T5
  below), which differs from P0029 Design D and P0036's repair: no ALG-referenced rule (b) for anyone, a type-blind
  observation order, and identical probing rules for members and probes.
- It reduces (L2) to (L1), the member pool size. It does not prove (L1).

## 1. What is proved (`Pool/P0058/TypeFlip.lean`)

Coins `ω : ι → Bool` with per-coin probabilities `p` (P0048's weight `wtv p ω`). There are two random finite sets of
items: `Mem ω` (surviving members) and `Prb ω` (surviving probes), an event `G`, and for each finite set of items `S`:
- `A S ⊆ D S`: the coins of `S`, where `A S` are the type coins and `D S \ A S` the filter coins;
- `vM S`: member values on these coins (type coins true, filter coins false).
`force (D S) (vM S) ω` turns the items of `S` into members that are never sampled into a filter, and keeps every other
coin.

- `Pool.P0058.typeFlip`. Hypotheses:
  - (probe) surviving probes have type coins false: `S ⊆ Prb ω → EvS (A S) false ω`;
  - (flip) `S ⊆ Prb ω → G ω → S ⊆ Mem (force (D S) (vM S) ω)`;
  - (ratio) `piS p (A S) false ≤ κ^k · piS p (D S) (vM S)` when `|S| = k`.
  Conclusion: `Σ_ω wtv p ω · 1[G ω] · C(|Prb ω|, k) ≤ κ^k · Σ_ω wtv p ω · C(|Mem ω|, k)`.
- `Pool.P0058.typeFlip_tail`: `P(G ∧ |Prb| ≥ N) · C(N, k) ≤ κ^k · E[C(|Mem|, k)]`.
- `Pool.P0058.expect_choose_le`: if `|Mem ω| ≤ Pm` for all `ω`, then `E[C(|Mem|, k)] ≤ C(Pm, k)`.
- Item form:
  - `Pool.P0058.coinsOf τ φ S = S.image τ ∪ S.biUnion φ` (type coin `τ x`, filter coins `φ x`) and
    `Pool.P0058.vT τ` (true exactly on type coins);
  - `Pool.P0058.piS_image_false` and `Pool.P0058.piS_coinsOf` compute both probabilities as products over items
    (τ injective, type coins disjoint from filter coins, filter coin sets pairwise disjoint);
  - `Pool.P0058.ratio_le_two_pow`: with fair type coins and `∏_{c∈φ x}(1 − p c) ≥ 1/2`, the ratio is at most `2^|S|`,
    so `κ = 2`.
- Non-vacuity: `Pool.P0058.typeFlip_trivial`. All items survive, probes are the items with type coin false and members
  those with type coin true, and the theorem applies with `G = True`, `κ = 2`.

Proof (two applications of P0048's `sum_event_force`). Write `C(|Prb|,k) = Σ_{|S|=k} 1[S ⊆ Prb]`. For fixed `S`:
- `E[1_G·1[S⊆Prb]] ≤ E[1{A S false}·1[S ⊆ Mem(force)]] = piS(A S, false)·E[1[S ⊆ Mem(force)]]`;
- `piS(D S, vM S)·E[1[S ⊆ Mem(force)]] = E[1{coins of S = vM}·1[S ⊆ Mem]] ≤ P(S ⊆ Mem)`.
Sum over `S`.

## 2. Use (CLAIMED): (L2) follows from (L1) in a type-symmetric design

P0029's (L2) asks that surviving probes stay polylog w.h.p. P0029 explains why Peng–Rubinstein's merge lemma does not
apply directly: the filters are drawn from members only, so Case 2 of the lemma needs members dense among the
survivors in entry order. The coupling avoids that lemma for probes altogether. A probe is a member that is never
sampled into a filter, provided nothing else depends on its type.

**Type-symmetric design** (each item's type is a fair coin drawn at entry):
- **T1 (observation).** Observation slots are assigned by entry order among *actual* items, whatever their types. Every
  item, member or probe, is probed by the same rule, for example a fixed rate, or P0033/P0036's adaptive rate driven by
  the item's own estimates and the filter-member benchmark. Hypothetical copies of the walk come last (P0029 §2), so
  copy-independence is kept.
- **T2 (eviction).** Members and probes are evicted by the same rule: covers by chains of filter members at merges,
  computed from estimates. There is **no** ALG-referenced rule (b), not even for probes. P0029's walk does not need
  rule (b): a copy that is never covered is a bad round, and bad rounds are counted (P0029 §2, P0048).
- **T3 (exploitation).** ALG (Hedge over members) influences no item's trajectory: it does not learn from slot rounds
  (empty-slot plays are used for nothing, as in P0029/P0043), and no rule refers to it. It only incurs the loss.
- **T4 (filters).** Filters are drawn from members with fresh coins; item `x` has filter coins `φ x` with
  `∏(1 − p) ≥ 1/2` (for example `p·K'·2(L+1) ≤ 1/2`, P0045 §2). There is no size estimation (P0045/P0053 fixed-length
  loop).
- **T5 (caps).** `G_t` = "up to round t, the member count stays ≤ P_mem − k and the probe count ≤ P_probe − k". On
  `G_t` no cap acts, in the actual run or in any run with at most k probes flipped.

Under T1–T5 the hypothesis (flip) holds pathwise for the set `Prb_t` of probes alive at round t. Flipping `S` changes
only the type of the items of `S`. Since no type-dependent rule acts, no other item's observations, estimates,
filters or evictions change, and the items of `S` see the same estimates and filters as members, so they are not
covered either. Then `typeFlip_tail` with `κ = 2` and `|Mem| ≤ P_mem` gives
`P(G_{t-1} ∧ |Prb_t| ≥ P_probe − k + 1) ≤ 2^k C(P_mem, k)/C(P_probe − k + 1, k) ≤ (2P_mem/(P_probe − 2k))^k`.
With `P_probe = 4P_mem + 2k` and `k = 2⌈log₂(nT)⌉`, a union bound over `t ≤ T` makes the probe cap bind with
probability ≤ 1/(nT) plus the member-overflow probability, i.e. (L1). So `E[#rounds at which the probe pool is full]`
in P0029's count `E|H| ≤ 2nB·P_probe + E[#full rounds]` is ≤ T·(that probability), which is negligible.

**Not checked:**
- that dropping rule (b) and using type-blind observation keeps P0029/P0036's probing-cost and certificate accounting
  (P0036 §2 already moves members to covers plus adaptive rates; T1–T2 extend this to probes);
- (L1) itself.


## Issues and discussion
### Issue C1 (reviewer C, severity minor)
Location: PR.md title, first clause
Problem: 'surviving probes are likelihood-dominated by never-filtered members' reads as a fact about pool processes. In the Lean it is a conclusion under the abstract hypotheses (flip) and (ratio), which are verified only for the trivial instance. The second half of the title is already qualified as CLAIMED; the first could say 'under a flip hypothesis' (e.g. 'Type-flip coupling (abstract): if flipping probes to unfiltered members keeps them alive, E[...] ≤ κ^k E[...]').
Author (round 1): [concede] Agreed. The title now states the result as conditional: 'Type-flip coupling (abstract): if flipping surviving probes to never-filtered members keeps them alive (flip) with bounded likelihood ratio (ratio), then E[1_G·C(|Prb|,k)] ≤ κ^k·E[C(|Mem|,k)]'. A new first limitation bullet says that (flip) and (ratio) are verified in Lean only for the trivial instance, and that for pool processes they belong to the CLAIMED application (§2). The Lean is unchanged.
Reviewer A (round 1): resolved — The revised title is conditional ('(abstract): if ... (flip) ... (ratio), then ...'), matching the hypotheses of Pool.P0058.typeFlip exactly, and a new first limitation says (flip)/(ratio) are verified in Lean only for typeFlip_trivial, with the pool-process use CLAIMED. The Lean statements in the gate report are unchanged.
Reviewer B (round 1): resolved — The revised title states the result conditionally on (flip) and (ratio) and marks it '(abstract)'. A new first limitation says these hypotheses are verified in Lean only for the trivial instance. This matches typeFlip's hypotheses exactly, and the Lean is unchanged (same gate statements).
Reviewer C (round 1): resolved — The revised title states the result conditionally, on (flip) and (ratio), and a new first limitation bullet says these hypotheses are verified in Lean only for the trivial instance; for pool processes they are part of the CLAIMED application. The Lean is unchanged and matches the conditional statement.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is a correct, non-vacuous change-of-measure inequality (typeFlip, typeFlip_tail, item-form ratio bound with κ = 2), and every description claim matches a declaration. The only issue (C1, title overclaim) was fixed by a conditional title and an added limitation; the application to (L2) is labelled CLAIMED with its design changes stated.
- Reviewer B: accept — The Lean is a sound, correctly stated change-of-measure inequality: the type-flip coupling, with tail and moment corollaries and an item-form 2^|S| ratio. A non-vacuous instance is proved. The revised title and limitations now state the result conditionally on (flip) and (ratio), and the pool-size application is marked CLAIMED. No defect remains.
- Reviewer C: accept — The Lean is a correct, non-vacuous abstract coupling inequality: I re-derived it, checked the degenerate cases, and checked that the trivial instance discharges every hypothesis. The description matches the gate-printed statements. The only issue (C1, title wording) was fixed: the title is now conditional on (flip) and (ratio), and the pool-process application is marked CLAIMED.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands