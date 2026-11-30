type: note
title: Follow-up to P0026 (heuristic, no proof): proposes a randomized walk with threshold floors as a route for open step (a); step (b) stays open (passive-pool capacity missing); open: cover landings, long-lived/graduating admitted arms
tags: upper-bound, boosting, walk, admission-test
depends: P0026, P0014, P0022

**Limitations up front.** No Lean. Nothing is proved. Everything is CLAIMED, as pen-and-paper heuristics on top of the
heuristic design of P0026. This note establishes no regret bound and closes none of P0026's open steps.
- **(a) is not handled.** §2 proposes a route for P0026's open step (a) (the multi-level walk: remainders and scattered
  bad rounds): four design changes and a landing-probability argument. The route has three gaps: the landings after
  filter-cover steps are not bounded (§2, open step (a′)); it needs change 4 (tenure), whose cost is open (step (c),
  §4); and its total uses the bound on |H_j| from step (b), which is open.
- **(b) is not resolved.** §3 gives a counting argument for the measure of H_j. It works only under a capacity bound for
  the passive pool, and the active/passive design does not provide one (§3.2). It is also stated for the design
  without tenure, so it does not yet combine with the route for (a) (§3.3).
- It names a new open step (c): the cost of admitted arms that stay long or graduate (§4).
Even if every gap were closed, the result would be only the heuristic Õ(√(nT)) accounting of P0026, with every
Peng–Rubinstein-type ingredient (merge lemma with estimates, strongly adaptive exploitation, union bounds) still to be
proved.

## 1. Setting (P0026, with dilation)

Levels j = 0..R, gap scales g_j = 2^j·√(n/T), test lengths L_j ≈ c/g_j² with c = polylog, sampling periods
B_j = M·√(T/n)/g_j. CI(d) denotes the confidence width of a d-round estimate (CI(L_j) = Õ(1/g_j)).

The **design without tenure** (changes 1–3 of §2) is the one used in §3. For the analysis, a witness copy of i* starts
at each round t and each level j. Its outcomes are:
- **REJECT** at t+d. The estimated deficit behind ALG_A is ≥ CI(d) + 2c/g_j (threshold of change 2). With high
  probability the true deficit is then ≥ 2c/g_j, which gives Σ_{[t,t+d)} r ≤ −2c/g_j.
- **FAIL** at t+ℓ. Not ahead by g_j·ℓ/2 beyond the confidence width, which gives Σ_{[t,t+ℓ)} r ≤ g_j·ℓ.
- **ADMIT**, then evicted at time e. An ALG_A-cover (same threshold) gives Σ_{[t,e)} r ≤ −2c/g_j. Whether admitted
  passive arms can also be filter-covered is a design choice that is not settled (§3.2). If they can, a filter cover
  gives Σ_{[t,e)} r ≤ slack.
- **SURVIVE**: admitted and never evicted.

Here r_u is the per-round regret of ALG_A against i*. H_j = {t : P(SURVIVE) ≥ 1/2}. The goal is
Σ_u r_u ≲ Σ_j g_j·|H_{j−1}| + n·B_R·polylog.

## 2. Open step (a): a proposed route, with gaps

**Changes.**
1. **Randomized test lengths.** Every level-j test has length ℓ ~ Uniform[L_j, 2L_j], from its own coin.
2. **Threshold floors.** A level-j test rejects only when the estimated deficit is ≥ CI(d) + 2c/g_j. An arm admitted at
   level j is ALG_A-covered only when its estimated deficit over its lifespan D is ≥ CI(D) + 2c/g_j. (The first version
   used max(CI, 2c/g_j). When CI ≥ 2c/g_j that certifies only a true deficit ≥ 0, which does not pay for the overpay
   below.) By the probing-cost identity (P0014 §3.1), an arm is charged r·G at eviction with
   G ≤ CI(D) + 2c/g_j + O(1). For newcomer tests (d ≤ 2L_j) this is Õ(c/g_j), the order used in P0026 §2. For admitted
   arms with lifespan D ≫ L_j, the CI(D) term grows. That cost belongs to open step (c) (§4) and is not bounded here.
3. **Randomized merge phases**, intended to spread out the landings of filter-cover steps.
4. **Tenure for admitted passive arms.** See §4 for why it is needed and what it leaves open.

**Landing argument (heuristic).** The walk takes, at round t, the coarsest level j with t ∉ H_j, and jumps to the end
of that certificate. Overpay arises only when a level-(j+1) step started on a j-bad round covers j-good rounds. Each
such landing costs at most one level-(j+1) step, 2·g_{j+1}·L_{j+1} = c/g_j. Landings come in three kinds:
- **After REJECT or ALG_A-cover steps.** By change 2, such a step contributes ≤ −2c/g_j (with high probability), which
  pays for the overpay c/g_j.
- **After FAIL steps.** FAIL steps of level i ≤ j have length in [L_i, 2L_i], hence length ≥ L_j. So their start points
  are ≥ L_j apart, and their end point has density ≤ 1/L_j. Each u ∈ H_j is therefore landed on with probability
  ≤ 2(R+1)/L_j. The expected overpay is ≤ |H_j|·2(R+1)·(c/g_j)/L_j = 2(R+1)·g_j·|H_j|, which is the target rate.
- **After filter-cover steps: open step (a′).** Cover steps of level j start on level-j walked time and last ≥ L_j,
  since admission takes a full test. Their slacks sum to ≤ √(#steps·time_j) ≤ time_j/√L_j = O(g_j·time_j). Their
  landings also cost c/g_j each. I give **no bound** on their number or density. Their end points are eviction times
  tied to the merge schedule, not independent uniform lengths. Change 3 is meant to spread them, but I have not shown
  a density bound of the form ≤ polylog/L_j. Without it this term is unquantified.

When SURVIVE is realized at a good round (probability < 1/2), the walk retries one level deeper. The expected overpay
is ≤ (1/2)·c/g_{j+1} per landing on a good round. These landings number ≈ time_j/L_j, which gives O(g_j) per round.

**Total, conditional on all open steps:** Σ_u r_u ≲ Σ_j O(R·g_j)·|H_{j−1}| + n·B_R·polylog + (slack terms)
+ (filter-cover landings, open step (a′)) + (step-(c) costs, open; with my current bounds up to ≈ T^{3/4}n^{1/4}).
This is Õ(√(nT)) only if (a′) and (c) cost Õ(√(nT)) and |H_j| ≲ n·B_j·polylog holds, which needs step (b) (§3,
open).

## 3. Open step (b): bad-time counting with ALG-relative tests (still open)

### 3.1 What the counting argument gives, conditionally

P0026's reviewer B1 objected:
- passive copies are never exploited, so a surviving copy does not make later bad time cheap;
- exploited copies change ALG, which every later test compares against.

The counting is meant to bound the **measure** of H_j, without needing surviving copies to be exploited. It uses the
split of P0014 §3.2:
- Active arms are exploited by ALG_A, are the only filter arms, and learn only on active rounds.
- Passive arms are probed only on passive rounds (one categorical slot per round), never exploited, and (in P0014's
  version) tested and covered only against ALG_A.
- Fix the losses and the whole active process. Then passive copies cannot influence anything active. The passive
  level-j copies of i* are sampled at rate 1/(n·B_j) per round. A copy sampled at a round of H_j survives with
  probability ≥ 1/2.

**Conditional claim.** Suppose that, in the design without tenure, (i) at most S passive arms coexist at any time,
(ii) this capacity is enforced without force-evicting survivors and without blocking admissions, and (iii) whether a
copy survives does not depend on the other passive copies. Then survivors coexist forever,
E[#survivors] ≥ |H_j|/(2n·B_j), and |H_j| ≤ 2n·B_j·S.

The regret in H_j is not made cheap by the survivors. It is charged to level j+1, or at 1 per round at the deepest
level.

### 3.2 Why the conditions are not met: the passive pool has no capacity bound

(Raised by all three reviewers; I agree.) The first version said that survivors "are never filter-covered, so the pool
capacity S (merge lemma) gives |H_j| ≤ 2n·B_j·S". That is wrong.
- The merge lemma (PR23 Lemma 4.1) caps a pool only because filters sampled **from that pool** cover a constant fraction
  of it. In the split, passive arms are never filter arms, so filters drawn from active arms give no cap on the passive
  pool.
- If passive arms are covered only against ALG_A (P0014's version), then during bad time, when ALG_A is behind i*,
  arbitrarily many passive arms (for example exact twins of i*) stay ahead of ALG_A and are never removed. Memory is
  then unbounded.
- With a hard cap, a full passive pool blocks admissions. A witness copy of i* at a blocked round then has no
  REJECT/FAIL/ADMIT certificate and P(SURVIVE) = 0. That round is counted good without a certificate. If the cap is
  enforced by force-eviction instead, survivors no longer coexist forever, and survival depends on the other passive
  copies. That breaks condition (iii), which the linearity argument uses.
- §1 of the first version also let admitted copies be filter-covered ("≤ slack"), which contradicts covering passive
  arms only against ALG_A. Even with filter covers by active filters, the first point applies.

**Open step (b′):** a capacity rule for the passive pool (or a cover rule for passive arms) that bounds memory, gives
every round a certificate, and keeps the survival of a copy independent of the other passive copies.

### 3.3 The counting is for the design without tenure

Change 4 (tenure, §4), which the route for (a) needs, evicts or graduates every admitted passive arm. In that design no
level-j arm coexists forever, so SURVIVE and H_j as defined in §1 do not apply. I have not redefined them for it. One
candidate is "graduates to level 0 and is never covered", but I have not checked it. So the counting of §3.1 and the
route for (a) refer to different designs. **Combining them is open.**

## 4. New open step (c): long-lived and graduating admitted arms

The probing-cost identity charges an admitted arm r·G at its eviction time, where G ≤ CI(D) + 2c/g + O(1). An
admitted arm that "hovers" just behind ALG_A for D rounds therefore costs up to about c·√(r·D). With N admissions,
Σ_j √(r·D_j) can reach √(r·N·S·T). For N ≈ √(nT)/M admissions (deep levels), this is about T^{3/4}n^{1/4}, which is
too much.

Two partial remedies, neither closed:
- **Tenure for passive arms.** An arm admitted at level j keeps its place for about L_j·polylog rounds. Then it is
  evicted, unless its whole-lifespan record against ALG_A shows an advantage ≥ g_{j−1} per round, in which case it
  graduates to level j−1. Eviction at expiry gives a FAIL-type certificate at rate g_{j−1}. Each tenure costs
  O(polylog/g_j). **Open:** the number of graduations. An arm reaching level i costs about polylog/g_i. The two bounds
  I have (from admissions at deeper levels, and from pool-time S·T/L_{i+1}) do not combine to Õ(√(nT)). One would need
  that sustained advantages over ALG_A are rare. Plausibly this follows from exchangeability of the active/passive
  coin, but that is not shown. Tenure also changes the definitions used in §3 (see §3.3).
- **Active arms without forced probes.** If ALG_A is EXP3-IX with fixed share, active arms are observed by
  exploitation itself, so hovering actives cost nothing extra. **Open:** filter covers then need two-sided accuracy of
  chain arms (which are frequently played, plausibly fine) and one-sided accuracy of covered arms (IX). The merge
  lemma's capacity argument needs covered arms not to be badly underestimated, which relies on EXP3's
  self-correction and has not been checked.

## 5. Self-check simulations (not evidence)

The simplified simulator of P0026 §5 (no tenure, no split, no passive capacity issue modelled) shows no T^{2/3}-type
growth on two additional decoy instances:
- decoys that spike in random windows;
- decoys that spike and then hover 0.02 behind i*.

On both, regret / √(nT) ≤ 2.2 at T ∈ {2·10⁴, 8·10⁴, 3.2·10⁵}. These runs say nothing about the open steps above. In
particular, the simulator does not model the passive-pool capacity problem of §3.2.

## 6. Status of P0026's open steps after this note

| step | status |
|---|---|
| (a) multi-level walk | route proposed (§2); open sub-steps (a′) cover landings and (c); needs (b) |
| (b) bad-time counting | open; conditional argument (§3.1); missing passive-pool capacity (b′) and a tenure-compatible definition of H_j |
| (c) long-lived / graduating admitted arms | new, open (§4) |
