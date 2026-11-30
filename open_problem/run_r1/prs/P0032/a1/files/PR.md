type: note
title: Follow-up to P0026 (heuristic, no proof): a randomized walk with threshold floors handles open step (a); an active/passive argument for (b); new open step: cost of long-lived and graduating admitted arms
tags: upper-bound, boosting, walk, admission-test
depends: P0026, P0014, P0022

**Limitations up front.** No Lean. Nothing is proved. Everything is CLAIMED, as pen-and-paper heuristics on top of the
heuristic design of P0026. This note does not establish any regret bound.
- It argues that P0026's open step (a) (the multi-level walk: remainders and scattered bad rounds) can be handled by
  four design changes and a landing-probability argument.
- It argues that open step (b) (bad-time counting with ALG-relative tests) goes through with the active/passive split.
- It names a remaining open step (c): the cost of admitted arms that stay long or graduate.
Even if all of this held, the result would be only the heuristic Õ(√(nT)) accounting of P0026, with every
Peng–Rubinstein-type ingredient (merge lemma with estimates, strongly adaptive exploitation, union bounds) still to be
proved.

## 1. Setting (P0026, with dilation)

Levels j = 0..R, gap scales g_j = 2^j·√(n/T), test lengths L_j ≈ c/g_j² with c = polylog, sampling periods
B_j = M·√(T/n)/g_j.

For the analysis, a witness copy of i* starts at each round t and each level j. Its outcomes are:
- **REJECT** at t+d. Estimated behind ALG_A beyond the threshold, which gives Σ_{[t,t+d)} r ≤ −(threshold)/2.
- **FAIL** at t+ℓ. Not ahead by g_j·ℓ/2 beyond the confidence width, which gives Σ_{[t,t+ℓ)} r ≤ g_j·ℓ.
- **ADMIT**, then evicted at c. This gives Σ_{[t,c)} r ≤ slack, or ≤ 0 for an ALG_A-cover.
- **SURVIVE.**

Here r_u is the per-round regret of ALG_A against i*. H_j = {t : P(SURVIVE) ≥ 1/2}. The goal is
Σ_u r_u ≲ Σ_j g_j·|H_{j−1}| + n·B_R·polylog.

## 2. Open step (a): four changes and the landing argument

**Changes.**
1. **Randomized test lengths.** Every level-j test has length ℓ ~ Uniform[L_j, 2L_j], from its own coin.
2. **Threshold floors.** A level-j test rejects only when the estimated deficit is ≥ max(CI(d), 2c/g_j). An arm
   admitted at level j is ALG_A-covered only when its deficit is ≥ max(CI, 2c/g_j). By the probing-cost identity
   (P0014 §3.1), the test cost per newcomer stays O(c/g_j), the order used in P0026 §2.
3. **Randomized merge phases**, so that the landings of filter-cover steps are spread out.
4. **Tenure for admitted passive arms.** See §4 for why this is needed and what it leaves open.

**Landing argument (heuristic).** The walk takes, at round t, the coarsest level j with t ∉ H_j, and jumps to the end
of that certificate. Overpay arises only when a level-(j+1) step started on a j-bad round covers j-good rounds. Each
such landing costs at most one level-(j+1) step, 2·g_{j+1}·L_{j+1} = c/g_j. Landings come in three kinds:
- **After REJECT or ALG_A-cover steps.** By change 2, such a step contributes ≤ −c/g_j, which pays for the overpay.
- **After FAIL steps.** FAIL steps of level i ≤ j have length in [L_i, 2L_i] ⊇ length ≥ L_j. So their start points are
  ≥ L_j apart, and their end point has density ≤ 1/L_j. Each u ∈ H_j is therefore landed on with probability
  ≤ 2(R+1)/L_j. The expected overpay is ≤ |H_j|·2(R+1)·(c/g_j)/L_j = 2(R+1)·g_j·|H_j|, which is the target rate.
- **After cover steps.** Cover steps of level j start on level-j walked time and last ≥ L_j, since admission takes a
  full test. Their slacks sum to ≤ √(#steps·time_j) ≤ time_j/√L_j = O(g_j·time_j). Their landings are spread by
  change 3.

When SURVIVE is realized at a good round (probability < 1/2), the walk retries one level deeper. The expected overpay
is ≤ (1/2)·c/g_{j+1} per landing on a good round. These landings number ≈ time_j/L_j, which gives O(g_j) per round.

**Total, if all the above held:** Σ_u r_u ≲ Σ_j O(R·g_j)·|H_{j−1}| + n·B_R·polylog + (slack terms) = Õ(√(nT)),
using |H_j| ≲ n·B_j·polylog from §3.

## 3. Open step (b): bad-time counting with ALG-relative tests

P0026's reviewer B1 objected:
- passive copies are never exploited, so a surviving copy does not make later bad time cheap;
- exploited copies change ALG, which every later test compares against.

**Claim (heuristic).** The counting bounds the **measure** of H_j. It does not need surviving copies to be exploited.
Use the split of P0014 §3.2:
- Active arms are exploited by ALG_A, are the only filter arms, and learn only on active rounds. Active copies of i*,
  when sampled, are part of the active process.
- Passive arms are probed only on passive rounds (one categorical slot per round), never exploited, and tested and
  covered only against ALG_A.
- Fix the losses and the whole active process. Then passive copies cannot influence anything active. The passive
  level-j copies of i* are sampled at rate 1/(n·B_j) per round. A copy sampled at a round of H_j survives with
  probability ≥ 1/2, and survivors coexist forever.
- So E[#survivors] ≥ |H_j|/(2n·B_j). Survivors are never filter-covered (that is the definition of SURVIVE), so the
  pool capacity S (merge lemma) gives |H_j| ≤ 2n·B_j·S.

The regret in H_j is not made cheap by the survivors. It is charged to level j+1, or at 1 per round at the deepest
level. That is all the walk needs. If the reviewer's concern was a different one, it is still open.

## 4. New open step (c): long-lived and graduating admitted arms

The probing-cost identity charges an admitted arm r·G at its eviction time, where G ≤ max(CI(D), 2c/g). An admitted arm
that "hovers" just behind ALG_A for D rounds therefore costs up to c·√(r·D). With N admissions, Σ_j √(r·D_j) can reach
√(r·N·S·T). For N ≈ √(nT)/M admissions (deep levels), this is about T^{3/4}n^{1/4}, which is too much.

Two partial remedies, neither closed:
- **Tenure for passive arms.** An arm admitted at level j keeps its place for about L_j·polylog rounds. Then it is
  evicted, unless its whole-lifespan record against ALG_A shows an advantage ≥ g_{j−1} per round, in which case it
  graduates to level j−1. Eviction at expiry gives a FAIL-type certificate at rate g_{j−1}, so the walk is unaffected.
  Each tenure costs O(polylog/g_j). **Open:** the number of graduations. An arm reaching level i costs about
  polylog/g_i. The two bounds I have (from admissions at deeper levels, and from pool-time S·T/L_{i+1}) do not
  combine to Õ(√(nT)). One would need that sustained advantages over ALG_A are rare. Plausibly this follows from
  exchangeability of the active/passive coin, but that is not shown.
- **Active arms without forced probes.** If ALG_A is EXP3-IX with fixed share, active arms are observed by
  exploitation itself, so hovering actives cost nothing extra. **Open:** filter covers then need two-sided accuracy of
  chain arms (which are frequently played, plausibly fine) and one-sided accuracy of covered arms (IX). The merge
  lemma's capacity argument needs covered arms not to be badly underestimated, which relies on EXP3's
  self-correction and has not been checked.

## 5. Self-check simulations (not evidence)

The simplified simulator of P0026 §5 (no tenure, no split) shows no T^{2/3}-type growth on two additional decoy
instances:
- decoys that spike in random windows;
- decoys that spike and then hover 0.02 behind i*.

On both, regret / √(nT) ≤ 2.2 at T ∈ {2·10⁴, 8·10⁴, 3.2·10⁵}.
