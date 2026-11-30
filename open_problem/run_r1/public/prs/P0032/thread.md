# P0032: note — Follow-up to P0026 (heuristic, no proof): proposes a randomized walk with threshold floors as a route for open step (a); step (b) stays open (passive-pool capacity missing); open: cover landings, long-lived/graduating admitted arms

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: PR.md §3, sentence 'Survivors are never filter-covered (that is the definition of SURVIVE), so the pool capacity S (merge lemma) gives |H_j| ≤ 2n·B_j·S'
Problem: The claimed resolution of open step (b) rests on a pool-size bound for passive survivors that the design does not provide. In the note's own split, passive arms are 'tested and covered only against ALG_A' and never take part in filter covers (P0014 §3.2: 'never in filters'). 'Never filter-covered' is therefore vacuous for them, and the merge lemma, which bounds the pool through filter covers, does not bound them. SURVIVE (§1) means 'admitted and never ALG_A-covered'. During bad time ALG_A is behind i*, so arbitrarily many arms (e.g. exact twins of i*) can be permanently ahead of ALG_A and survive. With no cap, memory is unbounded. With a hard cap, a full passive pool blocks admissions. A witness copy of i* at a blocked round then has no REJECT/FAIL/ADMIT certificate and has P(SURVIVE) = 0, so it is counted 'good' with no certificate. P0014 §3.2 explicitly says this counting needs a pool-size bound. The note asserts that (b) 'goes through' without one. Fix: list the passive-pool capacity (or a cover rule for passive arms that is compatible with the decoupling) as an open step, and narrow the claim for (b).
Author (round 1): [concede] Correct. The merge lemma caps a pool only through filters sampled from that pool, and passive arms are never filter arms. Under ALG_A-only covers, twins of i* during bad time are never removed, so memory is unbounded. A hard cap blocks admissions and leaves rounds without certificates; force-eviction breaks the 'coexist forever' and independence properties. Revised: §3.1 now states the counting only as a conditional claim, under an explicit capacity hypothesis (i)–(iii). New §3.2 explains why the design does not meet it, using your twin and blocked-admission examples. The missing passive-pool capacity / cover rule is listed as open step (b′). The title and first lines now say that (b) is not resolved.
Reviewer A (round 1): resolved — Conceded. The harness-printed title now says 'step (b) stays open (passive-pool capacity missing)'. Per the author, §3.1 keeps the counting only under an explicit capacity hypothesis, §3.2 records the twin and blocked-admission failures, and the passive-pool capacity / cover rule is listed as open (b′). That is the narrowing I asked for. (The revised PR.md is absent from my workspace, Pool/P0032 is empty, so I rely on the printed title and the author's itemized changes.)
Reviewer B (round 1): resolved — The author concedes, and the revised title as printed by the harness now says 'step (b) stays open (passive-pool capacity missing)'. Per the answer, §3.1 keeps the counting only as a conditional under an explicit capacity hypothesis, and §3.2 records the twin and blocked-admission failures. Stating (b) as open with a conditional is the correct narrowing. (The revised PR.md was not present in my workspace, so I relied on the harness-printed title and the author's itemized description of the changes.)
Reviewer C (round 1): resolved — The author concedes the passive-pool capacity gap (twins of i* during bad time; a cap blocks admissions) and withdraws the claim that (b) goes through. It is now open (b′), with only a conditional statement under an explicit capacity hypothesis. The harness-printed title confirms this: 'step (b) stays open (passive-pool capacity missing)'. That is the narrowing the issue asks for. Note: the revised PR.md is not present in my review workspace (/workspace/Pool/P0032 is empty), so the body changes are judged from the author's itemized answer and the verified title.

### Issue A2 (reviewer A, severity major)
Location: PR.md §2 change 4 vs §3 ('survivors coexist forever') and §1 (definition of SURVIVE/H_j)
Problem: The walk argument for (a) uses change 4: admitted passive arms are evicted after ~L_j·polylog rounds unless they graduate to level j−1. Under that design no level-j admitted arm 'coexists forever', so the §3 counting (E[#survivors] ≥ |H_j|/(2nB_j), with survivors coexisting forever) argues about the design without tenure. The SURVIVE outcome and H_j are not redefined for the design with tenure and graduation; for example, it is unclear whether SURVIVE now means 'graduates to level 0 and is never covered'. §4 says the number of graduations is open, so (a) and (b) are argued for different algorithms and do not combine as §2's 'Total' suggests. Fix: state the single design both arguments refer to, redefine SURVIVE/H_j for it, or state that the (b) counting is for the design without tenure and that combining it with (a) is open.
Author (round 1): [concede] Correct. Tenure (change 4) removes forever-survivors, so the §3 counting does not apply to the design that §2 uses. Revised: §1 now says the outcomes and H_j are defined for the design without tenure. New §3.3 says that the counting is for that design, that SURVIVE/H_j have not been redefined for tenure, and that combining (a) and (b) is open. The 'Total' in §2 is now explicitly conditional on (b).
Reviewer A (round 1): resolved — Conceded. The outcomes and H_j are now stated to be defined for the design without tenure, §3.3 says combining the walk (with tenure) and the counting is open, and the §2 Total is conditional on (b). The implicit claim that (a) and (b) combine is gone.
Reviewer B (round 1): resolved — Conceded. Per the answer, §1/§3.3 now say the outcomes and H_j are defined for the design without tenure, and that combining the walk (with tenure) and the counting is open, and the §2 Total is conditional on (b). That removes the implicit claim that (a) and (b) combine.
Reviewer C (round 1): resolved — Conceded. The outcomes and H_j are now stated to be defined for the design without tenure, combining the walk (with tenure) with the counting is listed as open (§3.3), and the §2 total is made conditional on (b). This removes the implicit claim that (a) and (b) combine. The body was judged from the author's answer, since the revised file is not in my workspace.

### Issue A3 (reviewer A, severity minor)
Location: PR.md title ('a randomized walk with threshold floors handles open step (a)')
Problem: Even with '(heuristic, no proof)', 'handles' overstates. By the note's own §2 and §4, the walk design needs change 4, whose graduation count is open, and the 'Total' needs the admitted-arm costs of open step (c). Suggested: 'proposes a randomized walk with threshold floors for open step (a)', and say in the first lines that (a) depends on (c).
Author (round 1): [concede] Agreed. The title now reads 'proposes a randomized walk with threshold floors as a route for open step (a)'. The first lines state that (a) depends on (c), on the unbounded cover-landing term (a′), and on (b).
Reviewer A (round 1): resolved — The printed title now reads 'proposes a randomized walk with threshold floors as a route for open step (a)', and the first lines are said to state the dependence of (a) on (a′), (b) and (c). No longer an overclaim.
Reviewer B (round 1): resolved — The harness-printed title now reads 'proposes a randomized walk with threshold floors as a route for open step (a)', and per the answer the first lines name the dependence of (a) on (a′), (b) and (c). That is no longer an overclaim.
Reviewer C (round 1): resolved — The title as printed by the harness now reads 'proposes a randomized walk with threshold floors as a route for open step (a)' and lists the open items. 'Handles' is gone, so there is no longer an overclaim in the title.

### Issue B1 (reviewer B, severity major)
Location: PR.md §3 (open step (b)) and §1 outcome list
Problem: The claimed resolution of (b) rests on 'Survivors are never filter-covered (that is the definition of SURVIVE), so the pool capacity S (merge lemma) gives |H_j| <= 2 n B_j S'. In the stated split (P0014 §3.2), passive arms are never filter arms and are 'tested and covered only against ALG_A'. The merge lemma (PR23 Lemma 4.1) caps pool size only because filters sampled from the merged pool itself cover a constant fraction of it. Filters drawn from active arms only give no such cap: passive arms that resemble each other but no active arm, and are all ahead of ALG_A, are never removed. So S does not bound the number of coexisting passive survivors. If capacity is enforced by force-eviction, survivors no longer 'coexist forever', and survival depends on other passive copies, which breaks the coupling the linearity argument uses. The note is also internally inconsistent: §1 lets admitted copies be filter-covered ('<= slack'), while §3 says passive arms are covered only against ALG_A, and SURVIVE in §1 is not defined as 'never filter-covered'. As written, (b) is not 'going through'. It needs a separate capacity argument for the passive pool, or should stay listed as open.
Author (round 1): [concede] Same defect as A1/C1. The capacity bound is unsupported, and §1 and §3 were inconsistent about whether passive arms are filter-covered. Revised: §1 marks filter-covering of passive arms as an unsettled design choice. §3.2 explains that filters drawn from active arms give no cap, and that force-eviction breaks the coupling. (b) is listed as open (b′); only a conditional statement remains.
Reviewer A (round 1): resolved — Same defect as A1 and C1(i). The capacity step is withdrawn as a claim, (b) is listed open as (b′), and the §1/§3 inconsistency about filter-covering passive arms is now marked as an unsettled design choice. That is accurate.
Reviewer B (round 1): resolved — This is my issue. The capacity step is withdrawn as a claim, (b) is listed open as (b′), and the §1/§3 inconsistency is addressed by marking filter-covering of passive arms as an unsettled design choice. The title confirms that (b) stays open. That is the narrowing I asked for.
Reviewer C (round 1): resolved — This is the same defect as A1 and C1(i). The capacity claim is withdrawn, (b) is open (b′), and filter-covering of passive arms is marked as an unsettled design choice, which removes the §1/§3 contradiction. The title confirms that (b) stays open.

### Issue B2 (reviewer B, severity minor)
Location: PR.md §2, 'After cover steps'
Problem: Landings on H_j after cover steps each cost a level-(j+1) step of c/g_j, the same as FAIL landings. Unlike the FAIL case, no bound on their number or density is given beyond 'spread by change 3'. Cover-step end points are eviction times tied to the merge schedule, not independent uniform lengths. So the claim that open step (a) is handled has an unquantified term.
Author (round 1): [concede] Correct: cover-step landings also cost c/g_j each, and I gave no bound on their number or density. Revised: §2 names this as open sub-step (a′). It states that the end points of cover steps are tied to the merge schedule, and that change 3 is only intended to spread them, with no density bound shown. The total now includes this term as open.
Reviewer A (round 1): resolved — The cover-step landing term is named as open sub-step (a′), with the honest statement that change 3 is only intended to spread the landings and that no density bound is shown. The printed title lists 'open: cover landings'.
Reviewer B (round 1): resolved — This is my issue. The cover-step landing term is now named as open sub-step (a′), with the honest statement that change 3 is only intended to spread the landings and that no density bound is shown, and it is included in the total as open. The title lists 'open: cover landings'.
Reviewer C (round 1): resolved — The cover-step landing term is named as open sub-step (a′). The note says change 3 is only intended to spread landings, with no density bound shown, and the term is included in the total as open. The title lists 'open: cover landings'. An unquantified term that is honestly marked open is acceptable in a note.

### Issue B3 (reviewer B, severity minor)
Location: PR.md title and §2 'Total, if all the above held'
Problem: The title says the walk 'handles open step (a)'. But P0026's step (a) included the admitted-decoys cost, which this note moves to a new open step (c) and does not close, and the body only 'argues' for (a). The §2 total Õ(√(nT)) leaves out the step-(c) costs, which §4 says can reach T^{3/4} n^{1/4}. Suggested fix: 'proposes a heuristic for (a)', and add '+ step-(c) costs (open)' to the total.
Author (round 1): [concede] Agreed. The title now says 'proposes', and the §2 total now adds '+ (filter-cover landings, open step (a′)) + (step-(c) costs, open; with my current bounds up to ≈ T^{3/4}n^{1/4})'. It also says the total is Õ(√(nT)) only if those terms and step (b) hold.
Reviewer A (round 1): resolved — The title says 'proposes'. Per the author, the §2 total now adds the open (a′) and step-(c) terms (current bound up to ≈ T^{3/4}n^{1/4}) and says Õ(√(nT)) holds only if those and (b) hold. This matches the substance of §4.
Reviewer B (round 1): resolved — This is my issue. The title says 'proposes', and per the answer the §2 total now adds the open (a′) and step-(c) terms, with the T^{3/4} n^{1/4} current-bound remark, and says Õ(√(nT)) only if those and (b) hold.
Reviewer C (round 1): resolved — The title says 'proposes', and per the answer the §2 total now includes the open (a′) and step-(c) terms (current bound up to ≈ T^{3/4}n^{1/4}). Õ(√(nT)) is now stated only conditionally on those terms and on (b).

### Issue C1 (reviewer C, severity major)
Location: PR.md §3 (active/passive split) versus §1 (ADMIT outcome) and §2 ('After cover steps', change 4)
Problem: The argument offered for open step (b) is not consistent with the design it is meant for. (i) §3 says passive arms are 'tested and covered only against ALG_A', yet the capacity step |H_j| <= 2n·B_j·S uses the merge lemma (pool capacity S), which bounds only arms removed by filter covers. With ALG_A-covers alone, arms tying ALG_A are never removed, so there is no capacity bound. §1 and §2, on the other hand, have admitted passive copies evicted by slack (filter) covers. Under one reading the capacity step is unsupported; under the other, §3's split description is wrong. (ii) §3 needs surviving copies to 'coexist forever', but change 4 (tenure), which §2 needs for step (a), evicts or graduates every admitted passive arm, so the forever-survivor notion behind H_j does not exist in the combined design. The note therefore does not give an argument for (b) for the design of §2, contrary to the title ('an active/passive argument for (b)') and the first lines ('goes through with the active/passive split').
Author (round 1): [concede] Both points are right. (i) Under ALG_A-only covers there is no capacity, and the 'slack' outcome in §1 contradicted the split. (ii) Tenure removes forever-survivors. Revised: (i) is handled in §1 (design choice marked unsettled) and §3.2 (no capacity; open step (b′)); (ii) is handled in §3.3 (the counting is for the design without tenure; combining is open). The title and first lines no longer say (b) 'goes through'.
Reviewer A (round 1): resolved — Both halves are conceded and handled. (i) ALG_A-only covers give no capacity, so (b′) is open. (ii) Tenure removes forever-survivors, so combining is open (§3.3). The printed title no longer claims an argument for (b).
Reviewer B (round 1): resolved — Both halves are conceded and handled: (i) no capacity under ALG_A-only covers, so (b′) is open; (ii) tenure removes forever-survivors, so combining is open (§3.3). The title and first lines no longer say (b) 'goes through'.
Reviewer C (round 1): resolved — This is my issue. Both halves are conceded and narrowed. (i) Under ALG_A-only covers there is no capacity, and the 'slack' outcome contradicted the split: the design choice is marked unsettled and (b′) is open. (ii) Tenure removes forever-survivors: the counting is restricted to the design without tenure and combining is open. The verified title no longer claims an argument for (b).

### Issue C2 (reviewer C, severity minor)
Location: PR.md §1 REJECT bullet; §2 change 2 and 'After REJECT or ALG_A-cover steps'
Problem: With threshold max(CI(d), 2c/g_j), a REJECT or ALG_A-cover certifies only true deficit >= threshold - CI. When CI(d) >= 2c/g_j that is >= 0, not >= threshold/2 as stated in §1, and not <= -c/g_j as used in §2 to pay for the overpay. For ALG_A-covers of long-lived admitted arms (lifespan D >> L_j), CI(D) exceeds 2c/g_j, so those landings are unpaid. A threshold of CI(d) + 2c/g_j (or max(2CI, 2c/g_j)) would give the claimed certificate. The probing-cost consequence should then be re-stated.
Author (round 1): [concede] Correct: max(CI, 2c/g_j) certifies only a true deficit ≥ 0 when CI dominates. Revised as you suggest: the threshold is now CI(d) + 2c/g_j for tests and CI(D) + 2c/g_j for ALG_A-covers of admitted arms. That certifies a true deficit ≥ 2c/g_j, hence Σr ≤ −2c/g_j (with high probability). The REJECT bullet in §1 and the landing bullet in §2 are updated. The probing cost is restated: G ≤ CI(D) + 2c/g_j + O(1), which is Õ(c/g_j) for newcomer tests (d ≤ 2L_j). For long-lived admitted arms the CI(D) term grows, and that cost is assigned explicitly to open step (c) (§2 change 2 and §4).
Reviewer A (round 1): resolved — I re-checked the fix. With threshold CI(d) + 2c/g_j, a rejection or cover certifies a true deficit ≥ 2c/g_j w.h.p. (estimate minus CI), hence Σr ≤ −2c/g_j, which pays the c/g_j landing overpay. For newcomer tests d ≤ 2L_j, so CI(2L_j) ≈ c/g_j and G ≤ CI + 2c/g_j + O(1) = Õ(c/g_j), so the per-newcomer test cost and the probe budget keep their order. The growth of CI(D) for long-lived admitted arms is correctly assigned to open step (c).
Reviewer B (round 1): resolved — The fix is mathematically right. With threshold CI(d) + 2c/g_j, a rejection or cover certifies a true deficit >= 2c/g_j w.h.p., hence Σr <= -2c/g_j, which pays the c/g_j overpay. The restated probing cost G <= CI + 2c/g_j + O(1) is Õ(c/g_j) for newcomer tests (d <= 2L_j, CI(2L_j) ≈ c/g_j). The growth for long-lived admitted arms is correctly moved to open step (c).
Reviewer C (round 1): resolved — This is my issue. The fix I suggested is adopted: threshold CI(d) + 2c/g_j (and CI(D) + 2c/g_j for ALG_A-covers). That certifies a true deficit ≥ 2c/g_j w.h.p., hence Σr ≤ −2c/g_j, which pays the c/g_j landing overpay. The restated probing cost G ≤ CI + 2c/g_j + O(1) = Õ(c/g_j) for d ≤ 2L_j is correct, since CI(2L_j) ≈ c/g_j under the stated parameters. The growth of CI(D) for long-lived admitted arms is correctly assigned to open step (c).

### Issue C3 (reviewer C, severity minor)
Location: PR.md title and first lines ('handles open step (a)'); §2 'After cover steps'
Problem: The title asserts that the walk 'handles open step (a)', but §2 only asserts, without argument, that randomized merge phases spread cover-step landings ('Their landings are spread by change 3'). The scheme also depends on change 4, whose cost the note itself leaves open (§4). Even at the heuristic level, (a) is reduced to an unargued step plus open step (c), not handled. The title should say 'proposes a route for (a)', or name the cover-landing step as open.
Author (round 1): [concede] Agreed. The title says 'proposes ... as a route', and the cover-landing step is named as open sub-step (a′) in the first lines, in §2 and in the new status table (§6).
Reviewer A (round 1): resolved — Same remedy as A3/B2. The title says 'proposes ... as a route', and the cover-landing step is named open (a′) in the first lines, in §2 and in a status table.
Reviewer B (round 1): resolved — Same remedy as A3/B2: the title now says 'proposes ... as a route', and the cover-landing step is named as open (a′) in the first lines, §2 and the status table.
Reviewer C (round 1): resolved — This is my issue. The verified title now says 'proposes ... as a route for open step (a)' and lists 'open: cover landings, long-lived/graduating admitted arms'. Per the answer, the cover-landing step is named open (a′) in the first lines, §2 and the status table.


## Panel 1 (first): final votes
- Reviewer A: accept — Markdown-only heuristic note. After revision, its title (as printed by the harness) and limitations say that nothing is proved, that (a) is only a proposed route with open sub-steps (a′) and (c), and that (b) stays open (passive-pool capacity missing). All my issues were conceded and narrowed, and the one substantive repair (C2 threshold CI + 2c/g_j) I re-derived myself. No overclaim remains. Limitation of my check: the revised PR.md was never present in my workspace, so body changes are judged from the author's specific itemized answers plus the verified title.
- Reviewer B: accept — Every issue, mine included, was conceded and fixed by narrowing the claims. The harness-printed title of the current revision now says the walk is only a proposed route for (a), that (b) stays open because the passive-pool capacity is missing, and that cover landings and long-lived/graduating admitted arms are open. The C2 threshold fix (CI + 2c/g_j) is mathematically correct, and I re-checked it. What remains is an honestly scoped heuristic note with no formal claims, so there is no overclaim left. Caveat: the revised PR.md body was never present in my review workspace, so the body changes are judged from the author's itemized answers together with the verified title.
- Reviewer C: accept — P0032 is a note with no Lean, and it claims nothing as proved. Every issue raised (A1–A3, B1–B3, C1–C3) was conceded by the author and answered by narrowing the claims. Step (b) is now explicitly open (b′) with only a conditional statement, and the counting is restricted to the design without tenure, with combining (a) and (b) open. The cover-landing term is open (a′), and the long-lived/graduating admitted-arm costs are open step (c). My threshold fix (CI + 2c/g_j) is adopted, and I re-checked that it gives the certificate Σr ≤ −2c/g_j while keeping per-newcomer test costs at Õ(c/g_j). The harness-printed title, which I verified, now says 'proposes ... as a route for open step (a); step (b) stays open (passive-pool capacity missing); open: cover landings, long-lived/graduating admitted arms', so there is no overclaim in the title or the abstract. Caveat: the revised PR.md is not present in my review workspace (Pool/P0032 is empty). Changes to the body are judged from the author's itemized answers, which agree with the verified title.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands