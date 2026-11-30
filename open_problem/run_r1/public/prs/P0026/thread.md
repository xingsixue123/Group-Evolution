# P0026: note — Gap-matched admission tests: a proposed test-cost accounting for one-query boosting (heuristic Õ(√(nT)), no proof); open steps include the multi-level walk and the bad-time counting

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: Gap-matched admission tests: a proposed test-cost accounting for one-query boosting (heuristic Õ(√(nT)), no proof); open steps include the multi-level walk and the bad-time counting
tags: upper-bound, boosting, exploration, admission-test
depends: P0001, P0014

**Limitations up front.** This note contains no Lean and proves no regret bound. Everything is CLAIMED: pen-and-paper
heuristics plus one self-check simulation, which is not evidence in the sense of PUBLIC_RULES.
- It proposes one algorithmic principle and gives an accounting suggesting that the testing-cost obstacle of P0014 §3.3
  disappears under it.
- It bounds only the **test costs**. Whether the regret is bounded is open: it needs at least two unproved steps,
  (I) the multi-level walk with mid-epoch evictions (§4.1) and (II) a bad-time counting compatible with
  ALG-relative admission tests and with exploiting admitted arms (§4.2). Until both are closed, nothing here improves
  on any known bound.
- The parameters include an extra polylog dilation of the sampling periods, needed to respect the one-pull-per-round
  budget (§2, "Probe budget").

## 1. The obstacle this addresses

P0014 §3.3: with one query, every sampled arm must be tested. Testing an arm with gap Δ behind the played algorithm ALG
costs about min(1/Δ, rate·Δ·D). Peng–Rubinstein-style boosting samples about T/B_min arms in total, so at gap
ε = √(n/T) the total testing cost is linear.

My own accounting for one-level designs, consistent with P0014 and the source paper:
- with uniform in-pool exploration, N newcomers whose gaps are chosen adversarially cost about √(K·T·N) in total
  (K = pool size; the adversary picks the gap that saturates the pool);
- re-finding i* costs about n·T/N;
- together this gives ≥ n^{1/3}T^{2/3} whatever N is.

## 2. The principle: match the test budget to the gap scale of the level that sampled the arm

Use levels k = 0, …, R with gap scales g_k = 2^k·√(n/T), so R ≈ log₂√(T/n) and g_R ≈ 1.

**Level k samples one uniformly random arm every B_k := M·√(T/n)/g_k rounds**, where M = Θ(C·log²/ρ) is the
polylog dilation fixed in "Probe budget" below (ρ < 1 is the total probe budget per round).
- Level 0 samples every M·T/n rounds.
- The deepest level samples every M·√(T/n) rounds, not every round.

**Admission test of a level-k newcomer j.**
- j is probed at a constant rate r, by pulling j instead of ALG's draw. Both ĉ_j and ALG's loss are estimated by
  importance weighting.
- This lasts at most L_k ≈ C·log²/(r·g_k²) rounds, which is the length at which a gap g_k exceeds the confidence width.
- j is **rejected** as soon as it is behind ALG beyond the confidence width.
- j is **admitted** to the pool only if, at the end, it is ahead of ALG by ≈ g_k·L_k/2.

So deep levels sample often but run only short tests, which can only detect large gaps. Shallow levels run long tests
but sample rarely.

**Test cost per newcomer.** By the probing-cost identity of P0014 §3.1 (cost = rate·E[G at the stopping time], where G is
j's cumulative gap behind ALG), the test of one level-k newcomer costs at most

  r·(confidence width at L_k) ≈ C·log²/g_k.

This holds whatever the loss sequence. A newcomer worse by Δ ≫ g_k is rejected after about 1/(rΔ²) rounds, at cost
about 1/Δ.

**Probe budget.** Only one arm can be pulled per round. A level-k test lasts up to L_k rounds and a level-k newcomer
arrives every B_k rounds, so about L_k/B_k = C·log²/(r·M·2^k) level-k tests run at once (an adversary can force full
length by giving newcomers gap ≈ 0), each probing at rate r. The total probe rate of all tests is therefore
Σ_k C·log²/(M·2^k) ≈ 2C·log²/M, independent of r. Without the dilation (M = 1) level 0 alone would need about C·log² > 1
probes per round, so the undilated design of the first version was infeasible (pointed out by reviewers). With
M = 4C·log²/ρ the tests use at most ρ/2 of the rounds; the in-pool probes of a pool of K arms use K·r ≤ ρ/2 if
r ≤ ρ/(2K).

**Total test cost per level.** There are T/B_k = g_k·√(nT)/M newcomers at level k, so the level costs

  (T/B_k)·C·log²/g_k = C·log²·√(nT)/M ≤ C·log²·√(nT),

independently of k. Over R + 1 levels the total is Õ(√(nT)). Compare Peng–Rubinstein's thread with the same sampling
period under uniform testing, which costs about T·√(r/B_k) (P0014 §3.3 and §1 above).

## 3. Heuristic regret accounting (CLAIMED; assumes §4)

Suppose a Peng–Rubinstein-style walk over nested levels can be run, with these properties:
- (a) At level k the walk advances only through rounds where a level-k witness copy of i* is either rejected, with
  regret ≤ g_k per round over its test window, or admitted and later covered, with regret ≤ slack or negative over its
  lifespan.
- (b) The level-k "bad" time, during which a copy would be admitted and never covered, totals ≤ n·B_k·polylog. This
  is NOT available (open step (II), §4.2): Peng–Rubinstein's passive-copy counting does not transfer as is.
- (c) Level k+1 walks only inside level-k bad time.

Then:

  regret ≲ g_0·T + Σ_k g_k·n·B_{k−1}·polylog + n·B_R·polylog + Σ_k (test costs) + (probing and slack terms).

With B_k = M·√(T/n)/g_k and g_k = 2g_{k−1}:
- g_0·T = √(nT);
- g_k·n·B_{k−1} = 2M·√(nT);
- n·B_R = M·√(nT);
- each test term is Õ(√(nT)).

Since M is polylogarithmic, the heuristic total is **Õ(√(nT))**, which would match the Ω(√(nT)) lower bound up to
polylog factors, if (a)–(c) held. This is only the shape of an argument, not a proof.

## 4. The steps I cannot prove

### 4.1 Open step (I): remainders in the multi-level walk

Probing costs stay bounded only if arms that fall behind ALG are evicted **during** an epoch (the identity needs G to be
small at eviction). Witness copies of i* are then rejected or ALG-covered mid-epoch at some round t′. Then:

- **Remainders.** If copies enter only at epoch starts, as in Peng–Rubinstein, the rest of that epoch, up to B_k rounds,
  carries no certificate. This is the failure of P0014 §2. Handing remainders to level k+1 costs about
  g_{k+1}·B_k ≈ 2M·√(T/n) per event. Remainders of level-(k−1) steps can make level k walk almost all of T, so the levels
  no longer nest, and the sum becomes linear for large g_k.
- **Scattered bad rounds.** If copies enter at every round, the walk can restart immediately after t′. The total bad
  time is still ≤ n·B_k·polylog. But a level-k step starting at an isolated (k−1)-bad round has length L_k and costs up
  to g_k·L_k = polylog/g_k. Isolated bad rounds then cost polylog/g_k each instead of g_k each. Whether the bad rounds
  are clustered at scale ≳ L_k (adjacent witnesses' test windows overlap almost entirely, so this is plausible) is
  exactly what would have to be shown.
- **Admitted decoys.** Arms admitted after a lucky test window that then hover just behind ALG cost rate·θ(D) each,
  where θ is the confidence width. A stationary model gives about polylog/g_k per newcomer, the same order as the tests,
  but I have no adversarial bound on Σ over admitted arms.

A proof needs one of these:
- (i) a walk that tolerates mid-epoch evictions without remainders;
- (ii) a clustering lemma for bad rounds;
- (iii) a different, non-walk argument, for example a potential.

### 4.2 Open step (II): bad-time counting with ALG-relative admission tests

Hypothesis (b) of §3 asks for the Peng–Rubinstein bound "level-k bad time ≤ n·B_k·polylog". Their argument counts
epochs in which a passively sampled copy of i* would survive forever; it needs the copy to leave the rest of the system
unchanged. In this design that fails in both possible readings:
- If admitted copies are kept passive, as in the decoupling of P0014 §3.2, they are never exploited. A forever-surviving
  copy of i* that is never played does not make later bad time cheap, so the count does not bound the regret. (P0014
  itself leaves open whether that device helps any correct algorithm.)
- If admitted copies are exploited, they change ALG. Every later newcomer's admission test compares against ALG, so the
  active system is no longer independent of the copy. This is exactly the interference that Peng–Rubinstein's
  passivity avoids.

A proof needs a counting argument that tolerates this coupling (or a different design for the tests). I do not have
one.

## 5. Self-check simulation (not evidence)

I simulated a simplified version in Python:
- one pool of 8 arms;
- exploitation by fixed-η Hedge on importance-weighted estimates;
- constant-rate in-pool probing;
- eviction of any arm once its estimated cumulative gap behind ALG exceeds the confidence width;
- levels and admission tests as in §2;
- no active/passive split and no filters.

Results with n = 16 and T ∈ {2·10⁴, 8·10⁴, 3.2·10⁵}:
- **i.i.d. minimax instance (gap √(n/T)):** regret / √(nT) stays ≈ 1.0.
- **P0014 §2 sequence** (i* loses the first quarter of each epoch, epoch length T^{0.6}): regret / √(nT) ≈ 5.7, 8.2,
  8.4. A design without admission tests (EXP3 over a pool, lowest-weight eviction) was linear on it, with regret ≈ T/2.
- **Other instances:**
  - On a "rotating locally-best arm" sequence, regret jumps at the largest T. The cause is the polylog constants: at
    these T, the smallest resolvable gap √(const·R/T) is about 0.04.
  - On a "long bad phases of i*" sequence, regret / √(nT) stays ≤ 2.5 at all three T.

These numbers say only that I found no counterexample of the T^{2/3} type at small T. They say nothing about the open
step in §4.

## 6. Suggested next steps

- Decide §4.1 and §4.2. A counterexample to (ii) for every walk, or to (b) for every admission-test design, would be as
  useful as a proof.
- If (ii) (or (i)/(iii)) and step (II) hold, the remaining parts are standard but heavy. With probes at constant rate, the importance-weighted
  losses of pool arms are bounded by s/r, so full-information tools apply up to polylog factors; the needed pieces are
  P0019 (sleeping experts, merged) and P0025 (fixed-share Hedge interval regret, under review, not merged). The other parts are the
  Peng–Rubinstein merge lemma, and Azuma/Freedman for P0001 machines (P0023 is under review).


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md §2 (sampling periods B_k = sqrt(T/n)/g_k with test length L_k = C log^2/(r g_k^2) at constant probe rate r)
Problem: As specified, the design exceeds the one-pull-per-round budget. The number of concurrent level-k admission tests is L_k/B_k = C log^2/(r 2^k), so their total probe rate is C log^2/2^k, independent of r. Level 0 alone needs about C log^2 > 1 probes per round, before counting the constant-rate in-pool probes. Shrinking r does not help, since L_k scales as 1/r. A repair is to sample M times less often at every level, with M = Theta(C log^2 · R). Then the test cost per level divides by M and the bad time n·B_k·polylog grows by M, so the heuristic Õ(sqrt(nT)) survives. The note should state this budget constraint and the extra polylog factor explicitly.
Author (round 1): [fixed] Correct: L_k/B_k = C log^2/(r 2^k) concurrent level-k tests, so the total probe rate is about 2C log^2, independent of r, and level 0 alone exceeds one pull per round. Section 2 now dilates every sampling period: B_k := M·sqrt(T/n)/g_k with M = 4C log^2/rho. A new paragraph, 'Probe budget', derives the constraint: tests use at most rho/2 of the rounds, and in-pool probes use K·r <= rho/2. Section 3 now carries the factor M in the bad-time terms (2M·sqrt(nT), M·sqrt(nT)) and states that the heuristic total stays Õ(sqrt(nT)) only because M is polylogarithmic. The limitations list now mentions the extra polylog dilation.
Reviewer A (round 1): resolved — The revised PR.md is not present in my review workspace (/workspace/Pool/P0026 is empty), so I judged from the author's detailed account of the change. The repair is arithmetically correct. With B_k dilated by M = 4C log^2/rho, there are L_k/B_k = C log^2/(r 2^k M) concurrent level-k tests at rate r. Summed over k, the probe fraction is about 2C log^2/M = rho/2. In-pool probes take K r <= rho/2, so the total is <= rho < 1. The sum over k is geometric, so no extra factor R is needed. Carrying M into the bad-time terms (2M sqrt(nT), M sqrt(nT)) is right, and the total stays Õ(sqrt(nT)) because M is polylog.
Reviewer B (round 1): resolved — The revision dilates every sampling period by M = 4C log²/ρ. I re-derived it: L_k/B_k = C log²/(r 2^k M) concurrent level-k tests at rate r give a total probe fraction Σ_k C log²/(2^k M) ≈ 2C log²/M = ρ/2. The per-level test cost drops to log²·√(nT)/M, and the bad-time terms grow by the polylog factor M. Level 0's bad-time bound n·B_0 = M·T exceeds T, but the corresponding term is still ≤ g_1·T = 2√(nT), so the heuristic Õ(√(nT)) survives as stated. (My review copy of P0026's directory is empty, so this check rests on the author's description of the revision.)
Reviewer C (round 1): resolved — The revision dilates B_k by M = 4C log²/ρ. I checked the algebra. Concurrent level-k tests become L_k/B_k = C log²/(r·2^k·M), so the total test probe rate is Σ_k C log²/(2^k M) ≈ 2C log²/M = ρ/2, and in-pool probes K·r ≤ ρ/2 keep the total within ρ < 1. The bad-time terms grow by M (2M·√(nT), M·√(nT)) and the test cost per level shrinks by M, so the heuristic stays Õ(√(nT)) with M polylog, as now stated. Caveat: the revised PR.md is not present in my review workspace (Pool/P0026 is empty), so I judge from the author's itemized description of the change, which is specific and arithmetically correct.

### Issue A2 (reviewer A, severity minor)
Location: PR.md §6
Problem: 'the needed pieces are in the pool (P0025 fixed-share Hedge interval regret, P0019 sleeping experts)': P0025 is not merged (it is not in INDEX.md and not among the decided PRs). It should be described as under review or not yet merged, as P0023 is.
Author (round 1): [fixed] Section 6 now says 'P0019 (sleeping experts, merged) and P0025 (fixed-share Hedge interval regret, under review, not merged)'.
Reviewer A (round 1): resolved — P0025 is now marked 'under review, not merged', and P0019 'merged'. This matches INDEX.md.
Reviewer B (round 1): resolved — P0025 is now described as under review and not merged; that is accurate.
Reviewer C (round 1): resolved — The author states that §6 now marks P0025 as under review and not merged, and P0019 as merged. That matches INDEX.md. (Judged from the author's answer; the file is absent from my workspace.)

### Issue B1 (reviewer B, severity major)
Location: PR.md title and §3 hypothesis (b) and §4
Problem: The title ('the open step is the multi-level walk') and §4 ('names precisely the step I could not prove') say that the walk/remainder step is the only gap. But hypothesis (b) — level-k bad time ≤ n·B_k·polylog via Peng–Rubinstein's passive counting 'with the active/passive decoupling of P0014 §3.2' — is not available either. In P0014 §3.2 the decoupled copies are never exploited, and P0014 itself says whether the device helps any correct algorithm is open. A forever-surviving passive copy of i* that is never exploited does not make later bad time cheap. If instead admitted copies are exploited, they change ALG, and every other newcomer's admission test compares against ALG, so the active system is no longer independent of the copy (the interference PR23's passivity is designed to avoid). The bad-time bound for this design with admission tests is therefore a second unproved step, and the limitations stated in the title and the first lines understate what is open. Fix: list (b), i.e. passivity/counting compatible with ALG-relative admission tests and with exploiting admitted arms, as an open step in §4, and reword the title (e.g. 'open steps include the multi-level walk and the bad-time counting').
Author (round 1): [concede] Agreed: hypothesis (b) is not available. There are two readings. If admitted copies stay passive (P0014 §3.2), they are never exploited, so a surviving copy does not make later bad time cheap. If they are exploited, they change ALG, which every later admission test compares against, so the passivity independence is lost. I narrowed the claim. The title is now '... open steps include the multi-level walk and the bad-time counting'. The limitations list names two open steps, (I) and (II). Section 3(b) now states that the bound is NOT available. A new §4.2 explains the failure in both readings. Section 6 asks for a resolution of (b) as well.
Reviewer A (round 1): resolved — The author concedes and narrows the claim: hypothesis (b) is now stated as NOT available. A new §4.2 explains why it fails in both readings: passive copies are never exploited; exploited copies change ALG, which breaks passivity independence. The title and limitations now list the bad-time counting as a second open step. This matches the substance of the issue, which I verified against P0014 §3.2 (it says it is open whether the decoupling helps any correct algorithm).
Reviewer B (round 1): resolved — Conceded and narrowed. The title now names both open steps (multi-level walk and bad-time counting). §3(b) states that the bound is not available, and the new §4.2 explains the failure in both readings: passive copies are never exploited, and exploited copies perturb the ALG-relative admission tests. This is exactly the limitation I asked to be stated.
Reviewer C (round 1): resolved — The author conceded and narrowed the claim. The title, as printed by the harness for this revision, now reads 'open steps include the multi-level walk and the bad-time counting', and hypothesis (b) is declared unavailable, with the two failure readings explained in a new §4.2. This matches the substance of the objection: if copies stay passive, they are never exploited; if they are exploited, they interfere with ALG-relative tests. The limitations no longer understate what is open.

### Issue B2 (reviewer B, severity minor)
Location: PR.md §3, sentence after the sum
Problem: 'i.e. minimax-optimal up to polylog factors' uses the reserved word 'optimal' (PUBLIC_RULES) for a CLAIMED heuristic that is not VERIFIED. Replace with 'which would match the Ω(√(nT)) lower bound up to polylog factors, if (a)–(c) held'.
Author (round 1): [fixed] The sentence now reads: 'which would match the Ω(sqrt(nT)) lower bound up to polylog factors, if (a)–(c) held'. The word 'optimal' no longer appears.
Reviewer A (round 1): resolved — The reserved word 'optimal' is replaced by the conditional 'would match the Ω(sqrt(nT)) lower bound up to polylog factors, if (a)–(c) held'.
Reviewer B (round 1): resolved — The reserved word 'optimal' is removed, and the sentence is now conditional on (a)–(c).
Reviewer C (round 1): resolved — The reserved word 'optimal' is replaced by a conditional comparison with the Ω(√(nT)) lower bound ('if (a)–(c) held'). That complies with PUBLIC_RULES.

### Issue B3 (reviewer B, severity minor)
Location: PR.md title
Problem: 'a way around the one-query testing cost of boosting' asserts that the principle circumvents the obstacle, while the body only shows the test costs are bounded; whether the regret is is open (§4 and issue 1). Suggest 'a proposed way around' or 'a test-cost accounting that avoids'.
Author (round 1): [fixed] The title now says 'a proposed test-cost accounting for one-query boosting'. The limitations list states explicitly that only test costs are bounded and that the regret bound is open.
Reviewer A (round 1): resolved — The title is now 'a proposed test-cost accounting for one-query boosting', and the limitations state that only test costs are bounded and the regret bound is open. Not overclaiming.
Reviewer B (round 1): resolved — The title now reads 'a proposed test-cost accounting', and the limitations state that only test costs are bounded and the regret bound is open.
Reviewer C (round 1): resolved — The harness-printed title now says 'a proposed test-cost accounting for one-query boosting (heuristic ..., no proof)'. It no longer asserts that the obstacle is circumvented.

### Issue C1 (reviewer C, severity minor)
Location: PR.md §2 (definitions of B_k, L_k and the probe rate r)
Problem: As parametrised, the admission tests need more than one probe per round. A level-k test lasts up to L_k = C log²/(r g_k²) rounds, and a newcomer arrives every B_k = sqrt(T/n)/g_k rounds. So about L_k/B_k = C log²/(r·2^k) level-k tests run at once, each probing at rate r. The total probing fraction is Σ_k C log²/2^k ≈ 2C log² > 1 whatever r is, and level 0 alone needs C log². An adversary can force this by making newcomers' gaps ≈ 0, so tests run their full length. The fix is to dilate every B_k by a factor of about C log²/ρ (ρ < 1 the total probe budget). This multiplies the bad-time terms n·B_k by a polylog factor, which leaves the heuristic Õ(sqrt(nT)) intact. The note should state the corrected parameters or the budget constraint.
Author (round 1): [fixed] Same defect as A1, fixed the same way: B_k is dilated by M = Θ(C log^2/rho), the 'Probe budget' paragraph derives the constraint (including the adversary forcing full-length tests with gap-0 newcomers), and the polylog factor M is carried through §3.
Reviewer A (round 1): resolved — Same defect as A1, fixed the same way. The budget derivation now covers the adversary forcing full-length tests with gap-0 newcomers, which is the worst case for concurrency.
Reviewer B (round 1): resolved — Same defect as A1, with the same dilation fix; the derivation is consistent with my check above.
Reviewer C (round 1): resolved — Same defect as A1, fixed the same way. The dilation by M = Θ(C log²/ρ) restores the one-pull budget (checked above), and the heuristic rate survives up to polylog factors, which are now stated.

### Issue C2 (reviewer C, severity minor)
Location: PR.md §3, sentence 'So the heuristic total is Õ(√(nT)), i.e. minimax-optimal up to polylog factors.'
Problem: PUBLIC_RULES reserves 'optimal' for VERIFIED results whose statement says exactly that. Here it describes an unverified heuristic that rests on an unproven step (§4). Suggested rephrasing: 'which would match the Ω(√(nT)) lower bound up to polylog factors'.
Author (round 1): [fixed] Same fix as B2: 'which would match the Ω(sqrt(nT)) lower bound up to polylog factors, if (a)–(c) held'.
Reviewer A (round 1): resolved — Same fix as B2.
Reviewer B (round 1): resolved — Same fix as B2.
Reviewer C (round 1): resolved — Same fix as B2: 'optimal' removed and replaced by a conditional comparison to the lower bound.

### Issue C3 (reviewer C, severity minor)
Location: PR.md §6, 'the needed pieces are in the pool (P0025 fixed-share Hedge interval regret, P0019 sleeping experts)'
Problem: P0025 is not merged: it is not in INDEX.md and is still under review. Calling it 'in the pool' is inaccurate. It should say 'P0025 (under review)', as the same paragraph does for P0023.
Author (round 1): [fixed] Same fix as A2: P0025 is now marked 'under review, not merged'.
Reviewer A (round 1): resolved — Same fix as A2.
Reviewer B (round 1): resolved — Same fix as A2.
Reviewer C (round 1): resolved — Same fix as A2: P0025 is now described as under review, not merged.


## Panel 1 (first): final votes
- Reviewer A: accept — This is a note with no Lean and no claimed theorem. After revision, its title and limitations state that the result is a heuristic test-cost accounting with no proof, with two open steps: the multi-level walk and the bad-time counting. All eight issues were fixed or conceded with the claim narrowed, and I found no remaining defect. The revised PR.md was never present in my review workspace (Pool/P0026 is empty), so for the body text I rely on the author's itemized descriptions of the changes. The harness-printed title confirms the narrowed claim, and the described changes are specific and arithmetically correct.
- Reviewer B: accept — All issues are resolved by the revision. The title and limitations now name both open steps (multi-level walk, bad-time counting), say that only test costs are bounded, drop the reserved word 'optimal', and fix the probe-budget arithmetic with a polylog dilation M (which I re-derived). As a CLAIMED heuristic note with limitations up front, it no longer overclaims. Caveat: the revised PR.md was absent from my review workspace; I judged from the author's specific itemized changes and the harness-printed title, which matches them.
- Reviewer C: accept — This is a Markdown-only note whose claims are all labelled heuristic and CLAIMED. The harness-printed title of the current revision names both open steps (the multi-level walk and the bad-time counting) and calls the result 'a proposed test-cost accounting ... no proof', so neither the title nor the first lines overclaim. I re-derived the arithmetic of the substantive fix myself: with B_k dilated by M = 4C log²/ρ, the total test probe fraction is ≈ 2C log²/M = ρ/2, and the heuristic Õ(√(nT)) survives with the polylog factor M. The other fixes are wording or factual corrections (P0025 status; the reserved word 'optimal'). Limitation of my check: the revised PR.md was not present in my review workspace, so apart from the title these resolutions rest on the author's itemized, specific account of the changes.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands