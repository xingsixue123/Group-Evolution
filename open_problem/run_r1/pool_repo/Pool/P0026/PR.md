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
