type: note
title: Roadmap (CLAIMED, no Lean): a simpler route to the one-free-observation rate Õ(√(nQ)) of BGWWZ Thm 9 (single-η specialists Hedge; PR23's walk plausibly has Õ(n) intervals), giving Õ(n^{1/3}T^{2/3}) single-query for all n
tags: upper-bound, roadmap, reduction, sleeping-experts
depends: P0001, P0015, P0019

This note contains no Lean. Everything is CLAIMED (pen-and-paper), not VERIFIED. **Limitation up front:** the end
result is the rate Õ(n^{1/3}T^{2/3}), which the group already counts as claimed in the literature (P0005). The note is a
**proof plan** that makes that rate reachable in Lean with fewer and simpler parts. It does not beat T^{2/3}. §4 says where
the single-query T^{2/3} barrier remains. **Attribution:** the rate Õ(√(nQ)) with polylog memory for the two-query
(one free observation) learner is already claimed by the source paper, Braverman–Garg–Wang–Woodruff–Zhou, Theorem 9 (via
MonocarpicExpert-Bandit, their §9). This note does not claim a new rate there. It proposes a different, simpler route
(single-η specialists Hedge plus the τ_max count of §1). It also rests on readings of PR23 lemmas (4.4, 4.16, 4.18, 4.19)
that nobody has checked.

## 1. Observation: PR23's boosting walk has only Õ(n) intervals, so a single learning rate suffices

In Peng–Rubinstein's optimal boosting (arXiv:2303.01673, §4.2.2), the analysis splits [T] into walk intervals
I_1, …, I_{τ_max} (their Algorithm 12). On each good interval the algorithm is compared with a covering benchmark, a chain of
at most |pool| = polylog alive active experts. PR23 use MonocarpicExpert (strongly adaptive, Squint-based, regret √|I|) for
this comparison.

**Claim.** τ_max = Õ(n). Proof from their lemmas (thread r has epochs of length B_r = T/(2^{r−1}n), r ≤ R = log(T/n)):
- At most n intervals have length ≥ B_1 = T/n, since they are disjoint.
- By their Lemma 4.18, the intervals of length < B_{r−1} have total length ≤ |H_{r−1}|·B_{r−1}. So at most 2|H_{r−1}|
  intervals have length in [B_r, B_{r−1}).
- Every interval has length ≥ B_R, the shortest epoch.
- By their Lemma 4.19, |H_r| = Õ(n) for each r.

**Consequence.** Replace MonocarpicExpert by the single-learning-rate specialists Hedge of P0019 (`Pool.P0019.sleeping_hedge_regret`).
Use one specialist per (expert, entry epoch of this lifespan, dyadic interval). It is awake while that lifespan lasts and
the round is in the interval. An expert that is evicted and re-sampled starts a NEW lifespan and so gets new specialists.
Each specialist is therefore awake on at most one contiguous segment (one lifespan ∩ one dyadic interval). At its first
awakening it has been asleep at all earlier rounds, so `Pool.P0019.sw_eq_prior` gives weight = prior. After that segment it
never wakes again, so dropping it loses nothing. Hence only awake specialists are stored: O(|pool|·log T) of them. The count
is N ≤ n·T·2T (expert × entry time × dyadic interval), so log N = O(log nT).
- Each benchmark segment splits into O(log T) dyadic pieces, each costing log N/η + (η/2)·Σ_{piece}⟨p, c²⟩, with N ≤ nT·2T.
- The pieces of all segments are disjoint in time.
- So the total regret against the benchmarks over all walk intervals is
  Õ(τ_max·polylog)/η + O(ηT) = Õ(√(nT)) for η = √(n/T) (full information).
Strong adaptivity, and hence Squint, is not needed. (This also explains why P0019's weak, single-η guarantee is the right tool:
in bandits, strongly adaptive regret is impossible [Daniely–Gonen–Shalev-Shwartz 2015], but it is not required here.)

## 2. The one-free-observation learner (two-query model, played arm's loss unused)

Each round the learner plays an arm drawn from the specialists Hedge over its whole pool. It also observes, for free, the
loss of ONE arm, drawn from its state at the start of the round:
- with probability 1/2, uniform over the alive **active** experts;
- otherwise, uniform over the alive **passive** experts (active/passive as in PR23: an expert is active iff its own
  random bits ever put it in a filter set or a size estimate).

The estimates are importance-weighted with weights ≤ 2|pool| = polylog. The played arm's loss is never used.

**Why this restores PR23's Observation 4.16 (passivity).** Fix the losses, the sampled-and-active experts, and the coins
of the active half. Then the active system is determined: the active observations, the actives' estimates, the filters,
the size estimates and the alive actives. It does not depend on whether a passive expert (i*) is present. The passive half
and the played arm never feed the active system.

**Accuracy (martingale concentration).** The observed arm depends on the state, so the importance-weighted estimates
form martingale difference sequences, not independent sums. Their increments are bounded by 2|pool| = polylog, so
Azuma–Hoeffding (bounded increments, conditionally sub-Gaussian; in Mathlib
`ProbabilityTheory.measure_sum_ge_le_of_hasCondSubgaussianMGF`) plus a union bound over the polynomially many
(expert, lifespan, interval) triples gives two-sided errors err(J) ≤ c₀·√(|J|·L) with L = polylog(nT), uniformly, w.h.p.
Freedman is not needed because the weights are bounded.

**Margins are length-dependent throughout.** For a tested expert i with lifespan D, the estimated cover test is
L̂_D(i) ≥ L̂_D(BM) − θ(|D|), with θ(m) := 1 + c₁·√(m·L), where c₁ is a constant times √(log nT).
- *Merge lemma (PR23 Lemma 4.4) still closes.* The doubling argument (sets V_r with thresholds 2^{r−1}, r ≤ log(nT)+1,
  the final telescoped slack "−1") is run entirely in TRUE losses, exactly as in PR23. Only the last step converts
  "true chain ≤ L_D(i) + 1" into the estimated test. The chain consists of at most r+1 ≤ log(nT)+2 pieces: the
  sub-intervals I_m = I(t(j_m), t(j_{m−1})) and I(t(i), t(j_{r−1})), all contained in D and disjoint. So the total
  estimation error is ≤ err_i(D) + Σ_m err_{j_m}(I_m) ≤ c₀√(|D|L) + c₀√((r+1)·Σ_m|I_m|·L) ≤ c₀(1+√(log(nT)+2))·√(|D|L)
  by Cauchy–Schwarz. So θ(|D|) with this c₁ suffices, uniformly in the length. The doubling argument itself is unchanged,
  because it never uses the margin. (An earlier version said "θ = polylog·√T, uniform". That was wrong for short
  lifespans and is replaced by this.)
- *Bad epochs.* These are defined by covers in TRUE losses with margin θ₁(|D|) := 2θ(|D|) for virtual i*'s lifespan D.
  If i* is not true-covered with margin θ₁, then L̂(i*) ≤ L(i*) + err and L̂(BM) ≥ L(BM) − err_chain. Hence
  L̂(i*) < L̂(BM) − θ₁ + θ − 1 < L̂(BM) − θ, so a passive i* sampled in a bad epoch never fails the estimated cover test, w.h.p.
- *Good walk intervals.* Each walk interval I is the (virtual) lifespan of i* from its entry until it is covered, and it
  costs θ₁(|I|) = 2 + 2c₁√(|I|L). So Σ_I θ₁(|I|) ≤ 2τ_max + 2c₁√(τ_max·Q·L) = Õ(n) + Õ(√(nQ)) = Õ(√(nQ)), using
  τ_max = Õ(n) and n ≤ Q. (A uniform margin polylog·√Q would instead give Õ(n√Q) and, after §3, only (nT)^{2/3}. The
  length dependence is essential.)
- Top-thread bad epochs cost B_R·|H_R| = Õ(n).

**Claimed result (CLAIMED, same rate as BGWWZ Thm 9, simpler route).** Free-observation regret Õ(√(nQ)) over Q ≥ n days,
polylog memory: the pool cap is made deterministic and overflow is charged to the regret; finite precision as in §5 item 5.

## 3. Blocking without B ≥ n

P0015 blocks a K-query learner that also observes its played arm, so it needs B ≥ n for distinct probe positions. A learner
as in §2 (one free observation, played arm unused) needs **one probe per block**:
- in block τ (length B), play a_τ at every round except one uniformly random round t_τ, where the queried arm j_τ is pulled;
- feed v_τ(j_τ) = ℓ_{t_τ}(j_τ).

The virtual vector v_τ(i) := ℓ_{t_τ}(i) depends only on t_τ, so it is oblivious, and E v_τ(i) is the block average. The
learner's choice of j_τ may depend on its state. Regret ≤ (T/Q)·R(Q) + Q for any B = T/Q ≥ 1. With R(Q) = Õ(√(nQ)) and
Q = T^{2/3}n^{1/3}: **Õ(n^{1/3}T^{2/3}) single-query, polylog memory, for all 1 ≤ n ≤ T** (vs n ≤ T^{1/4} via P0015).
This is a small variant of P0015 (one probe, no played-arm bit), so a Lean version should reuse P0015's
`mix_*`/`sum_indep` machinery.

## 4. Why this does not beat T^{2/3} with one query (orientation)

Blocking spends one probe round per block. A learner that learns only from E probe rounds pays at least ≈ T√(n/E) (the
label-efficient lower bound, whatever the probes), plus the cost of the probes. That cost is Θ(E) in the worst case unless
probes can be made cheap, which is the self-financing question of P0014. With unit probe cost the total is
≥ n^{1/3}T^{2/3}. Learning from exploitation pulls instead breaks the passivity of §2: the play distribution depends on
i*, and so do the actives' observations, unless they come from a state-independent channel, whose cost ρ·(channel policy −
i*) is incurred in bad epochs. That is the same obstacle as P0014 §3.3 and P0007 §5. What the plan above does show is that
the boosting layer itself (the walk plus a single-η specialists learner) is not the bottleneck.

## 5. Formalization plan (components, each a PR-sized piece)

1. PR23's Merge lemma (pool-size bound w.h.p.) for interval losses known up to the length-dependent error err(J) of §2,
   with margin θ(|D|).
2. Active/passive bad-epoch counting (|H_r| = Õ(n)) with the split observation of §2.
3. The walk and the interval count τ_max = Õ(n).
4. The specialists Hedge (P0019, merged), indexed by (expert, entry epoch, dyadic interval), plus **uniform martingale
   concentration** of the bounded-weight IW estimates: Azuma–Hoeffding through Mathlib's
   `measure_sum_ge_le_of_hasCondSubgaussianMGF` (bounded increments ⇒ conditionally sub-Gaussian), then a union bound.
   This is NOT plain Bernstein/Hoeffding for independent sums, since the estimates are adaptively generated.
5. **Finite precision (needed for a finite-state P0001 machine).** P0019's weights are real numbers, so "O(|pool|·log T)
   stored specialists" is not yet a bit bound. Store each awake specialist's cumulative estimated loss (equivalently its
   log-weight relative to its prior) as a capped integer multiple of a grid 1/poly(nT), with randomized rounding as in
   P0016 (`Pool.P0016`, capped shifted integer counts). Also store the IW estimates with O(log nT) bits each. Then show
   that the rounding changes the Hedge regret by o(√(nQ)) in expectation (randomized rounding keeps unbiasedness and
   adds bounded variance). Without this component, step 4 gives no finite-state machine.
6. The one-probe block reduction of §3 (a variant of P0015).
