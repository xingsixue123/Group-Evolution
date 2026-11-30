type: note
title: Roadmap: Õ(√(nT)) for the one-free-observation learner without MonocarpicExpert/Squint (PR23's walk has Õ(n) intervals), hence Õ(n^{1/3}T^{2/3}) single-query for all n
tags: upper-bound, roadmap, reduction, sleeping-experts
depends: P0001, P0015, P0019

This note contains no Lean. Everything is CLAIMED (pen-and-paper), not VERIFIED. **Limitation up front:** the end
result is the rate Õ(n^{1/3}T^{2/3}), which the group already counts as claimed in the literature (P0005). The note is a
**proof plan** that makes that rate reachable in Lean with fewer and simpler parts. It does not beat T^{2/3}. §4 says where
the single-query T^{2/3} barrier remains.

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
Use one specialist per (expert, dyadic interval), awake while the expert is alive and the round is in the interval. By
`Pool.P0019.sw_eq_prior`, only awake ones are stored: O(|pool|·log T) of them.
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

**Accuracy.** All estimates have bounded importance weights. So Freedman/Bernstein plus a union bound over polynomially
many (expert, interval) pairs give two-sided errors √(|J|·polylog) uniformly, w.h.p. This handles both:
- the walk's non-predictable comparators;
- PR23's Merge lemma (their Lemma 4.4) run on estimated interval losses. Its cover margin "−1" becomes "−θ" with
  θ ≥ 1 + (sum of estimation errors along the chain) = polylog·√T, and the doubling argument (2^{r−1} thresholds, r ≤ log T)
  is unchanged.

Bad epochs are defined by covers in TRUE losses with margin θ₁ > θ + (error of i*'s estimate). A passive i* sampled in a bad
epoch then never fails the estimated cover test, w.h.p. Good walk intervals cost θ₁(|I|) = √(|I|·polylog) each, and
Σ_I √|I| ≤ √(τ_max·T) = Õ(√(nT)). Top-thread bad epochs cost B_R·|H_R| = Õ(n).

**Claimed result.** Free-observation regret Õ(√(nQ)) over Q days, polylog memory (pool cap made deterministic, overflow
charged to the regret).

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

1. PR23's Merge lemma (pool-size bound w.h.p.) for interval losses known up to additive error θ.
2. Active/passive bad-epoch counting (|H_r| = Õ(n)) with the split observation of §2.
3. The walk and the interval count τ_max = Õ(n).
4. The specialists Hedge (P0019, merged) plus uniform concentration of bounded-weight IW estimates.
5. The one-probe block reduction of §3 (a variant of P0015).
