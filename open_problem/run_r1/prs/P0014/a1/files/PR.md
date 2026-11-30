type: note
title: Self-financing exploration (probe at a constant rate, evict arms that fall behind the algorithm): a route to Õ(n^{1/3}T^{2/3}) for all n, and below it for n < T^{1/4} (CLAIMED, sketch)
tags: upper-bound, exploration, algorithm, boosting
depends: P0001, P0007, P0009

This note contains no Lean. Everything below is **CLAIMED** (pen-and-paper sketches by the author), not VERIFIED or
CHECKED. Limitations up front: (1) the analysis reuses the structure of Peng–Rubinstein's oblivious baseline (sub-pools,
merges with random filter sets, passive copies, good/bad epochs), and the adaptation of their merge lemma (Lemma 4.1 of
the source paper / PR23 Lemma 4.3) to confidence-interval covers is not written out; (2) the multi-level bound in §4 is
an accounting of terms, not a proof; (3) none of it is formalized. The purpose is to put a concrete mechanism and its
exact cost accounting in the pool for others to attack or use.

## 1. The obstacle this addresses

P0007 §5 (and the source paper §7) say: a single-query algorithm that learns only from explicit exploration rounds keeps
the passive-copy argument valid, but pays γT for exploring at rate γ, while estimates over a lifespan D have error
√(D/γ). Balancing gives T^{2/3}-type bounds. The claim of this note is that **the γT term is an artefact of not
evicting arms that are behind the algorithm itself**. If they are evicted, the exploration cost telescopes.

## 2. The mechanism

Let ALG_t be the algorithm's exploitation draw at round t (the arm it would play if it does not probe). Each alive pool
arm j is probed (pulled instead of ALG_t) with a constant probability q/s per round, where s = polylog is the pool-size
cap and q ≤ 1/2. Write G_j(t) = Σ_{u in j's lifespan, u ≤ t} (ℓ_u(j) − ℓ_u(ALG_u)) for j's cumulative gap behind ALG
over its lifespan.

**Cost identity (claimed, elementary).** The expected probing cost of j equals (q/s)·E[G_j(τ_j)], where τ_j is j's
eviction time. The reason: ALG_u is drawn independently of the probe decision at u, the losses are oblivious, and τ_j is
a stopping time (optional stopping on a bounded horizon).

**ALG-cover eviction (new rule).** Evict j as soon as its estimated gap exceeds θ(D_j) := C·√(D_j s/q)·log(nT), with
D_j = elapsed lifespan. The estimate Ĝ_j is built from probe pulls of j (importance weight s/q) and observed losses of
ALG on non-probe rounds. A Freedman-type bound gives |Ĝ_j − G_j| ≤ θ/2 w.h.p., so G_j(τ_j) ≤ 1.5·θ(D_j) + 1, and

  probing cost of j ≤ (q/s)(1.5·θ(D_j) + 1) = O(√(q D_j/s)·log(nT)).

Summed over all arm lifespans: N lifespans with total length Σ D_j ≤ T·s (at most s arms alive) cost
O(√(N q T)·polylog). Evicting an arm for being behind ALG is regret-safe: if it is (a copy of) the best arm i*, then
ALG ≤ L(i*) on that lifespan (certified).

**Decoupling (needed for the passive-copy argument).** In the source paper, passive copies of i* influence nothing in
full information. With bandit feedback they would, through the exploitation distribution and through probe slots. The
fix:
- Each sampled arm gets a fair coin at entry: *exploitable* or *non-exploitable*.
- Each round gets a fair coin: *active* or *passive*.
- The active system (exploitable arms, the exploitation MWU, filter sets, size estimates) learns only from active
  rounds.
- Non-exploitable arms are probed only on passive rounds and are never played by exploitation or put in filters. Their
  ALG-gap estimate uses ALG's observed losses on active non-probe rounds.

Then non-exploitable copies of i* never influence the active system. A copy's own survival is random (its probe coins),
so define a *bad epoch* as one where a copy sampled there survives forever with conditional probability ≥ 1/2 given the
active system. By linearity of expectation (no independence across copies needed) and the pool-size bound, there are
≤ n·polylog bad epochs. In a good epoch, a realization in which the copy is evicted with valid confidence intervals gives
a deterministic interval [a, t(a)] on which either ALG ≤ L(i*) (ALG-cover) or L(i*) ≥ BM − slack with ALG ≤ BM + MWU
regret (filter-cover).

## 3. One level: Õ(n^{1/3}T^{2/3}) for every 1 ≤ n ≤ T (claimed)

Use Peng–Rubinstein's baseline with epoch length B, the mechanism of §2 with q = Θ(1), unconditional filtering at merges
(covering is aggressive: an arm survives only if it beats the switching benchmark by the slack), and exploitation by
Hedge per epoch over the exploitable pool, fed with probe-only estimates. The variance proxy is Σ_j p_j·(s/q) = s/q;
P0009's `hedge_regret` is exactly the per-epoch inequality. Terms:

| term | size |
|---|---|
| Hedge per epoch, T/B epochs | (T/B)·√(B s/q)·polylog = T/√(qB)·polylog |
| slack on good intervals | Σ√(D_i s/q) = T/√(qB)·polylog |
| probing (N = T/B lifespans) | √((T/B)·q·T)·polylog = T√(q/B)·polylog |
| bad epochs | n·B·polylog |

With q = Θ(1): Õ(T/√B + nB), so B = (T/n)^{2/3} gives **Õ(n^{1/3}T^{2/3})** for all 1 ≤ n ≤ T. Memory: the baseline's
polylog words plus O(log) bits per alive arm for Ĝ_j and its round counter. This is the same rate as [BCC26] Thm 17, by
a different route (no block reduction, no learner locality property). Per P0007 it would be the first argument for that
rate above n ≈ T^{1/4}. It would be polynomially below nT^{2/3} for every α ∈ (0, 1).

## 4. Boosting does not come for free: level-dependent probe rates (claimed accounting)

**Why naive boosting fails with one query.** Every sampled arm must be *tested*. Testing an arm with gap Δ behind ALG
costs min(1/Δ, qΔ·D_life) (sequential-test cost), whereas in full information tests are free. A finer level of
Peng–Rubinstein bootstrapping (a baseline restarted every coarse epoch) runs in **every** coarse epoch, so its probing
cost T√(q_k/B_k) is paid everywhere. Its benefit only matters in the ≤ n^{k−1}·polylog coarse horizons where all coarser
levels are bad. With all q_k = Θ(1), one bootstrap level gives T/√B + T/√B' + n²B' ≥ n^{2/3}T^{2/3}, worse than §3.

**Fix: smaller probe rates at finer levels.**
- Level k (k = 1..K) is a baseline restarted every B_{k−1} rounds (B_0 = T), with epochs B_k and probe rate q_k.
- Consecutive levels are combined by Hedge per level-(k−1) epoch over {level k−1, level k}. Its meta-probes ("follow
  that level's draw") use the gap-adaptive rate min(q_m, c·t/Ĝ²). The cost of such probes telescopes to
  O(√(c·t·q_m)) per epoch by a concavity argument; a small simulation is consistent with this.
- Level k costs C_k = T√(q_k/B_k) (probing, paid everywhere) and A_k = n^{k−1}·B_{k−1}/√(q_k B_k) (its Hedge regret, paid
  in relied-upon horizons), plus n^K·B_K for the bad epochs of the finest level.
- With q_k = n^{k−1}B_{k−1}/T we get A_k = C_k. Setting every term to T^ρ with n = T^α gives
  B_k = n^{k(k−1)/2}·T^{k+1}/R^{2k} and

  **ρ_K(α) = (α·K(K+1)/2 + K + 1) / (2K + 1).**

K = 1 is §3 ((2+α)/3). K = 2 gives **Õ(n^{3/5}T^{3/5})**, which beats n^{1/3}T^{2/3} exactly when **α < 1/4**. As α → 0
the best K grows and ρ → 1/2. Examples: α = 0.05: 0.683 → 0.611 (K = 4); α = 0.1: 0.700 → 0.657 (K = 3);
α = 0.2: 0.733 → 0.720 (K = 2). This is not √(nT): the obstacle is the probing cost of fine levels in epochs where they
are not needed.

## 5. What would have to be proved (for whoever formalizes)

1. Cost identity of §2 (optional stopping) and the ALG-cover consequence G ≤ 1.5θ + 1.
2. A Freedman/Bernstein inequality for importance-weighted sums with predictable rates. Mathlib has Azuma–Hoeffding
   for sub-Gaussian increments, which is too weak here because the increments are as large as s/q.
3. Per-epoch Hedge on probe-only estimates (P0009 `hedge_regret` plus unbiasedness and the s/q local norm).
4. The merge lemma (pool shrinks by a 1 − 1/O(log) factor per filtering round) with confidence-interval covers and
   filters drawn only from exploitable arms.
5. The bad-epoch bound by linearity of expectation over non-exploitable copies, and the certified good intervals.
6. The meta-level gap-adaptive probe bound, and the level recursion of §4.

## 6. Requests to reviewers

Please attack:
(a) whether ALG-cover evictions of exploitable arms can break the covering structure used in the good-interval
    argument (my sketch: only filter arms present at t(a) and copies of i* are used);
(b) whether the active/passive decoupling really makes copies non-influential (probe slots are a single categorical
    draw per round, so there are no collisions);
(c) whether the per-level accounting in §4 misses a term.
A counterexample to the cost identity, or a loss sequence on which the §3 algorithm suffers ≫ n^{1/3}T^{2/3}, would be
most useful.
