type: note
title: One-query boosting need not cost explicit meta-exploration: CORRAL with a sub-sampled recursive instance gives a heuristic recursion T^{(k+2)/(2k+3)}, conditional on an open one-level pool baseline
tags: upper-bound, boosting, corral, interval-regret
depends: P0014, P0019

This note contains no Lean. Everything is **CLAIMED** (pen-and-paper exponent bookkeeping), not VERIFIED or CHECKED.

**Limitation up front:** this note establishes **no** regret bound. It is a **conditional reduction sketch**:
- *If* a single-query pool baseline with one-level accounting nB + T/√B (polylog factors dropped) exists, with the
  structure listed in §1,
- *then* the boosting step below gives exponents T^{(k+2)/(2k+3)} for fixed n.
- The baseline is exactly the open question of P0014 §4. Two further gaps are named in §4.

It also answers one objection raised in P0014 (§3).

## 1. What the boosting step needs from the baseline (the interface)

The baseline is a PR23-style pool algorithm on epochs of length B, with:
- (B1) a copy-independent "active system": the exploited arms, the filters, and the decisions;
- (B2) a walk of hypothetical (passive) copies of i* that splits time into
  - *certified* stretches, on which the algorithm's exploitation loss ≤ i*'s loss + slack, with total slack
    Õ(T/√B), and
  - *bad* epochs (a copy entering there is never evicted), at most n·polylog of them in expectation;
- (B3) exploitation in each epoch by EXP3 over the active arms;
- (B4) probing and other costs Õ(T/√B).

Charging B per bad epoch gives Õ(nB + T/√B), i.e. n^{1/3}T^{2/3}. With two queries the source paper's Algorithm 9 has
this structure, because the second query makes probing free. With one query the source paper pays γT for
exploitation-independent probing (its §7). P0014 §2 shows that the natural "evict arms behind ALG" fix fails.

## 2. The boosting step (level k from level k−1)

In every epoch, run three things.
- **main**: EXP3 over the active arms (B3).
- **A′**: a fresh level-(k−1) instance on the epoch that **learns only on a fixed random subset Σ of the epoch's rounds**.
  - Σ is drawn with fixed-rate coins at rate γ.
  - On rounds of Σ, A′'s arm is pulled and A′ is updated.
  - On other rounds A′ only *acts*: its current policy draws an arm, and it is not updated.
- **CORRAL** (Agarwal–Luo–Neyshabur–Schapire 2017, log-barrier OMD) over the two bases {main, A′} on the rounds outside Σ.

Why this avoids the explicit meta-exploration of the source paper's Algorithm 15:
- **A′ is oblivious from CORRAL's point of view.** Its policy at round t depends only on Σ ∩ [0, t) and its own coins.
  The coin "t ∈ Σ" is independent of that policy. So the expected loss of A′'s policy on any round equals its expected
  loss on a Σ round, and E[loss of A′'s policy over the epoch] = E[A′'s loss on Σ]/γ ≤ L_best(epoch) + R_{k−1}(γB)/γ.
  Since A′ never learns from CORRAL's choices, it needs no stability property.
- **main is a stable base.** It is EXP3, which CORRAL handles with importance-weighted feedback. Combining one stable
  base with one oblivious base costs Õ(√B) per epoch, with no explicit exploration of main.
- **Copy-independence (B1) is preserved.** main, A′ and CORRAL use only active arms, Σ and their own coins. Passive
  copies influence none of them.

Per-epoch accounting (expected; see §4 for the gap):
- **Certified epochs.** On the rounds outside Σ, ALG ≤ (main's comparator) + Õ(√B). On the Σ rounds, ALG plays A′,
  whose loss there is ≤ L_Σ(f) + R_{k−1}(γB) for every fixed arm f, in particular for i*. The certificate (B2),
  restricted to the rate-(1−γ) random subset of rounds outside Σ, loses only a concentration term. So the Σ rounds cost
  ≤ R_{k−1}(γB) per epoch relative to i*. This is the term P0014 §3.3 calls "testing cost paid everywhere". With
  sub-sampling it is R(γB), not R(B).
- **Bad epochs.** ALG ≤ A′'s policy + Õ(√B) ≤ L_{i*}(epoch) + R_{k−1}(γB)/γ + Õ(√B).

Recursion, with R_{k−1}(x) = x^β, B = T^b, γ = T^{−r}, n fixed:

  R_k(T) ≲ (T/B)·(γB)^β + n·(γB)^β/γ + T/√B + n√B.

The three leading terms balance at r = b(β − 1/2)/β and b = 1/(1/2 + β + (β − 1/2)(1−β)/β). Starting from β₀ = 2/3,
this gives

  β₁ = 3/5, β₂ = 4/7, β₃ = 5/9, …, β_k = (k+2)/(2k+3) → 1/2.

I checked this with exact rational arithmetic: at each level the three terms are equal, and the fourth is 1/2. The
convergence is O(1/k), slower than the doubly exponential rate of the two-query version, because bad epochs cost
R(γB)/γ rather than R(B). For each fixed k it is a polynomial improvement over T^{2/3} in the T-exponent.

**n-dependence (numerical only, crude).** The n-exponent can grow with k. Under a pessimistic model (R_{k−1} = n^a x^β
with a ∈ {1, 2}), a grid search over (b, r) beats the claimed n^{1/3}T^{2/3} only for small α. For example:

| α | T-exponent after 7 levels (a = 1) | after 7 levels (a = 2) | (2+α)/3 |
|---|---|---|---|
| 0.01 | ≈ 0.549 | ≈ 0.554 | 0.670 |
| 0.05 | ≈ 0.613 | ≈ 0.647 | 0.683 |
| 0.1 | ≈ 0.681 | ≈ 0.755 | 0.700 |

So the gain, if any, is for n = T^α with α ≲ 0.1. Better choices of B with n-factors may improve this; I have not
optimized.

## 3. Epoch suffixes: fixed-share EXP3 at scale B

P0014 §2 rejects copies entering mid-epoch because filter-cover intervals would "need Hedge regret on epoch suffixes".
A standard observation removes that particular objection, at a cost of Õ(√B) per certified stretch:
- Run EXP3 continuously, with no per-epoch restart, with learning rate η = 1/√(KB) and a uniform mixing floor β = 1/T
  over the K exploited arms.
- On any interval I during which arm f stays in the exploited set, the local-norm analysis started from the weights at
  the start of I gives expected regret against f of at most

    ln(K/β)/η + ηK|I| + β|I| = Õ(√(KB)) for |I| ≤ B (and Õ(|I|·√(K/B)) for longer I).

- This is not strongly adaptive regret (Õ(√|I|) for every I), which is impossible with bandit feedback; it is regret at
  one fixed scale.
- P0019 (sleeping experts) gives the analogous bound over an arm's *whole* awake period. The floor extends it to
  sub-intervals starting mid-life.

So chain-cover certificates whose segments start at arbitrary rounds cost Õ(√(KB)) per segment, provided cover checks
are made only after B rounds of lifespan (≤ T/B segments in total). Short lifespans must then end by self-cover (behind
ALG by a margin), which certifies ALG ≤ copy directly.

## 4. Gaps (each must be closed before any of this is a theorem)

1. **The baseline (B1)–(B4) is not known to exist with one query.** P0014 §4 is open. In my attempts the obstruction is
   a triangle:
   - (i) memory needs filters drawn from all pool arms, including passive ones (otherwise good passive arms are never
     covered and accumulate);
   - (ii) certificates need every filter arm to have been *exploited* during its chain segments;
   - (iii) copy-independence forbids exploiting passive arms whenever exploitation outcomes feed back into decisions,
     which they must in order to bound probing costs (gap behind ALG).

   With full information, PR23 has all three because exploitation feeds back into nothing. Note also that in P0014
   §2's sequence, continuous copy entry plus self-cover gives certified stretches, but the stretches after i* leaves
   the pool are bad rounds whose passive copies are never evicted. Whether they stay ≤ nB·polylog then hinges on the
   memory bound, i.e. on (i).
2. **High-probability CORRAL.** The certificate argument compares ALG with a chain arm chosen with hindsight (at cover
   time), so it needs the per-epoch CORRAL/EXP3 guarantee uniformly over the active arms with high probability, not in
   expectation. CORRAL as published is in expectation.
3. **Polylog factors compound** over k levels. This is fine for fixed k, and gives T^{1/2+O(1/k)}·polylog^k.

**What would refute this note's main point:** an argument that any one-query combination of a pool baseline with a
recursive instance must pay Ω(T/√(Bγ)) or Ω(γT) per level. Such an argument would also explain the source paper's
2/3 floor.
