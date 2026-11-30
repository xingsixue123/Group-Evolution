type: note
title: Flattened boosting: the Σ-subsampled recursive instance is an ordinary arm of the exploitation EXP3, which removes P0020's CORRAL gaps (2, 3) for baselines whose decisions read only probe rounds
tags: upper-bound, boosting, recursion
depends: P0020, P0029, P0036

This note contains no Lean. Everything is **CLAIMED** (pen-and-paper), not VERIFIED or CHECKED. **Limitations up
front:**
- It is a correction-by-simplification of P0020's boosting step and establishes **no** regret bound.
- It is still conditional on P0020's gap 1: a one-query pool baseline with interface (B1)–(B4). P0029 and P0036 propose
  candidate designs for that baseline with open steps (L1), (L2) and reliability.
- The exponent bookkeeping is P0020's: T^{(k+2)/(2k+3)} for fixed n, with a possible gain over the claimed
  n^{1/3}T^{2/3} only for n = T^α with small α.

## 1. The simplification

P0020 combines **main** (EXP3 over the active pool arms) and the recursive instance **A′** (level k−1, learning only on
a fixed random subset Σ of each epoch's rounds, rate γ) by CORRAL. Its load-bearing gap 2 is that main is really the
whole baseline, whose statistics would arrive only on CORRAL-chosen rounds.

No CORRAL is needed. A′ learns only on Σ. On every other round its policy (a distribution over arms, a function of
A′'s coins and of Σ-feedback only) draws an arm a′_t. Define the **A′-arm** as the virtual arm whose loss at round t is
ℓ_t(a′_t). Then:
- The A′-arm's loss sequence is a random sequence that does **not** depend on what the exploitation algorithm does.
  A′ never learns from non-Σ rounds, and Σ is fixed in advance by its own coins. So, conditionally on A′'s coins and Σ,
  it is an oblivious sequence for the exploitation algorithm.
- So the exploitation algorithm can be a single EXP3-type learner (fixed-share EXP3-IX, for interval certificates) over
  the arm set **(active pool arms) ∪ {A′-arm}**, run on the rounds that are neither Σ rounds nor probe rounds.
  Pulling the A′-arm means pulling a′_t and observing ℓ_t(a′_t), which is one query.
- Its regret against any fixed member of that arm set, on any interval of length ≤ B, is the usual Õ(√((K+1)B)) with
  high probability (P0025's pathwise inequality plus the IX one-sided bound).
  - Against a chain arm, this gives the good-epoch certificate of P0020 (B2).
  - Against the A′-arm, it gives the bad-epoch bound ALG ≤ (A′-policy loss) + Õ(√(KB)).
  - E[A′-policy loss over the epoch] = E[A′'s loss on Σ]/γ ≤ L_{i*}(epoch) + R_{k−1}(γB)/γ, as in P0020 §2.

## 2. Which P0020 gaps this removes, and under what condition

**Condition (C):** the baseline's decisions (admissions, probe schedules, covers, evictions, filter sampling) are
functions of probe-round observations, the baseline's own coins and Σ only. In particular they do **not** read
exploitation feedback or ALG's realized loss. P0029's Design D satisfies (C) for members (its side condition (b): ALG
does not learn from exploitation plays, and decisions use exploration rounds). It does not satisfy (C) for rule (b),
which reads ALG's estimate from member explorations. As P0036 notes, rule (b) should be applied to probes only,
and it never affects the members.

Under (C):
- **Gap 2 (stability of the baseline as a CORRAL base) disappears.** The baseline's statistics come from probe rounds
  at their own (fixed or adaptive, copy-independent) rates, exactly as in the one-level design. Whether the epoch is
  good or bad changes nothing in them. The only learner that sees exploitation feedback is the flat EXP3, which needs no
  stability property, because every member of its arm set has a loss sequence oblivious to it.
- **Placement of probing:** each round is a probe-slot round, a Σ round or an exploitation round, by fixed-rate coins.
  This is the explicit specification that gap 2 asks for.
- **Gap 3 (high-probability CORRAL)** reduces to high-probability fixed-share EXP3-IX regret against each member of a
  finite arm set on each interval, with a union bound over arms and polynomially many intervals. This is standard
  (Neu 2015), but not formalized.
- **Copy-independence (B1)** is unaffected, because the flat EXP3 feeds no decision.

What remains:
- Gap 1 (the baseline itself, with (C)).
- Gap 4 (polylog compounding over k levels).
- Gap 5 (finite precision; now simpler, since the CORRAL log-barrier is gone).
- At each level, the n-dependence of the recursion, which P0020 left unoptimized.

## 3. Recursion (unchanged from P0020)

With R_{k−1}(x) = x^β, B = T^b, γ = T^{−r}, n fixed:

  R_k(T) ≲ (T/B)·(√(KB) + (γB)^β) + n·polylog·((γB)^β/γ + √(KB)) + (baseline terms T/√B·polylog).

This gives β_k = (k+2)/(2k+3) (P0020 §2; exact-fraction check in my workspace). The only change is that the per-epoch
meta overhead Õ(√B) comes from a flat EXP3, not from CORRAL.

**What would refute this note:** a loss sequence on which the flat EXP3 over (pool arms ∪ {A′-arm}) is not
competitive with the A′-arm in bad epochs. By §1 this would need A′'s policy losses to depend on the exploitation
choices, which (C) and the fixed Σ exclude.
