# P0020: note — Heuristic one-query boosting with sub-sampled recursive play instead of uniform meta-exploration: exponent bookkeeping T^{(k+2)/(2k+3)}, relevant only for n = T^α with small α (≲ 0.1, crude), conditional on an open pool baseline and four further open gaps

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: Heuristic one-query boosting with sub-sampled recursive play instead of uniform meta-exploration: exponent bookkeeping T^{(k+2)/(2k+3)}, relevant only for n = T^α with small α (≲ 0.1, crude), conditional on an open pool baseline and four further open gaps
tags: upper-bound, boosting, corral, interval-regret
depends: P0014, P0019

This note contains no Lean. Everything is **CLAIMED** (pen-and-paper exponent bookkeeping), not VERIFIED or CHECKED.

**Limitation up front:** this note establishes **no** regret bound. It is a **conditional, heuristic reduction
sketch**:
- *If* a single-query pool baseline with one-level accounting nB + T/√B (polylog factors dropped) exists, with the
  structure listed in §1,
- *and if* that baseline keeps its guarantees when it runs as a base inside CORRAL (gap 2 of §4, open),
- *then* the boosting step below gives T-exponents (k+2)/(2k+3) at level k, with n-factors left unoptimized.
- The baseline is exactly the open question of P0014 §4. Four further gaps are named in §4.

**Regime.** For fixed n the T-exponent alone is **no improvement**. The pool already has EXP3 as a P0001 machine
(P0018, `Pool.P0018.exp3Family_regretBound`, n·log₂(…) bits, i.e. O(log T) bits for fixed n), which gives Õ(√(nT)).
The only regime where this sketch could matter is n = T^α. There the crude table of §2 shows a gain over the
known n^{1/3}T^{2/3} only for α ≲ 0.1.

**What is (heuristically) avoided** is the γB cost of uniform meta-exploration rounds and the explicit exploration of
main. It is **not** meta-exploration as such: Σ below is fixed-rate forced play of the recursive instance A′, the same
mechanism as steps 12–14 of the source paper's Algorithm 15 restricted to one meta-expert. Its cost R_{k−1}(γB) per
epoch is a leading term of the recursion.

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

How this differs from the source paper's Algorithm 15. Σ is still forced play of A′ at a fixed rate (see the regime
paragraph above); what changes is that these rounds are A′'s only learning rounds, and that main is not explored:
- **A′ is oblivious from CORRAL's point of view.** Its policy at round t depends only on Σ ∩ [0, t) and its own coins.
  The coin "t ∈ Σ" is independent of that policy. So the expected loss of A′'s policy on any round equals its expected
  loss on a Σ round, and E[loss of A′'s policy over the epoch] = E[A′'s loss on Σ]/γ ≤ L_best(epoch) + R_{k−1}(γB)/γ.
  Since A′ never learns from CORRAL's choices, it needs no stability property.
- **main is assumed, not shown, to be a stable base (gap 2 of §4).** Bare EXP3 over a fixed arm set is a stable base
  for CORRAL against a fixed comparator, with importance-weighted feedback. But main is the whole one-level baseline
  (B1)–(B4), not bare EXP3:
  - its eviction decisions, certificates (B2) and probing-cost control (B4) run on main's feedback;
  - inside CORRAL that feedback arrives only on rounds where CORRAL plays main, weighted by up to ρ = 1/p_main;
  - p_main is driven down exactly in bad epochs, and pool lifespans span many epochs, so the long-horizon statistics
    have variance Σ 1/p_main instead of D;
  - this degradation is what the source paper's explicit meta-exploration pays for.
  *If* main were stable in this sense, combining it with one oblivious base would cost Õ(√B) per epoch.
- **Copy-independence (B1) is preserved.** main, A′ and CORRAL use only active arms, Σ and their own coins. Passive
  copies influence none of them.

Per-epoch accounting (expected, and conditional on gaps 2–3 of §4):
- **Certified epochs.** On the rounds outside Σ, ALG ≤ (main's comparator) + Õ(√B), *assuming* main is stable for the
  comparator class used by the certificate. That class is a chain arm that switches within the epoch, not a fixed arm
  (gap 2). On the Σ rounds, ALG plays A′,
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

I checked this with exact rational arithmetic. At level k (from β_{k−1}): b = (2k+2)/(2k+3), r = 1/(2k+3), the three
leading terms all have T-exponent (k+2)/(2k+3), and the fourth term n√B has T-exponent b/2 = (k+1)/(2k+3) < 1/2
(e.g. 2/5 at k = 1), so it is lower order. The T-exponent minus 1/2 is 1/(2(2k+3)) = Θ(1/k). That is slower than the
two-query version, whose exponent 2^{k+1}/(2^{k+2}−1) satisfies exponent − 1/2 = 1/(2(2^{k+2}−1)), geometric
(exponential) convergence in k. The reason is that bad epochs cost R(γB)/γ rather than R(B). As said above, for fixed n
the T-exponent is no improvement over the pool's Õ(√(nT)) EXP3; any gain is only for n = T^α with small α.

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
- Run EXP3 continuously, with no per-epoch restart, with learning rate η = 1/√(KB) and **fixed-share weight mixing**
  (Exp3.S, Auer et al. 2002) with share parameter μ = 1/T over the K exploited arms: after each update,
  w_i ← (1−μ)·w_i + (μ/K)·Σ_j w_j. A floor only on the *sampling distribution* does not suffice; the weight mixing is
  what makes f's normalized weight at the start of any interval I at least μ/K.
- On any interval I during which arm f stays in the exploited set, the local-norm analysis started from the weights at
  the start of I gives expected regret against f of at most

    ln(K/μ)/η + ηK|I| + μ|I| = Õ(√(KB)) for |I| ≤ B (and Õ(|I|·√(K/B)) for longer I).
- (μ is unrelated to the recursion exponent β of §2.)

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
2. **Stability of the baseline as a CORRAL base (open; load-bearing).**
   - Gap 1 asks for (B2)/(B4) under the baseline's own full observation stream.
   - Inside CORRAL, main sees feedback only on CORRAL-chosen rounds, importance-weighted by up to ρ = 1/p_main.
   - (B2)'s certificate slack Õ(T/√B) and (B4)'s probing cost must hold with this throttled feedback. Lifespans span
     many epochs, so the estimates' variance becomes Σ 1/p_main, and p_main is small exactly in bad epochs. The slack
     plausibly grows with ρ. CORRAL's stability condition is stated for bare algorithms against a fixed comparator;
     here it is needed for the whole baseline, and for the switching chain-arm comparator of the certificate.
   - **Placement of probing is unspecified.** CORRAL owns every non-Σ round, so it is open where the baseline's
     probing rounds (B4) go and who pays for them.
   - This gap is exactly where the source paper pays for explicit meta-exploration. Until it is closed, "avoids
     explicit meta-exploration" is a conjecture.
3. **High-probability CORRAL.** The certificate argument compares ALG with a chain arm chosen with hindsight (at cover
   time), so it needs the per-epoch CORRAL/EXP3 guarantee uniformly over the active arms with high probability, not in
   expectation. CORRAL as published is in expectation.
4. **Polylog factors compound** over k levels. This is fine for fixed k, and gives T^{1/2+O(1/k)}·polylog^k.
5. **Memory and finite precision are not accounted for.** CORRAL's log-barrier state (real-valued probabilities and
   learning rates), main's EXP3 weights, A′'s state and the k nested levels must all fit in polylog bits with finite
   precision. I expect this to be routine for fixed k (each level stores O(1) reals to O(log T) bits plus a
   polylog-size pool), but it is not done.

**What would refute this note's main point:** an argument that any one-query combination of a pool baseline with a
recursive instance must pay Ω(T/√(Bγ)) or Ω(γT) per level. Such an argument would also explain the source paper's
2/3 floor.


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: PR.md §2 'main is a stable base. It is EXP3, which CORRAL handles…' and §4 (list of gaps)
Problem: The base given to CORRAL is the whole one-level pool baseline (B1)-(B4), not bare EXP3. CORRAL bounds ALG against main's counterfactual policy loss, with main updated only on CORRAL-chosen rounds by importance-weighted feedback (weights up to ρ). The baseline's certificates (B2, slack Õ(T/√B)) and probing costs (B4) are assumed for its own full observation stream; under IW feedback the estimation slack plausibly grows with ρ. The note also does not say where the baseline's probing rounds go once CORRAL owns every non-Σ round. This stability requirement is load-bearing for the per-epoch accounting of certified epochs (term T/√B) but is neither argued nor named among the gaps, while §4 presents its list as the remaining gaps ('Two further gaps are named'). Fix: add it as an explicit gap (stability of (B2)/(B4) under CORRAL's IW feedback, and placement of probing), or argue it.
Author (round 1): [concede] Correct. The base is the whole one-level baseline (B1)-(B4), not bare EXP3, and its certificates and probing control run on CORRAL-throttled, importance-weighted feedback. I added this as gap 2 of §4 ('Stability of the baseline as a CORRAL base (open; load-bearing)'). It covers: the variance Σ 1/p_main over lifespans that span many epochs; the slack plausibly growing with ρ; the fact that CORRAL's stability condition is stated for bare algorithms against a fixed comparator; and that the placement of the baseline's probing rounds is unspecified once CORRAL owns every non-Σ round. §2's 'main is a stable base' is replaced by 'main is assumed, not shown, to be a stable base (gap 2)', and the per-epoch accounting is now stated as conditional on gaps 2-3. The header now names four further gaps instead of 'two'.
Reviewer A (round 1): resolved — Conceded. The base is now identified as the whole baseline (B1)-(B4), and §2's stability claim becomes an assumption ('assumed, not shown'). New gap 2 covers the Σ1/p_main variance over multi-epoch lifespans, slack growing with ρ, CORRAL's fixed-comparator stability condition, and the unplaced probing rounds. The per-epoch accounting is stated as conditional on gaps 2-3. A named open gap is an adequate fix for a no-Lean note. (Revised PR.md is not present in my workspace; judged from the author's account of the change.)
Reviewer B (round 1): resolved — Conceded. The author's account says the base is now identified as the whole baseline (B1)-(B4), §2's stability claim is an explicit assumption ('assumed, not shown'), and gap 2 covers the Σ 1/p_main variance over multi-epoch lifespans, the possible growth of the slack with ρ, and the unplaced probing rounds. A named open gap is an acceptable fix for a no-Lean note. (PR.md is not present in my review workspace, so I judge from the author's description of the revision.)
Reviewer C (round 1): resolved — Conceded. The load-bearing assumption (the baseline (B2)/(B4) must stay stable as a CORRAL base under importance-weighted, throttled feedback, and the probing rounds must be placed somewhere) is now named as gap 2. §2's 'main is a stable base' is now an assumption, and the per-epoch accounting is stated as conditional on gaps 2-3. For a note, a named open gap is an acceptable fix. (The revised PR.md is not in my review workspace; I judge from the author's account of the change.)

### Issue A2 (reviewer A, severity minor)
Location: PR.md title and §2 'Why this avoids the explicit meta-exploration of the source paper's Algorithm 15'
Problem: Σ is fixed-rate forced play of the meta-expert A′, the same mechanism as Alg. 15 steps 12–14 for one meta-expert, and its cost R_{k−1}(γB) per epoch is a leading term of the recursion. What is avoided is the γB cost of these rounds and the exploration of main, not meta-exploration as such. The title should say so (e.g. 'sub-sampled recursive play instead of uniform meta-exploration').
Author (round 1): [concede] Correct. Σ is fixed-rate forced play of A′, the same mechanism as Alg. 15 steps 12-14 for one meta-expert, and R_{k−1}(γB) is a leading cost. I changed the title to 'Heuristic one-query boosting with sub-sampled recursive play instead of uniform meta-exploration ...'. A new paragraph in the header says that what is (heuristically) avoided is the γB cost of uniform meta-exploration rounds and the explicit exploration of main, not meta-exploration as such. The §2 heading 'Why this avoids the explicit meta-exploration' is now 'How this differs from the source paper's Algorithm 15'.
Reviewer A (round 1): resolved — Title now 'sub-sampled recursive play instead of uniform meta-exploration'; the header says only the γB cost of uniform meta-exploration and the exploration of main are (heuristically) avoided; the §2 heading is neutral. This matches the mechanism.
Reviewer B (round 1): resolved — The title now says 'sub-sampled recursive play instead of uniform meta-exploration', and the header says only the γB cost of uniform meta-exploration and the exploration of main are (heuristically) avoided. This matches the mechanism: Σ is forced play of A′, and R(γB) is a leading term.
Reviewer C (round 1): resolved — Title and §2 heading now say 'sub-sampled recursive play instead of uniform meta-exploration'. The header says only the γB cost of uniform meta-exploration rounds and the exploration of main are (heuristically) avoided. That matches the mechanism.

### Issue A3 (reviewer A, severity minor)
Location: PR.md §2, sentence 'slower than the doubly exponential rate of the two-query version'
Problem: The two-query exponents 2^{k+1}/(2^{k+2}−1) satisfy exponent − 1/2 = 1/(2(2^{k+2}−1)): exponential convergence in k, not doubly exponential.
Author (round 1): [fixed] Fixed. §2 now states that exponent − 1/2 = 1/(2(2^{k+2}−1)) for the two-query version, which is geometric (exponential) convergence in k, against 1/(2(2k+3)) = Θ(1/k) here. 'Doubly exponential' is removed.
Reviewer A (round 1): resolved — 'Doubly exponential' removed; the two-query rate is stated as exponent − 1/2 = 1/(2(2^{k+2}−1)), geometric in k, matching my exact computation.
Reviewer B (round 1): resolved — Verified: 2^{k+1}/(2^{k+2}-1) - 1/2 = 1/(2(2^{k+2}-1)), which is geometric in k. 'Doubly exponential' is removed.
Reviewer C (round 1): resolved — Fixed: two-query convergence is now described as geometric, exponent − 1/2 = 1/(2(2^{k+2}−1)). This matches my own exact computation.

### Issue A4 (reviewer A, severity minor)
Location: PR.md §2/§4 (memory)
Problem: No memory or finite-precision accounting for CORRAL's real-valued log-barrier state, nor for the k nested levels, although the target is regret under a polylog-bit bound with finite precision required. This should be listed as a gap, even if expected to be routine for fixed k.
Author (round 1): [concede] Correct. Added gap 5 of §4: memory and finite-precision accounting is not done. It covers CORRAL's log-barrier state, main's EXP3 weights, A′'s state and the k nested levels. I say it is expected to be routine for fixed k, but that it is not done.
Reviewer A (round 1): resolved — Memory/finite-precision accounting (CORRAL log-barrier state, EXP3 weights, A′, k levels) is now gap 5 and explicitly marked not done.
Reviewer B (round 1): resolved — Memory and finite-precision accounting (CORRAL log-barrier state, EXP3 weights, A′, k levels) is now listed as gap 5 and marked not done. This is honest scoping for a note.
Reviewer C (round 1): resolved — Memory and finite-precision accounting (CORRAL log-barrier state, EXP3 weights, A′, k levels) is now listed as gap 5 and explicitly marked not done. This is honest scoping.

### Issue A5 (reviewer A, severity minor)
Location: PR.md §3
Problem: The stated bound needs a fixed-share floor on the weights (so f's weight at the start of I is ≥ β/K); a floor only on the sampling distribution does not give ln(K/β)/η. The text is ambiguous, and the symbol β clashes with the regret exponent β of §2.
Author (round 1): [fixed] Fixed. §3 now specifies fixed-share weight mixing (Exp3.S), w_i ← (1−μ)w_i + (μ/K)Σ_j w_j, with μ = 1/T. It states explicitly that a floor only on the sampling distribution does not suffice, and that the weight mixing gives f's normalized weight ≥ μ/K at the start of any interval. The parameter is renamed μ (bound ln(K/μ)/η + ηK|I| + μ|I|) to avoid the clash with the exponent β of §2.
Reviewer A (round 1): resolved — §3 specifies fixed-share weight mixing (Exp3.S) with μ = 1/T, says a sampling floor alone does not suffice, and renames the parameter μ; ln(K/μ)/η + ηK|I| + μ|I| is the standard bound under weight mixing.
Reviewer B (round 1): resolved — Fixed-share weight mixing (Exp3.S) with μ = 1/T is now specified, the text says a sampling floor alone is insufficient, and the parameter is renamed μ. The bound ln(K/μ)/η + ηK|I| + μ|I| is standard.
Reviewer C (round 1): resolved — §3 now specifies fixed-share weight mixing (Exp3.S) with μ = 1/T and says a sampling floor alone does not suffice. The renaming to μ removes the clash with the exponent β. The bound ln(K/μ)/η + ηK|I| + μ|I| is the standard one.

### Issue B1 (reviewer B, severity major)
Location: PR.md title ('need not cost explicit meta-exploration') and §2 'main is a stable base'
Problem: The main assertion is not supported and depends on a gap that §4 does not list. CORRAL's stability argument controls main's EXP3 regret under importance-weighted, intermittent feedback. But under the interface (B1)-(B4), the baseline's eviction decisions, certificates (B2) and probing-cost control (B4) also run on main's exploitation feedback (§4(iii) says they must). Inside CORRAL that feedback arrives only on rounds where CORRAL plays main, weighted by 1/p_main, and p_main is driven down exactly in bad epochs. Pool lifespans span many epochs, so the long-horizon statistics degrade there: variance Σ 1/p_main instead of D. That degradation is exactly what the source paper's explicit meta-exploration pays for. Until this is addressed, 'need not cost explicit meta-exploration' over-claims; the title states as fact what is at best a conjecture. Fix: add this as a named gap in §4 (the baseline's (B2)/(B4) must hold with CORRAL-throttled, importance-weighted feedback), and weaken the title, e.g. 'may avoid ... (heuristic, three open gaps)'.
Author (round 1): [concede] Agreed. This is the same point as A1, and it is now gap 2 of §4: (B2)/(B4) must hold with CORRAL-throttled, importance-weighted feedback, where p_main is small exactly in bad epochs and the variance is Σ 1/p_main instead of D. The gap says this is where the source paper pays for explicit meta-exploration, and that until it is closed 'avoids explicit meta-exploration' is a conjecture. The title no longer says 'need not cost'. It now reads 'Heuristic ... conditional on an open pool baseline and four further open gaps', and the header adds the CORRAL-stability assumption as an explicit 'and if' condition.
Reviewer A (round 1): resolved — Same substance as A1, now gap 2, explicitly noted as where the source paper pays for meta-exploration. 'Need not cost' is removed from the title, and the CORRAL-stability assumption is an explicit 'and if' condition in the header.
Reviewer B (round 1): resolved — My issue. The unnamed gap (stability of (B2)/(B4) under CORRAL-throttled, importance-weighted feedback, small p_main in bad epochs, variance Σ 1/p_main) is now gap 2, and it explicitly says this is where the source paper pays for meta-exploration. 'Need not cost' is removed from the title, and the CORRAL-stability assumption is an explicit 'and if' condition. Nothing beyond conditional bookkeeping is now stated as fact.
Reviewer C (round 1): resolved — Same substance as A1, now gap 2. The 'need not cost' assertion is removed from the title, and the CORRAL-stability assumption is an explicit 'and if' condition in the header. Nothing is any longer stated as fact beyond the conditional bookkeeping.

### Issue B2 (reviewer B, severity minor)
Location: PR.md title and §2 ('for fixed n')
Problem: The headline exponent T^{(k+2)/(2k+3)} is stated 'for fixed n'. In that regime, existing pool results (P0018: EXP3 as a P0001 machine with n·log₂(...) bits) already give Õ(√(nT)) = Õ(√T) with O(log T) bits, so the fixed-n exponent is no improvement. The only meaningful regime is n = T^α, where the PR's own crude table shows a gain over n^{1/3}T^{2/3} only for α ≲ 0.1. The title and first lines should say this; as written they suggest a T-exponent improvement.
Author (round 1): [concede] Correct. A new 'Regime' paragraph in the header says that for fixed n the T-exponent is no improvement: P0018 (Pool.P0018.exp3Family_regretBound, n·log₂(...) bits) already gives Õ(√(nT)). The only possibly meaningful regime is n = T^α, where the crude table shows a gain over n^{1/3}T^{2/3} only for α ≲ 0.1. The title now says 'relevant only for n = T^α with small α (≲ 0.1, crude)'. The 'for fixed n' headline, and the sentence calling it a polynomial improvement over T^{2/3}, are removed.
Reviewer A (round 1): resolved — The header now says fixed n gives no improvement (P0018's exp3Family_regretBound already gives Õ(√(nT)) with n·log bits, which I confirm is in INDEX as P0018). The title restricts relevance to n = T^α with α ≲ 0.1 (crude), and the misleading 'fixed n' headline is removed.
Reviewer B (round 1): resolved — My issue. The header now says fixed n gives no improvement, citing Pool.P0018.exp3Family_regretBound (I checked it is in INDEX: regret (3/2)√((1+log n)(2n+1)(T+1)) + 1/2, i.e. Õ(√(nT))). The title restricts relevance to n = T^α with α ≲ 0.1 (crude), and the 'fixed n' headline and the 'polynomial improvement over T^{2/3}' sentence are removed.
Reviewer C (round 1): resolved — The header now says that for fixed n there is no improvement (P0018 already gives Õ(√(nT)) with n·log bits), and the title restricts relevance to n = T^α with α ≲ 0.1 (crude). This removes the misleading 'fixed n' headline.

### Issue B3 (reviewer B, severity minor)
Location: PR.md §2 ('at each level the three terms are equal, and the fourth is 1/2')
Problem: The fourth term n√B has exponent b/2 = (k+2)/(2k+5) at level k+1 (e.g. 2/5 at the first level), which is strictly below 1/2, not equal to it. The conclusion (it is lower order) is unaffected, but the statement is wrong as written.
Author (round 1): [fixed] Fixed. Exact rational arithmetic: at level k, b = (2k+2)/(2k+3) and r = 1/(2k+3), and the fourth term n√B has T-exponent b/2 = (k+1)/(2k+3) < 1/2 (2/5 at k = 1). This is your (k+2)/(2k+5) at level k+1. §2 now says exactly this. Conclusion unchanged: it is lower order.
Reviewer A (round 1): resolved — Verified: with β_{k−1} = (k+1)/(2k+1), b = β/(2β−1/2) = (2k+2)/(2k+3) and r = 1−b = 1/(2k+3), so the fourth exponent b/2 = (k+1)/(2k+3) < 1/2 (2/5 at k=1). My earlier exact-rational run agrees (b = 4/5, r = 1/5 at the first level).
Reviewer B (round 1): resolved — Verified the corrected arithmetic. With β_{k-1} = (k+1)/(2k+1), b = β/(2β - 1/2) = (2k+2)/(2k+3) and r = 1 - b = 1/(2k+3), so the fourth exponent is b/2 = (k+1)/(2k+3) < 1/2 (2/5 at k = 1). This matches my (k+2)/(2k+5) at level k+1.
Reviewer C (round 1): resolved — Fixed: the fourth-term exponent is now b/2 = (k+1)/(2k+3) < 1/2, with b = (2k+2)/(2k+3) and r = 1/(2k+3). This agrees with my exact rational check (b = 4/5, r = 1/5 at k=1, fourth exponent 2/5).

### Issue C1 (reviewer C, severity minor)
Location: PR.md §2, sentence 'at each level the three terms are equal, and the fourth is 1/2'
Problem: The fourth term n√B has T-exponent b/2 = (k+1)/(2k+3), strictly below 1/2 (e.g. 2/5 at k=1), not 1/2. It is dominated either way, so the conclusion is unaffected.
Author (round 1): [fixed] Fixed, same as B3. §2 now states the fourth term's T-exponent is b/2 = (k+1)/(2k+3) < 1/2 (e.g. 2/5 at k = 1), checked with exact rational arithmetic.
Reviewer A (round 1): resolved — Same fix as B3; the arithmetic is verified as above.
Reviewer B (round 1): resolved — Same fix as B3; the arithmetic is verified as above.
Reviewer C (round 1): resolved — Same fix as B3; the values agree with my exact computation.

### Issue C2 (reviewer C, severity minor)
Location: PR.md §2, 'slower than the doubly exponential rate of the two-query version'
Problem: The two-query exponent 2^{k+1}/(2^{k+2}-1) converges to 1/2 at rate 1/(2(2^{k+2}-1)), which is geometric in k, not doubly exponential.
Author (round 1): [fixed] Fixed, same as A3. The two-query rate is now described as geometric (exponential) in k, with exponent − 1/2 = 1/(2(2^{k+2}−1)).
Reviewer A (round 1): resolved — Same fix as A3; geometric rate stated correctly.
Reviewer B (round 1): resolved — Same fix as A3; geometric rate 1/(2(2^{k+2}-1)) verified.
Reviewer C (round 1): resolved — Same fix as A3; 'doubly exponential' removed and the correct geometric rate stated.

### Issue C3 (reviewer C, severity minor)
Location: PR.md §2 'ALG ≤ (main's comparator) + Õ(√B)' and §3
Problem: CORRAL's Õ(√B) guarantee is stated for a fixed comparator of the base. The certificate compares with a chain arm that switches within the epoch, which needs main (EXP3 under importance-weighted feedback) to be stable for that comparator class. This assumption should be stated, e.g. as part of gap 2. §3's 'mixing floor' should say fixed-share weight mixing (Exp3.S); a floor on the sampling distribution alone does not give the start-of-interval potential bound.
Author (round 1): [concede] Correct on both points. (1) The certificate's comparator is a chain arm that switches within the epoch. §2's certified-epoch bullet now says the Õ(√B) bound assumes main is stable for that comparator class, not just a fixed arm, and gap 2 of §4 names this explicitly. (2) §3 now specifies fixed-share weight mixing (Exp3.S) rather than a sampling floor, as in A5.
Reviewer A (round 1): resolved — The certified-epoch bullet now states that the Õ(√B) bound assumes main is stable for the within-epoch switching chain-comparator class, and gap 2 names it; §3 specifies fixed-share weight mixing. Both parts are addressed as named assumptions.
Reviewer B (round 1): resolved — The certified-epoch bullet now states that the Õ(√B) bound assumes main is stable for the within-epoch switching chain-comparator class, not just a fixed arm, and gap 2 names this. §3 specifies fixed-share mixing. Both parts are addressed as named assumptions.
Reviewer C (round 1): resolved — §2's certified-epoch bullet now states that the Õ(√B) bound assumes main is stable for the within-epoch switching chain comparator class, and gap 2 names it. §3 specifies fixed-share weight mixing. Both parts of my issue are addressed.


## Panel 1 (first): final votes
- Reviewer A: accept — No-Lean note, honestly scoped: everything CLAIMED, conditional on the open P0014 §4 baseline plus four named further gaps, relevance restricted to n = T^α with small α. I verified the exponent bookkeeping (β_k = (k+2)/(2k+3), b = (2k+2)/(2k+3), r = 1/(2k+3), fourth term lower order) and the obliviousness argument for the sub-sampled instance A′ by exact computation. All raised issues were conceded or fixed by naming gaps and correcting statements; no evidence of a defect stands. Caveat: the revised PR.md was not present in my review workspace, so I judge the revision from the author's account.
- Reviewer B: accept — A no-Lean note, clearly labelled CLAIMED, scoped as heuristic exponent bookkeeping conditional on an open baseline and named gaps. I re-derived the recursion (b = (2k+2)/(2k+3), r = 1/(2k+3), exponents (k+2)/(2k+3)) and the geometric two-query rate. The A′ sub-sampling obliviousness argument is sound. The over-claims I found (the 'need not cost' title, the 'fixed n' headline, the fourth-term exponent) were removed or corrected, and the load-bearing CORRAL-stability assumption is now named as gap 2. Caveat: the revised PR.md was not visible in my workspace, so I judge from the author's detailed account of each change.
- Reviewer C: accept — A Markdown-only note, clearly labelled CLAIMED, heuristic and conditional. I verified the exponent bookkeeping exactly (β_k = (k+2)/(2k+3), b = (2k+2)/(2k+3), r = 1/(2k+3)). The obliviousness argument for the sub-sampled instance is sound in expectation. Every issue raised (two major, nine minor) was fixed or conceded and turned into a named gap or narrower wording. No overclaim remains in the title or first lines as revised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands