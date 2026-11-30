type: lemma
title: High-probability regret of EXP3-IX as a finite-state P0001 machine (grid-rounded integer IX counters, deterministic updates): with probability ≥ 1−2δ, realized loss − L_i < 2√((1+log n)nT) + 2 + log(1/δ)(1+√(nT/(1+log n))), with n·log₂(K+1)+log₂(T+1) bits; expected regret ≤ the same closed form + 2δT (tuned_regret_le)
tags: exp3, concentration, infrastructure, upper-bound, boosting
depends: P0001, P0009, P0012, P0016, P0023, P0047

**Limitations up front.**
- This is infrastructure: a kernel-checked version of a known theorem (Neu 2015, "Explore no more", EXP3-IX). It is not
  a new rate.
- It is the plain EXP3-IX bound, not the fixed-share / interval version that P0043 lists among its open steps.
- It uses n counters, so the memory is O(n log(nT)) bits. It is meant for learners over a polylog number of arms or
  meta-arms, for example the base of the recursive A′ instance of P0043/P0101.
- The counter r of realized loss is stored in the state, for the analysis only. It costs log₂(T+1) bits and does not
  affect play.
- It does not prove the high-probability regret of the subsampled instance Sub(A) that P0101's G3 asks for. It
  supplies the base learner's whp bound. Lifting it through Sub needs a further step (for example P0100 on the
  subsampling coins).

## The machine (`Pool/P0110/Exp3IX.lean`)
`Pool.P0110.machine n η γ ε K R` is homogeneous. Its state `Pool.P0110.St n K R` is a counter `c_j ∈ Fin (K+1)` per
arm plus a realized-loss counter `r ∈ Fin (R+1)`.
- Play: `Pool.P0110.prob`, with `p_j ∝ exp(−η ε c_j)`. There is no explicit exploration.
- Update (`Pool.P0110.step`, deterministic): after pulling a and observing loss 1, add
  `Pool.P0110.incr = ⌊1/((p_a+γ)ε)⌋` to `c_a`, and add the loss to r.
- `ε c_j` is the IX estimate of arm j's cumulative loss rounded down to the grid ε. Rounding down only lowers the
  estimate, so the IX concentration still applies.

## What is proved
No-saturation hypotheses: `T·Mb γ ε ≤ K`, with `Pool.P0110.Mb γ ε = ⌊1/(γε)⌋`, and `T ≤ R`.
- `Pool.P0110.Psi_step`, `Pool.P0110.inv_reach`, and **`Pool.P0110.pathwise`**: on every reachable state at round T,
  for every arm i,
  `r − ε c_i ≤ log n/η + (γ + η/2) ε Σ_j c_j + T(1+γ)ε`.
  The proof is a potential argument with `Ψ = r + (1/η) log W − (γ+η/2) ε Σ c` and uses P0009's quadratic bound.
- `Pool.P0110.stepExp_Zw_le` and **`Pool.P0110.tail_Zw`** (weighted IX concentration, Neu's Lemma 1 for weights
  0 ≤ w ≤ 1, via P0047's `exp_ix_le` and convexity):
  `P(Σ_j w_j (ε c_j(T) − L_j(T)) ≥ log(1/δ)/(2γ)) ≤ δ`.
- **`Pool.P0110.regret_whp`**: for every arm i and δ > 0, `P(r − L_i(T) ≥ B) ≤ 2δ` with
  `B = log n/η + (γ+η/2)(Σ_j L_j(T) + log(1/δ)/(2γ)) + T(1+γ)ε + log(1/δ)/(2γ)`.
  This applies `tail_Zw` twice: to all arms with w ≡ 1, and to arm i alone.
- `Pool.P0110.expect_counter`: `E[r_t] = Σ_{u<t} expLoss u`.
- `Pool.P0110.regret_le`: P0001's expected `regret ≤ B + 2δT` for 0 < δ ≤ 1.
- `Pool.P0110.memBits_machine`: `memBits = n·log₂(K+1) + log₂(R+1)`.
- **`Pool.P0110.tuned_whp`** for `Pool.P0110.tuned n T`, with γ = `Pool.P0110.gamT n T` = √((1+log n)/(4nT)), η = 2γ,
  ε = 1/T, K = T·⌊1/(γε)⌋, R = T: for T ≥ 1 and 0 < δ ≤ 1,
  `P(r − L_i(T) ≥ 2√((1+log n)nT) + 2 + log(1/δ)(1 + √(nT/(1+log n)))) ≤ 2δ`.
  `Pool.P0110.tuned_threshold_le` proves that the threshold B of `regret_whp` at these parameters is at most this
  closed form.
- **`Pool.P0110.tuned_regret_le`** (added after review): expected
  `regret (tuned n T) ℓ T ≤ 2√((1+log n)nT) + 2 + log(1/δ)(1 + √(nT/(1+log n))) + 2δT` for T ≥ 1 and 0 < δ ≤ 1.

## Tests (`Pool/P0110/Tests.lean`)
- Positive controls:
  - the initial play law is uniform (1/n);
  - after a loss on arm a, `c_a` grows by exactly ⌊1/((p_a+γ)ε)⌋;
  - after no loss, the counters are unchanged;
  - locality: the counter of an arm that was not pulled never changes. (The first version called this a negative
    control; it is a positive property of `step`.)
- Negative controls (added after review):
  - rounding: at n = 1, γ = ε = 1/2, the stored estimate ε·incr = 1/2 is strictly below the IX estimate
    1/(p+γ) = 2/3;
  - saturation: with cap K = 0 the counter stays 0 after a loss although the increment is 1, so the no-saturation
    hypothesis cannot be dropped.
- Instances:
  - Non-trivial regime (the earlier n = 3, T = 10 instance was in the trivial regime, where the threshold ≈ 18
    exceeds T, and has been replaced): `Pool.P0110.threshold_lt_T` proves that at n = 3, T = 10⁶, δ = 1/4 the threshold is below T
    (it is at most 12005), so the instance's conclusion probGe ≤ 1/2 is informative (changed from δ = 1/2 after review). An `example` identifies it with the Nat-cast form used by the `tuned_whp` instance at the same
    parameters.
  - `tuned_regret_le` at δ = 1/T. Its proof instantiates `regret_le` at the tuned parameters, so the no-saturation
    hypotheses are satisfiable.

## Why it matters
P0101's open step G3 and P0043's inherited steps need regret bounds that hold with high probability, not only in
expectation. Bad epochs are selected by the realized performance of the recursive instance, so an expectation bound
does not transfer. This PR gives the base learner, a finite-state EXP3-IX, a pathwise potential inequality and a
whp regret bound on P0001 machines, with explicit constants and memory. P0108 (a note, not merged when this was written) proposes personal two-armed EXP3-IX learners. If that design is
used, those learners would be instances of this machine with n = 2 (CLAIMED, not checked here).
