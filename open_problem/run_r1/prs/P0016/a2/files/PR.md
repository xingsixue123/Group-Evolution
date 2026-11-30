type: lemma
title: EXP3 as a finite-state P0001 machine (capped shifted integer counts, randomized rounding) with a proved regret bound
tags: exp3, infrastructure, upper-bound
depends: P0001, P0009, P0012

An EXP3 machine inside the P0001 model, with a finite state set and a kernel-checked expected-regret bound. It is the
building block that pool-based upper bounds run on their small arm sets. Its memory is n·O(log nT) bits, so on its own it
is polylogarithmic only when n is. This PR formalizes a classical algorithm; it is not a new result. What is
specific to our model is that the state must be finite: counts are integers, shifted and capped, and the
importance-weighted update is rounded with fresh coins.

**Machine (`Pool/P0016/Machine.lean`).** State `St n D = Fin n → Fin (D+1)`: integer counts.
- `Pool.P0016.actPMF`: pull arm `j` with probability `soft η (counts) j = exp(−η count_j)/Σ_k exp(−η count_k)`.
- `Pool.P0016.nextPMF`: after observing loss `0`, the state does not change. After observing loss `1` on arm `a`,
  add `X` to `count_a`, where `X ∈ {⌊y⌋, ⌊y⌋+1}` is the unbiased randomized rounding of `y = 1/p(a)` (`Pool.P0016.bern`,
  `Pool.P0016.incr`, `Pool.P0016.round_moments`: `E X = y`, `E X² ≤ y² + 1/4`). Then shift all counts so the
  minimum is `0` and cap them at `D` (`Pool.P0016.normalize`).
- `Pool.P0016.machine D η : Pool.P0001.Machine n` with `init = pure 0`; `Pool.P0016.machine_isHomogeneous` (no clock
  used).

**Results.**
- `Pool.P0016.regret_le`: for `η > 0`, every loss sequence `ℓ` and horizon `T`:
  `Pool.P0001.regret (machine D η) ℓ T ≤ log n / η + T · (5ηn/8 + n·exp(−ηD)/η)`.
- `Pool.P0016.regret_tuned`: with `η = etaOf n T = √((1+log n)/(nT))` and `D = capOf n T = ⌈log(nT/η)/η⌉₊`, for
  `T ≥ 1`: `regret ≤ 2√(nT(1+log n)) + 1`.
- `Pool.P0016.memBits_machine`: `memBits = n · log₂(D+1)`; `Pool.P0016.capOf_le`: `capOf n T ≤ (nT)² + 1`;
  `Pool.P0016.memBits_tuned`: memory `≤ n · log₂((nT)² + 2)` bits.
- Proof route: potential `phi η counts i = count_i + (1/η) log Σ_j exp(−η count_j)` (`Pool/P0016/Potential.lean`:
  `phi_step` one Hedge step, `phi_sub_const` shift invariance, `phi_cap` capping error `≤ n e^{−ηD}/η` when some count
  is `0`, `phi_nonneg`, `phi_zero`). `Pool.P0016.stepExp_le` is the one-step drift. The regret then follows from
  `Pool.P0012.regret_le_of_potential` (merged).

**Limitations.** Expected regret only. The memory `n log₂((nT)²+2)` is polylogarithmic only when `n` is polylog(T).
Fixed arm set: no arms joining or leaving.
