type: lemma
title: Normaliser-perturbed sleeping-experts Hedge (finite-precision model; normaliser perturbed by e^{ρ_t}, |ρ_t| ≤ δ): regret ≤ (log(Q/q)+2δT)/η + (η/2)Σvar; dyadic interval regret; and the dyadic-specialist learner is within (2L+1)(log|Spec|+2δT)/η + (η/2)·len of every copy on every interval of its presence (P0086's learner hypothesis)
tags: hedge, sleeping-experts, boosting, upper-bound
depends: P0019, P0054

**What this is (limitations first).**
- Deterministic, full information on the specialists' losses: the K-query setting.
- The perturbation `ρ` is an arbitrary sequence. That a concrete finite-state machine runs exactly this algorithm
  is CLAIMED (argued in the docstring, not proved): for integer or grid-valued losses, rounding the cumulative
  log-normaliser with error ε gives `ρ_t = ε_{t+1} − ε_t`, so `|ρ_t| ≤ 2ε_max`. No machine is defined. The theorems
  themselves hold for real losses `c ≥ 0`.
- No probability, no pool process. The connection to P0086 is through its abstract hypothesis `hA`.

**Why.** PR23's √(nT) boosting, through P0086's threaded run bound, needs a learner within `α + β·len` of every pool
copy on every interval during which that copy is present (P0086's `hA`). P0054 gives this, through dyadic specialists,
for P0019's exact-arithmetic sleeping Hedge. A finite-state machine cannot store P0019's real weights.

This PR shows that a perturbation of the normaliser costs only `2δT/η`. Consider a sleeping Hedge whose awake-mass
normalisation is multiplied by `e^{ρ_t}` with `|ρ_t| ≤ δ`; its awake mass then grows by at most `e^δ` per round.
Moreover, each specialist (copy, aligned dyadic block) is awake on an interval. So its weight is
`q·exp(−η·(integer loss) + (Λ_t − Λ_{wake}))` with a global cumulative normaliser `Λ` (CLAIMED, as above).

**Proved** (`Pool/P0089/Hedge.lean`).
- `Pool.P0089.pw` and `Pool.P0089.pprob`: the perturbed weights and the distribution played.
  - `Pool.P0089.pw_zero`: for `ρ = 0` they are P0019's `sw`.
  - `Pool.P0089.pw_pos`, `Pool.P0089.sum_pprob`, `Pool.P0089.pprob_nonneg`.
- `Pool.P0089.sum_pw_succ_le`: the total weight grows by at most the factor `e^δ` per round.
- `Pool.P0089.log_pw_succ_ge`: P0019's one-step inequality with an extra `+ρ t`.
- **`Pool.P0089.pert_sleeping_hedge_regret`**: if `|ρ t| ≤ δ`, the regret against any specialist over its awake rounds
  is at most `(log(Q/q i) + 2δT)/η + (η/2)·Σ⟨p, c²⟩`.
- `Pool.P0089.palgLoss` and `Pool.P0089.palgVar`. **`Pool.P0089.pert_regret_interval_le`** is P0054's
  `regret_interval_le` for the perturbed algorithm, with `Λ` replaced by `Λ + 2δT`.
- `Pool.P0089.Spec ι₀ L = ι₀ × (Fin (L+1) × Fin (2^L))` indexes (copy, level, start).
  `Pool.P0089.specAw present` makes a specialist awake exactly while its block is **aligned** (`2^level ∣ start`),
  contains `t`, and its copy is present. Unaligned blocks are never awake.
  - `Pool.P0089.card_awake_copy_le`: at each round at most `L + 1` specialists of a given copy are awake
    (`Pool.P0089.specAw_start_eq`: one per level).
  - `Pool.P0089.specLoss` gives a specialist its copy's loss.
- **`Pool.P0089.hedge_interval_hyp`**: assume per-round losses in `[0,1]`, `T ≤ 2^L` and the uniform prior. The
  learner's loss `A u` is counted as `0` at rounds `u ≥ T` and at rounds with no present copy, so `A` is the learner's
  loss only at rounds `u < T` with a nonempty pool. Downstream sums must not treat these zeros as real losses, and
  losses in other units (e.g. per epoch) must be rescaled into `[0,1]`. Then, for every copy `f` present on `[s, s')`,
  `Σ_{[s,s')} A ≤ Σ_{[s,s')} cu f + (2L+1)(log|Spec| + 2δT)/η + (η/2)(s' − s)`.
  This is P0086's `hA` with `α = (2L+1)(log|Spec| + 2δT)/η` and `β = η/2`, for any presence predicate (for P0065's
  process: membership in the start pools).

**Tests** (`Pool/P0089/Tests.lean`).
- `pw_zero_example`.
- An `example` that discharges every hypothesis of `hedge_interval_hyp` on a concrete instance.
