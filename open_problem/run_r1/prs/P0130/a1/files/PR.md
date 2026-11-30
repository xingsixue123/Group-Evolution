type: lemma
title: Sleeping experts with one learning rate per specialist (fixed-rate ML-Prod): pathwise per-specialist regret log(Q/q_i)/η_i + 2η_i·Σ(alg−c_i)², and with one rate per dyadic level a length-adaptive interval regret ≤ (2L+1)·3M(√(Λ·|I|)+Λ) for every interval [u,v) (losses in [0,M]); a candidate for P0127's O3, not instantiated there
tags: learner, interval-regret, upper-bound
depends: P0054

**Limitations first.**
- **Deterministic, losses in `[0, M]`, rates `η_i ≤ 1/(2M)`.** For importance-weighted losses up to `1/γ`, take
  `M = 1/γ`. All rates are then capped at `γ/2`, and the range-based corollary `mr_interval_sqrt` gives only
  `Õ(√|I|/γ)`. The variance form `mr_interval_le` (pathwise `Σ(alg − g)²` per piece) is the one to combine with an
  expectation bound on the second moment, which is **not done here**.
- **Not a machine.** The weights are real numbers. Finite precision (as P0096/P0102 did for P0089) is not done.
- The `(2L+1)` factor is not sharpened to a geometric sum over levels. The bound is `Õ(M√|I|)` up to a log factor.
- It is not connected to P0127's design (O3), to P0108's probes, or to any walk. "Candidate for O3" is a claim
  about the form of the bound only.

**Why.** P0127's O3 says that the one-query walk with resynchronisation needs ALG's interval regret to be
`Õ(√len)` on every record. A single-η Hedge (P0054/P0089) has a per-record cost of about `log N/η` whatever the
record's length. A rate per specialist removes this, since each dyadic level gets the rate suited to its length.
The Prod potential conserves the total weight exactly with per-specialist rates. That gives a short pathwise proof
with no tuning to the horizon.

**`Pool/P0130/MultiRate.lean`**
- `Pool.P0130.mrW`, `Pool.P0130.mrAlg` and `Pool.P0130.mrProb` are the algorithm (`den`, `num` are the
  normalisers).
- `Pool.P0130.log_one_add_ge`: `log(1+x) ≥ x − 2x²` for `x ≥ −1/2`.
- `Pool.P0130.mrW_pos` (weights stay positive under `η_i M ≤ 1/2`) and `Pool.P0130.mrAlg_mem` (`alg ∈ [0, M]`).
- **`Pool.P0130.sum_mrW`**: `Σ_i w_t(i) = Σ_i q_i`, for every `t`.
- **`Pool.P0130.mr_regret`**: the per-specialist bound above, for every `T` and `i`.
- **`Pool.P0130.mr_interval_le`**: the dyadic-piece sum for `[u, v)`, under P0054's hypotheses (each piece of
  `dec L u v` has a specialist awake exactly on it, among rounds `< T`, with the comparator's loss there).
- `Pool.P0130.lvRate`, `Pool.P0130.lvRate_pos`, `Pool.P0130.lvRate_mul_le` and `Pool.P0130.piece_le`
  (`Λ/η_k + 2η_k M²2^k ≤ 3M(√(Λ2^k) + Λ)`).
- **`Pool.P0130.mr_interval_sqrt`**: if the pieces' specialists have rates `lvRate M Λ p.2`, the regret on `[u, v)`
  is `≤ (2L+1)·3M(√(Λ(v−u)) + Λ)`.

**Tests** (`Pool/P0130/Tests.lean`).
- Positive control: `mr_interval_sqrt` instantiated on P0054's two-specialist test instance (each specialist is
  awake at one round, losses in `[0, 1]`, level-0 rates), with every hypothesis discharged.
- The learner's loss is the `η w`-weighted average (computed: `1/3` for rates `1/4`, `1/2` and losses `1`, `0`).
- Negative control: without the rate cap, a weight becomes negative (rates `3`: `w_1(0) = −1/2`). This shows that
  `η_i M ≤ 1/2` is needed by `mrW_pos`.
