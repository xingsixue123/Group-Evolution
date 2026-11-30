type: lemma
title: Sleeping experts with one learning rate per specialist (fixed-rate ML-Prod): pathwise per-specialist regret log(Q/q_i)/η_i + 2η_i·Σ(alg−c_i)², and with one rate per dyadic level an interval regret ≤ (2L+1)·3M(√(Λ·|I|)+Λ) on every interval [u,v) (losses in [0,M]); NOT sufficient for P0127's O3 with IX losses (its second-order term is the comparator's, not the learner's local norm)
tags: learner, interval-regret, upper-bound
depends: P0054

**Limitations first.**
- **Deterministic, losses in `[0, M]`, rates `η_i ≤ 1/(2M)`.** With importance-weighted losses up to `1/γ`, take
  `M = 1/γ`. All rates are then capped at `γ/2`, and the range-based corollary `mr_interval_sqrt` gives only
  `Õ(√|I|/γ)`.
- **The second-order term is the comparator's own `Σ(alg − c_i)²`, not the learner-weighted local norm
  `Σ_t Σ_j p_t(j)·c_t(j)²` of EXP3-type analyses (P0054's `algVar`).** With importance-weighted estimates, its
  expectation for comparator `i` is about `Σ_t 1/p_t(i)`, which is small only if `i` is played often. So for P0127's
  O3 (IX losses, comparators that may be rarely played) this learner is **not** sufficient by itself. It handles
  exact or bounded losses, and comparators whose play probability is bounded below. An earlier version of this
  description called it a candidate for O3; that is withdrawn.
- **The corollary is range-based (reviewer C).** `mr_interval_sqrt` bounds each piece's second-order term by its
  worst case `M²·2^k`. So it does not exploit the variance form of `mr_regret` (no small-loss adaptivity). The
  factor `(2L+1)` multiplies `√(Λ|I|)` although the piece lengths are geometric: a sharper `O(M√(Λ|I|))` is
  available and is not proved here. The claim is exactly `(2L+1)·3M(√(Λ(v−u)) + Λ)`.
- **Not a machine.** The weights are real numbers. Finite precision (as P0096/P0102 did for P0089) is not done.
- It is not connected to any design (P0108/P0127), probe channel or walk.

**What it is.** The single-η sleeping Hedge of P0054/P0089 pays `log N/η` per interval whatever the interval's length.
Here each specialist has its own rate, and the Prod potential conserves the total weight exactly. That gives a short
pathwise proof. With one rate per dyadic level, the bound on every interval scales with `√|I|`, with no rate tuned to
the horizon.

**`Pool/P0130/MultiRate.lean`**
- `Pool.P0130.mrW` (weights), `Pool.P0130.mrAlg` (the learner's loss) and `Pool.P0130.mrProb` (its play law over
  awake specialists). `den` and `num` are the normalisers.
- The play law (reviewers A, B, C):
  - `Pool.P0130.mrProb_nonneg`;
  - `Pool.P0130.sum_mrProb`: `Σ_i mrProb t i = 1` when some specialist is awake at `t`;
  - `Pool.P0130.mrAlg_eq_sum`: `mrAlg t = Σ_i mrProb t i · c t i`.

  So `mrAlg` is the expected loss of playing a specialist drawn from `mrProb`.
- `Pool.P0130.log_one_add_ge`: `log(1+x) ≥ x − 2x²` for `x ≥ −1/2`.
- `Pool.P0130.mrW_pos` (weights stay positive under `η_i M ≤ 1/2`) and `Pool.P0130.mrAlg_mem` (`alg ∈ [0, M]`).
- **`Pool.P0130.sum_mrW`**: `Σ_i w_t(i) = Σ_i q_i` for every `t`.
- **`Pool.P0130.mr_regret`**: for every `T` and `i`,
  `Σ_{t<T, i awake}(alg_t − c_t(i)) ≤ log(Q/q_i)/η_i + 2η_i Σ_{t<T, i awake}(alg_t − c_t(i))²`.
- **`Pool.P0130.mr_interval_le`**: under P0054's hypotheses (each piece of `dec L u v` has a specialist awake
  exactly on it, among rounds `< T`, with the comparator's loss there), the regret on `[u, v)` is at most the sum over
  pieces of `Λ/η_p + 2η_p Σ_{piece}(alg − g)²`.
- `Pool.P0130.lvRate`, `Pool.P0130.lvRate_pos`, `Pool.P0130.lvRate_mul_le`, and `Pool.P0130.piece_le`
  (`Λ/η_k + 2η_k M²2^k ≤ 3M(√(Λ2^k) + Λ)`).
- **`Pool.P0130.mr_interval_sqrt`**: if the pieces' specialists have rates `lvRate M Λ p.2`, the regret on `[u, v)`
  is `≤ (2L+1)·3M(√(Λ(v−u)) + Λ)`.

**Tests** (`Pool/P0130/Tests.lean`).
- Positive control (level 0): `mr_interval_sqrt` on P0054's two-specialist instance, with every hypothesis
  discharged.
- **Positive control with mixed levels (reviewer A)**: the specialists are the four blocks of
  `dec 3 1 7 = [(1,0), (2,1), (4,1), (6,0)]`, each awake exactly on its block, with its level's rate
  `lvRate 1 (log 4) k`. Every hypothesis of `mr_interval_sqrt` is discharged. A second example shows that the two
  levels get different rates (`lvRate 1 (log 4) 1 < lvRate 1 (log 4) 0 = 1/2`). So the per-level mechanism is
  exercised.
- The learner's loss is the `η w`-weighted average (computed: `1/3`).
- Negative control: without the rate cap a weight becomes negative (`w_1(0) = −1/2` at rates `3`). So `η_i M ≤ 1/2`
  is needed.
