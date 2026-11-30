type: lemma
title: High-probability tools for P0001 machines: ghost augmentation (regret-preserving), Markov/Chernoff on the state law, exponential supermartingales, Azuma–Hoeffding
tags: concentration, infrastructure, upper-bound
depends: P0001, P0012

Upper-bound analyses in the style of Peng–Rubinstein and the source paper use high-probability events (pool sizes,
estimate accuracy, eviction correctness). P0001 gives only the law of the state at each round, not a path space.
This PR gives a way to prove high-probability statements anyway: carry the needed running quantities in a ghost
component of the state, then apply exponential-supermartingale bounds to the state law at the horizon.

Ghost augmentation:
- `Pool.P0023.augment M G g0 gnext`: the machine with state `M.State × G`, initial ghost `g0`, arm law
  `M.act t p.1`, and next state drawn from `M.next t p.1 a b`, with the new ghost
  `gnext t p.1 p.2 a b s'` (deterministic in the old state, old ghost, arm, loss bit and new state).
- `Pool.P0023.augment_stateDist_fst`: the projection of its state law to `M.State` is `M.stateDist ℓ t`.
- `Pool.P0023.augment_armDist`, `Pool.P0023.augment_expLoss`, `Pool.P0023.augment_regret`: identical arm laws,
  expected losses and regret (`Pool.P0001.regret`). The augmented machine is an analysis device: its larger
  state set is not a memory claim for any algorithm.

Probability bounds on the state law:
- `Pool.P0023.probGe M ℓ t f c := Σ_s P(state_t = s) · 1[c ≤ f s]`.
- `Pool.P0023.probGe_le_expect_exp`: `probGe ≤ expect t (exp(κ (f − c)))` for `κ ≥ 0`.
- `Pool.P0023.expect_exp_le`: if `stepExp t s (exp(κ Z_{t+1})) ≤ exp(κ Z_t s)` for all `t, s`, then
  `expect T (exp(κ Z_T)) ≤ expect 0 (exp(κ Z_0))`.
- `Pool.P0023.exp_le_one_add_add_sq`: `exp x ≤ 1 + x + x²` for `x ≤ 1`.
- `Pool.P0023.sum_exp_le`: for a probability vector `p` and values with `κ x_a ≤ 1` wherever `p_a ≠ 0`,
  `Σ p_a exp(κ x_a) ≤ exp(κ Σ p_a x_a + κ² Σ p_a x_a²)`.
- `Pool.P0023.stepExp_eq_sum_pair`, `Pool.P0023.sum_pair_prob`: `stepExp` as one expectation over (arm, next state).
- `Pool.P0023.azuma`: suppose `|Z (t+1) s' − Z t s| ≤ 1` whenever `act t s a ≠ 0` and `next t s a (ℓ t a) s' ≠ 0`,
  `stepExp t s (Z (t+1) · − Z t s) ≤ 0` for all `t, s`, and `Z 0 s ≤ c` for all `s`. Then for `T > 0` and
  `0 ≤ x ≤ 2T`: `probGe M ℓ T (Z T) (c + x) ≤ exp(−x²/(4T))`.

Limitations: the bounds are about the state law at a fixed round (the running quantity must be a function of the
state, which is what ghost augmentation provides). Increments are normalised to `[−1, 1]` in `azuma`; other
ranges follow by scaling `Z`. A Freedman-type variance version can be built from `sum_exp_le` and
`expect_exp_le` the same way.
