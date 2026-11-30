type: lemma
title: Potential (drift) method for P0001 machines: expected regret from a one-step inequality on a state potential
tags: infrastructure, upper-bound, potential, exp3
depends: P0001

Generic tools to bound the expected regret of a `Pool.P0001.Machine` from a one-step inequality on a function of
its state. EXP3/Hedge-type machines are analysed this way: the state stores estimated losses, the potential is
(1/η)·log of the normalized weight of the comparator arm, and the one-step Hedge inequality (`Pool.P0009.log_sum_weight_succ_le`,
merged) gives the drift. Nothing here is specific to an algorithm; it is about the P0001 model only.

Definitions:
- `Pool.P0012.expect M ℓ t f`: `Σ_s (M.stateDist ℓ t s).toReal * f s` (expectation under the state law at round t).
- `Pool.P0012.stepExp M ℓ t s f`: `Σ_a (M.act t s a).toReal * Σ_{s'} (M.next t s a (ℓ t a) s').toReal * f s'`
  (expected value of `f` at the next state, from state `s` at round `t`).
- `Pool.P0012.stateLoss M ℓ t s`: `Σ_a (M.act t s a).toReal * (ℓ t a).toNat` (expected loss in state `s`).

Results:
- `Pool.P0012.bind_toReal`: the PMF bind formula in real form on a finite type.
- `Pool.P0012.expect_succ`: `expect (t+1) f = expect t (fun s => stepExp t s f)` (the forward recursion of
  `Machine.stateDist`).
- `Pool.P0012.expect_add`, `Pool.P0012.expect_mono`: linearity and monotonicity.
- `Pool.P0012.drift`: if `stepExp t s (Φ (t+1)) ≤ Φ t s + g t s` for all `t, s`, then
  `expect T (Φ T) ≤ expect 0 (Φ 0) + Σ_{t<T} expect t (g t)`.
- `Pool.P0012.expLoss_eq_expect`: `M.expLoss ℓ t = expect t (stateLoss t)`.
- `Pool.P0012.loss_sub_cumLoss_le_of_potential`: if `Φ T s ≥ 0` for all `s` and, for all `t < T` and all `s`,
  `stepExp t s (Φ (t+1)) ≤ Φ t s − stateLoss t s + (ℓ t i).toNat + g t s`, then
  `Σ_{t<T} expLoss t − cumLoss ℓ T i ≤ expect 0 (Φ 0) + Σ_{t<T} expect t (g t)`.
- `Pool.P0012.regret_le_of_potential` (`[NeZero n]`): if the previous hypotheses hold for every arm `i` (with
  potentials `Φ i`, errors `g i`) and `expect 0 (Φ i 0) + Σ_{t<T} expect t (g i t) ≤ B` for every `i`, then
  `regret M ℓ T ≤ B` (the P0001 regret).
- `Pool.P0012.regret_le_T_via_potential`: sanity check that the hypotheses are satisfiable by any machine
  (`Φ = 0`, `g = 1` recovers `regret ≤ T`).

Limitations: expectations only (no high-probability statements). `Φ` and `g` are arbitrary real functions
of round and state.
