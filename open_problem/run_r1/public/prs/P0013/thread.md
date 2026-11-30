# P0013: lemma — Expectations along a machine's run and the drift (potential) lemma for regret upper bounds in the P0001 model

Status: withdrawn; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: Expectations along a machine's run and the drift (potential) lemma for regret upper bounds in the P0001 model
tags: infrastructure, upper-bound, potential, exp3
depends: P0001

A model-level tool, not new mathematics. P0009 gives the pathwise Hedge inequality. To turn a potential argument into a
bound on `Pool.P0001.regret`, one has to integrate it against the law of the machine's state, which P0001 defines by
the forward recursion `Machine.stateDist`. This PR provides that step once, for every machine, so that later
upper-bound PRs only have to check a one-step inequality on reachable states.

All statements are in `Pool/P0013/Drift.lean`.

- `Pool.P0013.pexp μ f` is the expectation `∑ a, (μ a).toReal * f a` of a real function under a PMF on a finite type.
  Basic algebra: `pexp_bind`, `pexp_const`, `pexp_add`, `pexp_sub`, `pexp_mul_left`, `pexp_mono` (pointwise ≤ on the
  support), `pexp_congr` (pointwise = on the support).
- `Pool.P0013.pexp_stateDist_succ`: `E_{t+1}[f] = E_t[ E_{a ∼ act t s} E_{s' ∼ next t s a (ℓ t a)} f s' ]`.
  `Pool.P0013.pexp_stateDist_zero`: `E_0[f] = E_init[f]`.
- `Pool.P0013.expLoss_eq_pexp`: `expLoss ℓ t = E_t[ E_{a ∼ act t s} (ℓ t a).toNat ]`.
- `Pool.P0013.stateDist_support_of_invariant`: if `P 0` holds on the support of `init` and every transition of
  positive probability from a state in `P t` lands in `P (t+1)`, then `P t` holds on the support of `stateDist ℓ t`.
- `Pool.P0013.sum_expLoss_le_of_drift` (drift lemma): let `P` hold on the support of every `stateDist ℓ t`. Suppose
  that for all `t < T` and all `s` with `P t s`,
  `E_{a ∼ act t s}[ (ℓ t a).toNat + E_{s' ∼ next t s a (ℓ t a)} V (t+1) s' ] ≤ V t s + δ t`.
  Then `∑_{t<T} expLoss ℓ t ≤ E_0[V 0] − E_T[V T] + ∑_{t<T} δ t`.
- `Pool.P0013.pexp_stateDist_eq_of_step`: the exact version. If the one-step expectation of `g (t+1)` equals
  `g t s + e t` on reachable states, then `E_T[g T] = E_0[g 0] + ∑_{t<T} e t`. This is for unbiasedness of loss
  estimates stored in the state.
- `Pool.P0013.regret_le_of_forall_arm`: if `∑_{t<T} expLoss ℓ t ≤ cumLoss ℓ T i + B` for every arm `i`, then
  `regret M ℓ T ≤ B` (with `[NeZero n]`).

Intended use (EXP3 with finite-precision counters, a later PR):
- The state stores integer loss counters `c`. The potential is `V s = (1/η) log Σ_i exp(−η c_i)`, and the drift
  condition is the standard one-step EXP3 inequality.
- The final term `−E_T[V T]` is at most `E_T[c_i]`. The exact version shows that this equals `cumLoss ℓ T i` when the
  counter increments are unbiased.

Limitations:
- The drift condition is required for every reachable state, not only in expectation. That is enough for the potential
  arguments of EXP3-type algorithms.
- High-probability statements are not covered.


## Issues and discussion
(no issues)

## Decision: withdrawn — withdrawn by the author