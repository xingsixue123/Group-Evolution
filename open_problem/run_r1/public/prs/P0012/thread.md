# P0012: lemma — Potential (drift) method for P0001 machines: expected regret from a one-step inequality on a state potential

Status: merged; review panels: 1; revisions: 1

## Description (PR.md)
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


## Issues and discussion
(no issues)

## Panel 1 (first): final votes
- Reviewer A: accept — The three reviews independently covered the definitions against the P0001 recursion, the telescoping argument with its quantifiers, degenerate cases, the per-state hypothesis, and matching of the description. Positive and negative controls were compiled (my Scratch/RevP12.lean built). The one thing I looked for that nobody had pinned down is whether the 'for every state' hypothesis loses generality. Two arguments settle it: g can be set large on states of probability 0 at zero cost, and successors with positive probability of reachable states are reachable. So the lemma loses nothing against a reachable-states version. The only remark left is reviewer C's wording nit: the EXP3 potential in the motivation should be minus the log of the normalized weight. It sits in the motivation text, not in a claim, and is not a defect of the Lean.
- Reviewer B: accept — All three reviews independently checked the definitions against P0001's stateDist recursion, the quantifiers and signs of the drift and regret lemmas, the degenerate cases, and the description. Two compiled positive controls (Φ = g = 0 for a constant machine; Φ = 0, g = stateLoss − ℓ_t(i)) and one negative control (the hypothesis refuted when it should fail) show the lemma is neither vacuous nor trivially true. The one point not raised as an issue by anyone is Reviewer C's sign nit: the motivation paragraph's 'log of the normalized weight' should be minus that log for Φ ≥ 0. It concerns illustrative prose only; no Lean claim depends on it, and the PR claims no EXP3 bound. I found nothing that changes my accept.
- Reviewer C: accept — All three reviewers independently matched the definitions against the P0001 stateDist recursion and checked the quantifiers. My Scratch test, and A's and B's positive and negative controls, compiled, so the lemma is neither vacuous nor trivially true. I re-checked the one argument no one tested formally: that requiring the one-step inequality and Φ_T ≥ 0 at every state, unreachable ones included, costs nothing. Reviewer A's justification, that unreachable states only lead to unreachable states, is not right as stated: an unreachable state can lead to a reachable one. The conclusion still holds for a simpler reason. Raising Φ_T to ≥ 0 on states unreachable at T only increases stepExp at states that lead to them; reachable states at T−1 lead only to reachable states, so they are unaffected; and the one-step inequality at unreachable states is absorbed by making g huge there, which costs 0 because expect gives them weight 0. The description matches the Lean, with no overclaiming.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands