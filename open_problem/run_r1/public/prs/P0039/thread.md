# P0039: lemma — Freedman-type (variance-adaptive) bound on the state law of P0001 machines: P(Z_T − κV_T ≥ c + x/κ) ≤ e^{−x}, increments bounded above only

Status: merged; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: Freedman-type (variance-adaptive) bound on the state law of P0001 machines: P(Z_T − κV_T ≥ c + x/κ) ≤ e^{−x}, increments bounded above only
tags: concentration, infrastructure, exploration, upper-bound
depends: P0023, P0012, P0001

An exponential-supermartingale statement for P0001 machines. It is the variance-adaptive companion of P0023's `azuma`.
**Limitation up front:** it is a single-κ bound (no union over κ is included). It concerns a process Z that the user
supplies as a function of (round, state), e.g. carried in the state by P0023's `augment`. It proves no regret bound by
itself.

**Main result** `Pool.P0039.freedman`. Let `Z, V, v : ℕ → M.State → ℝ`, `κ > 0`. Suppose that for every round `t < T`
and every reachable state `s` (`M.stateDist ℓ t s ≠ 0`), along every transition of positive probability (pulled arm
`a`, next state `s'`):
- `κ·(Z (t+1) s' − Z t s) ≤ 1`. This is an upper bound only: increments may be arbitrarily negative.
- `v t s ≤ V (t+1) s' − V t s`, so V accumulates at least the predictable amount `v t s`.

Suppose also that, from `s`:
- the conditional mean of the increment is ≤ 0 (`stepExp … ≤ 0`);
- the conditional second moment of the increment is ≤ `v t s`;

and that `Z 0 s − κ V 0 s ≤ c` on the support of the initial law. Then for every real `x`:

  `probGe M ℓ T (fun s => Z T s − κ·V T s) (c + x/κ) ≤ exp(−x)`.

`Pool.P0039.freedman_delta` is the same with `x = log(1/δ)`: `P(Z_T − κV_T ≥ c + log(1/δ)/κ) ≤ δ`.

**Why it matters.** Importance-weighted estimates with adaptive (predictable) sampling rates have one-sided bounded
increments. Take ℓ̂ = ℓ·1[probed]/r. The underestimation process Z = Σ(ℓ − ℓ̂) has increments ≤ 1, but its conditional
variance ℓ²(1/r − 1) is large when r is small. P0023's Azuma needs |increments| ≤ 1 and gives √T-type widths. This lemma
gives widths in terms of the accumulated predictable variance V. This is the estimate-versus-truth bridge that P0033's
probing-cost bookkeeping and P0024 gap 2 need. Choosing κ by a union over a geometric grid, to get the usual
√(V log) + log width, is left to the user.

**Proof.** `W := κ(Z − κV)`. At each step, `exp(κD) ≤ 1 + κD + κ²D²` for `κD ≤ 1` (`Pool.P0023.sum_exp_le`). With the
mean and variance conditions and `ΔV ≥ v`, this gives `stepExp(exp W(t+1)) ≤ exp W(t)` on reachable states.
`Pool.P0023.expect_exp_le` then gives `E exp W_T ≤ E exp W_0 ≤ e^{κc}`. Finally, Markov's inequality
(`Pool.P0023.probGe_le_expect_exp`) gives the bound.

**Tests** (`Pool/P0039/Tests.lean`): `Pool.P0039.freedman_nonvacuous` shows the hypotheses are satisfiable by a machine
with genuine randomness. The machine is a one-step random walk from 0 to ±1 with a fair coin, with absorbing ±1.
Z is the value, so its increments have mean 0 and can be positive (+1). The instance uses v = 1, V t = t, κ = 1/2.


## Issues and discussion
(no issues)

## Panel 1 (first): final votes
- Reviewer A: accept — All three reviews independently re-derived the one-sided Freedman/Bernstein supermartingale argument and checked support restrictions, degenerate cases, the δ-form and the description; I read the full proof myself in step 1. The one point nobody pressed hard: the test exercises only deterministic V and is informative mainly at T = 1 (reviewer B). That is documented as a satisfiability check, which is all a lemma PR needs. The δ ≤ 1 docstring/statement mismatch (C) is in the safe direction. No defect.
- Reviewer B: accept — All three reviews independently confirmed the same points: the mathematics of the fixed-κ Freedman bound, the support-restricted hypotheses, the degenerate cases, satisfiability by a genuinely random machine, and an exact match between description and Lean. One gap remained: whether the one-sided bound e^y ≤ 1+y+y² is safe for very negative increments. It is used through the kernel-checked P0023.sum_exp_le, and it holds for all y ≤ 1 (for y ≤ 0, e^y ≤ 1 ≤ 1+y+y² since y² ≥ −y·(1) when y ≤ −1, and directly on [−1,1]), so arbitrarily negative increments are fine. No defect found.
- Reviewer C: accept — The three reviews independently re-derived the exponential-supermartingale argument, checked that the hypotheses are restricted exactly to reachable states and transitions, checked the degenerate cases T = 0, x ≤ 0 and δ ≥ 1, and matched the PR.md against the gate-printed statements. Points not fully covered: Reviewer B's explicit T = 1, x = 1/8 computation shows that the conclusion is non-trivial (probability 1/2 < e^{−1/8}) on the test machine, which closes the 'trivially true' worry I had only argued informally. The remaining unexercised aspect (V that is adaptive rather than deterministic in the test) is a weakness of the test, not of the statement, since the statement is kernel-checked for arbitrary predictable v. No defect found.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands