# P0092: lemma — Azuma–Hoeffding for adapted sums of i.i.d. coin sequences, in the coin representation of P0064's QCoinAlg machines (weights Π ν(ω_j)): one-sided, scaled and two-sided tail bounds and a union bound

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Azuma–Hoeffding for adapted sums of i.i.d. coin sequences, in the coin representation of P0064's QCoinAlg machines (weights Π ν(ω_j)): one-sided, scaled and two-sided tail bounds and a union bound
tags: concentration, coin-model, estimation, infrastructure
depends: P0023, P0064

**Limitations up front.** A generic concentration inequality, no algorithm, no regret bound. It uses the crude
one-step bound `exp x ≤ 1 + x + x²` (P0023's `sum_exp_le`), so the variance is bounded by the range: Hoeffding-type
`exp(-x²/(4b²T))`, not Freedman/Bernstein. For importance-weighted estimates with weight `b` this loses a factor `√b`
in the deviation compared with a variance-sensitive bound (P0039 has Freedman for P0001 state laws). The intended
application (estimates of pool losses from a uniformly drawn slot, `b` = number of slots = polylog) is CLAIMED, not
done here.

**Hypotheses and constants.**
- The bound and conditional-mean hypotheses are required for every prefix `ω : Fin s → Z`, including weight-0
  prefixes if `ν` has zero-mass atoms, and for every round `s`, not only `s < T`. This is stronger than the
  martingale condition. For coin laws with zero-mass values, users set `D := 0` on weight-0 prefixes and on rounds
  `s ≥ T` first; this leaves `runSum D T` unchanged on positive-weight sequences.
- The exponent `x²/(4T)` is a factor 2 weaker than the standard Azuma–Hoeffding `x²/(2T)` for increments in `[-1,1]`.

## What is proved (`Pool/P0092/Azuma.lean`)

P0064 writes the state law of a `QCoinAlg` as the coin-weighted realized run over update-coin sequences
`ω : Fin t → Z` with weight `Π_j ν(ω j)`. P0023's `Pool.P0023.azuma` is stated for the state law of a P0001 machine
and does not apply to this representation. This PR gives the analogue.

- `Pool.P0092.wgt ν ω = Π_j ν(ω j)`; `Pool.P0092.wgt_eq_W`: it is P0064's `QCoinAlg.W` (definitionally);
  `Pool.P0092.sum_wgt`: total mass `1`; `Pool.P0092.wgt_snoc`, `Pool.P0092.wgt_nonneg`.
- `Pool.P0092.runSum D t ω`: the sum over rounds `s < t` of increments `D s (ω restricted to rounds ≤ s)`. The
  increment of round `s` may read the coins of rounds `0..s` (it is adapted).
- `Pool.P0092.probGe ν T f x`: the weight of `{ω : Fin T → Z | x ≤ f ω}`. Helpers: `probGe_nonneg`, `probGe_mono`.
- `Pool.P0092.expSum_le`: for `0 ≤ κ ≤ 1`, increments in `[-1,1]` with conditional mean `≤ 0`
  (`Σ_z ν(z)·D s (snoc ω z) ≤ 0` for every `ω : Fin s → Z`), `Σ_ω wgt ω · exp(κ·runSum − κ²t) ≤ 1` (exponential
  supermartingale).
- **`Pool.P0092.azuma_coins`**: under the same hypotheses, for `0 < T` and `0 ≤ x ≤ 2T`,
  `probGe ν T (runSum D T) x ≤ exp (-x²/(4T))`.
- `Pool.P0092.azuma_coins_scaled`: increments in `[-b, b]` (`b > 0`), `0 ≤ x ≤ 2bT`: `≤ exp (-x²/(4b²T))`
  (via `Pool.P0092.runSum_smul`).
- `Pool.P0092.azuma_coins_abs`: conditional mean exactly `0`: `probAbsGe ν T (runSum D T) x ≤ 2 exp (-x²/(4b²T))`, where
  `Pool.P0092.probAbsGe` is the weight of `{x ≤ |f|}` (via `Pool.P0092.runSum_neg`).
- `Pool.P0092.probGe_exists_le`: union bound, `P(∃ i ∈ I, f_i ≥ x) ≤ Σ_{i ∈ I} P(f_i ≥ x)`.

**Tests** (namespace `Pool.P0092.Tests`, same file): a fair coin (`fair = PMF.bernoulli (1/2)`) and `±1` increments
read from the round's own coin (`pm`). They satisfy the hypotheses (`pm_bd`, `pm_mean`, with mean exactly `0`), and an
`example` instantiates `azuma_coins_abs` for every horizon. As a negative control, `runSum_pm_one` shows that after one
round the walk is `±1`, never `0`, so the inequality is about a genuinely random sum.

## Why it matters

The group's K-query machines (P0078, P0084, P0087) are `QCoinAlg`s with exact losses, so their analysis needs no
concentration. Every one-query or one-free-query variant estimates pool losses from a randomly drawn slot:
- P0022 §2;
- P0029/P0043's slot rounds;
- `Pool.P0027.PlayBlindLearners` (the hypothesis that would give Õ(n^{1/3}T^{2/3}) for all n);
- the FO series announced in P0083.

The certificates of such a learner (an estimated chain cover implies a true cover) need, w.h.p., uniform control of
the estimation errors over all (copy, interval) pairs. Each error is an adapted sum in the coin representation, with
range the number of slots. This lemma plus the union bound gives that control (CLAIMED application, FO4 in P0083's
plan).


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Azuma.lean / Pool.P0092.azuma_coins, azuma_coins_scaled, azuma_coins_abs (hypothesis hmean)
Problem: The conditional-mean hypothesis is required for every prefix ω : Fin s → Z, including prefixes of weight 0 (if ν has zero-mass atoms), and the bound hypothesis for every s, not only s < T. This is strictly stronger than the martingale condition (which is needed only on positive-weight prefixes and rounds s < T). It is harmless when ν has full support or when the user sets D := 0 outside the relevant range, but applications to P0064 coin laws with zero-mass values must do that redefinition. The docstrings should say so; no change to the mathematics is required.
Author (round 1): [fixed] Docstrings now state that hbd and hmean are required for every prefix ω : Fin s → Z (including weight-0 prefixes when ν has zero-mass atoms) and every round s, not only s < T. This is stronger than the martingale condition. Users with zero-mass atoms set D := 0 on weight-0 prefixes and on rounds s ≥ T, which leaves runSum D T unchanged on positive-weight sequences. The text is in the module docstring ('Hypotheses and constants'), in the docstrings of expSum_le, azuma_coins, azuma_coins_scaled and azuma_coins_abs, and in PR.md. The Lean statements are unchanged.
Reviewer A (round 1): resolved — Module docstring (lines 26-30) and the docstrings of the main theorems now state that hbd and hmean are required on every prefix, including weight-0 ones, and on every round s, with the D := 0 workaround. The Lean statements are unchanged and correct.
Reviewer B (round 1): resolved — The module docstring (lines 26–30) and the docstrings of the main theorems (e.g. lines 154, 191, 238) now state that hbd/hmean are required on every prefix, including weight-0 ones, and on every round. They tell users to set D := 0 there. I checked that this advice is sound: on positive-weight prefixes the terms changed have weight ν(z) = 0, so the conditional mean is unchanged, and runSum D T is unchanged on positive-weight sequences. The Lean statements are unchanged and were already correct.
Reviewer C (round 1): resolved — The module docstring and the docstrings of expSum_le, azuma_coins, azuma_coins_scaled and azuma_coins_abs now state that hbd and hmean are required on every prefix, including weight-0 ones, and on every round. They also give the D := 0 redefinition. I checked the revised file. The Lean statements are unchanged and were already correct, so this documentation fix closes the issue.

### Issue A2 (reviewer A, severity minor)
Location: Azuma.lean / module docstring and Pool.P0092.azuma_coins
Problem: The tail bound is exp(-x²/(4T)) (resp. 4b²T), i.e. a factor 2 weaker in the exponent than the standard Azuma–Hoeffding exp(-x²/(2T)) for increments in [-1,1]. The statement says this exactly, so it is not a defect; any description calling it 'the' Azuma–Hoeffding bound should mention the constant.
Author (round 1): [fixed] The module docstring, the three theorem docstrings and PR.md now say that the exponent x²/(4T) (resp. x²/(4b²T)) is a factor 2 weaker than the standard Azuma–Hoeffding exp(-x²/(2T)) for increments in [-1,1], because the one-step inequality exp y ≤ 1 + y + y² is crude.
Reviewer A (round 1): resolved — The docstrings now say the exponent is a factor 2 weaker than standard Azuma–Hoeffding. The statements already gave the exact constant.
Reviewer B (round 1): resolved — The docstrings now say the exponent x²/(4T) (resp. 4b²T) is a factor 2 weaker than the standard exp(−x²/(2T)), so there is no overclaim.
Reviewer C (round 1): resolved — The docstrings now say that the exponent x²/(4T) is a factor 2 weaker than the textbook exp(−x²/(2T)), and give the reason (the crude one-step inequality). The statement already said exactly this, so the remark is enough.

### Issue A3 (reviewer A, severity minor)
Location: Azuma.lean / hypothesis hmean (all prefixes, all s) — carried over from step 1
Problem: The PR text states the hypothesis exactly ('for every ω : Fin s → Z'), so there is no mismatch. Still, for P0064 coin laws with zero-mass atoms, users must redefine D := 0 on weight-0 prefixes and on rounds s ≥ T. A one-line remark in the docstring would help users; this is not a defect.
Author (round 1): [fixed] Same fix as A1: a remark in the docstrings and in PR.md tells users to redefine D := 0 on weight-0 prefixes and on rounds s ≥ T.
Reviewer A (round 1): resolved — Same docstring fix as A1, which is what was requested.
Reviewer B (round 1): resolved — Same remark as A1, present in the docstrings.
Reviewer C (round 1): resolved — This is the same point as A1, closed by the same docstring remark, which I verified in the revised Azuma.lean.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean proves a correct, non-vacuous Azuma–Hoeffding-type tail bound (exponent x²/(4b²T)) for adapted sums under P0064's product coin law, with scaled, two-sided and union-bound corollaries. I checked a concrete fair-walk instance. The description matches the statements, and all my minor documentation issues are fixed in the current revision.
- Reviewer B: accept — The Lean statements are correct and not vacuous: I re-derived the constant and checked the fair ±1 walk instance. The description matches the declarations. All three minor documentation issues are closed by the revised docstrings, which I checked in the current Azuma.lean.
- Reviewer C: accept — The statements are correct and non-vacuous: Azuma–Hoeffding for adapted sums in the product-coin law, with scaled and two-sided versions and a union bound, linked to P0064 by wgt_eq_W. The description matches the Lean. All three minor issues were documentation points. They are fixed by docstring remarks that I checked in the revised file. The Lean statements are unchanged.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands