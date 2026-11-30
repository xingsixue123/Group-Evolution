# P0106: lemma — Memory threshold (folklore, far below polylog): every P0001 machine with at most log₂ n − 1 bits (≤ n/2 states) has regret ≥ T/2 on a one-good-arm sequence, for every T; more precisely regret ≥ T·(1 − |State|/n); the first memory-dependent lower bound in the pool, NOT a polylog-memory lower bound

Status: merged; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: Memory threshold (folklore, far below polylog): every P0001 machine with at most log₂ n − 1 bits (≤ n/2 states) has regret ≥ T/2 on a one-good-arm sequence, for every T; more precisely regret ≥ T·(1 − |State|/n); the first memory-dependent lower bound in the pool, NOT a polylog-memory lower bound
tags: lower-bound, memory
depends: P0001, P0021

**Limitations up front.**
- This is a folklore observation, not new mathematics. It concerns memory **below log₂ n bits** (not enough to store
  one arm index). It says nothing about polylog memory and does not touch the open problem.
- Its purpose: it is the first kernel-checked statement in the pool where the regret lower bound depends on
  `memBits` (P0044's bound holds for any memory). It shows that the memory budget of P0001's model has teeth at
  the trivial end, including for machines that use P0001's free clock.

## What is proved (`Pool/P0106/MemThreshold.lean`)

- `Pool.P0106.oneGood j`: the loss sequence in which arm `j` has loss `0` and every other arm loss `1`, at every round.
  `Pool.P0106.bestLoss_oneGood`: its best loss in hindsight is `0`.
- `Pool.P0106.expLoss_oneGood`: on `oneGood j`, the expected loss at round `t` is `1 − P(arm j at t)`.
- `Pool.P0106.armDist_le_sum_act`: for any loss sequence, `P(arm j at t) ≤ Σ_s act t s j` (the state law is at most
  1 on each state).
- `Pool.P0106.sum_armDist_oneGood_le`: summed over the good arm `j`, the chances `P_{oneGood j}(arm j at t)` are at most
  `|State|`. The key point is that the bound `Σ_s act t s j` does not depend on the instance, and summing it over `j`
  gives `|State|`.
- `Pool.P0106.sum_regret_oneGood_ge`: `T·(n − |State|) ≤ Σ_j regret M (oneGood j) T`.
- `Pool.P0106.exists_regret_ge`: for `n ≥ 1` (`NeZero n`), every machine `M` and every `T`, there is `ℓ` with
  `T·(1 − |State|/n) ≤ regret M ℓ T`.
- `Pool.P0106.exists_regret_ge_half`: if `M.memBits ≤ log₂ n − 1`, then there is `ℓ` with `T/2 ≤ regret M ℓ T`.

All statements hold for P0001 machines with time-dependent kernels (free clock) and any initial law.

## Tests (`Pool/P0106/Tests.lean`)

- Non-vacuity: P0021's one-state `trivialMachine 2` satisfies the memory hypothesis (`0 ≤ log₂ 2 − 1`), so
  `exists_regret_ge_half` applies to it.
- The instance is as described (`oneGood 1` at arm 1 is `false`, at arm 0 is `true`; best loss `0`).
- Negative control: with `|State| ≥ n` the bound `T·(1 − |State|/n)` is `≤ 0`, so it says nothing. That is expected on this
  instance: a machine with `n` states (the index of the current candidate) that tries the arms in turn until it sees
  loss `0` has regret `< n` on every `oneGood j`. So for this family the threshold is at about `log₂ n` bits. This
  remark is not formalized.


## Issues and discussion
(no issues)

## Panel 1 (first): final votes
- Reviewer A: accept — All three reviews independently re-derived the key inequality Σ_j P_{oneGood j}(pull j) ≤ |State| and checked the smallest cases (n = 1 vacuous, n = 2 satisfiable), the free clock, and the description bullets. My own scratch instantiation compiled. One point nobody stated explicitly: for odd n, 'n/2 states' in the title is real division, which matches the hcard step (|State| ≤ n/2 in ℝ), so there is no rounding overclaim. No defect found; the scope (folklore, below log₂ n bits, not polylog) is stated up front.
- Reviewer B: accept — All three reviewers independently re-derived the core inequality and checked the degenerate cases (n = 1, T = 0, |State| ≥ n), non-vacuity (n = 2 one-state test), the free-clock claim and the 'first memory-dependent lower bound' claim against INDEX. I looked again at the one claim the blind reviews checked least: the unformalized remark that an n-state sweep machine has regret < n on oneGood. Starting at arm 0 and moving on after each loss, it loses exactly j < n times on oneGood j. The remark is correct and is labelled as unformalized. No defect stands. The description matches the Lean and states its limited scope up front.
- Reviewer C: accept — All three reviews independently re-derived the core inequality, checked n = 1 and T = 0, satisfiability at n = 2, the bit-to-state conversion and every description bullet against the gate statements, and found the bound genuinely memory-dependent (vacuous exactly at |State| >= n). The one point nobody stressed is that the witness sequence depends on T and on the machine; that is the correct quantifier order for an oblivious lower bound (forall M, forall T, exists l), and the title says 'for every T' accordingly. No defect remains, and the scope (folklore, sub-logarithmic memory, not polylog) is stated up front.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands