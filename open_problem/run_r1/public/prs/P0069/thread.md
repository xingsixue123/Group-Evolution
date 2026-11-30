# P0069: lemma — Restarts for P0001 machines (seq/chain: per-epoch regret is subadditive) and an anytime doubling EXP3, homogeneous, with regret ≤ (2+√2)C√m for every prefix m ≤ T (C = O(√(n log n))); with P0055 this gives Sub(EXP3) regret ≤ (2+√2)C√(T/γ)

Status: merged; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: Restarts for P0001 machines (seq/chain: per-epoch regret is subadditive) and an anytime doubling EXP3, homogeneous, with regret ≤ (2+√2)C√m for every prefix m ≤ T (C = O(√(n log n))); with P0055 this gives Sub(EXP3) regret ≤ (2+√2)C√(T/γ)
tags: infrastructure, restart, exp3, upper-bound, boosting
depends: P0001, P0018, P0055, P0067

**Limitations up front.** This is infrastructure. It proves no new rate for the open problem.
- The anytime machine stores n EXP3 counters, so it uses O(n log(nT)) bits, as P0018's machine does. It is meant as a base
  learner over a polylog number of arms or meta-arms, for example in the boosting recursion of P0020/P0043. It is not a
  polylog-memory algorithm for n arms.
- The doubling trick and the subadditivity of regret over restarts are textbook. The contribution is that they are
  kernel-checked for P0001 machines, with an explicit constant and an explicit memory count.

## What is proved (`Pool/P0069/Restart.lean`)

**Restart of one machine after another.**
- `Pool.P0069.seq A B L` plays A on the rounds t < L. From round L on it plays a fresh copy of B, started from `B.init`,
  on the shifted sequence `Pool.P0069.shift ℓ L = fun t ↦ ℓ (t + L)`. Its state type is `A.State ⊕ B.State`
  (`Pool.P0069.card_seq`).
- `Pool.P0069.stateDist_seq_lt` and `Pool.P0069.stateDist_seq_ge` give the state law exactly: A's law before the switch,
  and B's law on the shifted sequence after it. `Pool.P0069.expLoss_seq_lt` and `Pool.P0069.expLoss_seq_ge` do the same
  for the expected loss per round.
- `Pool.P0069.regret_seq_of_le`: for m ≤ L, `regret (seq A B L) ℓ m = regret A ℓ m`.
- `Pool.P0069.regret_seq_le` (for n ≥ 1):
  `regret (seq A B L) ℓ (L + m) ≤ regret A ℓ L + regret B (shift ℓ L) m`.
  The proof uses `Pool.P0069.cumLoss_add` and `Pool.P0069.bestLoss_add_le`: the best arm over L + m rounds is no better
  than the best arm over each part.

**Chains of epochs.**
- `Pool.P0069.chain E len r k` runs `E k` for `len k` rounds, then `E (k+1)` for `len (k+1)` rounds, and so on. The last
  machine, `E (k+r)`, runs forever. Each machine starts fresh. `Pool.P0069.card_chain`: its state count is the sum of
  the epochs' state counts.
- `Pool.P0069.regret_chain_le`. Assume every `E j` has regret ≤ `b j` on **every prefix** of at most `len j` rounds,
  with `b j ≥ 0`. Then for every m ≤ total length, the chain's regret over m rounds is at most the sum of `b j` over
  the epochs that start before round m (`Pool.P0069.start` is the start of an epoch).

**Anytime EXP3 by doubling.**
- `Pool.P0069.anytimeExp3 n T` is `chain (dblE n) (fun j ↦ 2^j) (Nat.log 2 T) 0`, wrapped with P0001's `withClock T`.
  Here `Pool.P0069.dblE n j` is P0018's `exp3M n (2^j)`. The machine is homogeneous
  (`Pool.P0069.anytimeExp3_isHomogeneous`).
- `Pool.P0069.anytimeExp3_regret_le`: for every loss sequence ℓ and **every** m ≤ T,
  `regret (anytimeExp3 n T) ℓ m ≤ (2 + √2) · C · √m`, where
  `C = Pool.P0069.dblC n = (3/2)√(2(1 + log n)(2n + 1)) + 1/2`.
  - The per-epoch bound (`Pool.P0069.dbl_epoch_le`) is P0067's prefix bound `exp3M_regret_prefix_sqrt` at horizon 2^j.
  - The epochs are summed with `regret_chain_le`.
  - The geometric sum is `Pool.P0069.sum_sqrt_pow_le`: Σ_{j≤J} √(2^j) ≤ (2+√2)√(2^J).
- `Pool.P0069.anytimeExp3_memBits_le`: for 1 ≤ T, `memBits ≤ n·log₂(Kcap n T + 1) + 2·log₂(T + 1)`. That is P0018's
  memory at horizon T (`Pool.P0018.Kcap`), plus log₂ of the number of epochs, plus the clock.

**Use with subsampled play (P0055).**
- `Pool.P0069.regret_Sub_anytimeExp3_le`: for 0 < γ ≤ 1,
  `regret (Sub (anytimeExp3 n T) γ) ℓ T ≤ (2 + √2) · C · √(T/γ)`.
  This discharges the anytime hypothesis of `Pool.P0055.regret_Sub_le_sqrt`, which P0055 lists as missing from the pool.
- Comparison with P0067 (merged): `Pool.P0067.regret_Sub_exp3M` subsamples a *fixed-horizon* EXP3. Its bound has a
  binomial-tail term T·e^{−x}, and it is of order √(nT/γ) only when the inner horizon is tuned to H + 1 ≈ 2(γT + x).
  The bound here has no tail term and no tuning to γ, and it holds for every γ. Both are fine for the boosting
  bookkeeping. This one is simpler to plug in.

## Tests (`Pool/P0069/Tests.lean`)
- Positive control, tightness of `regret_seq_le`. On P0001's `ℓbad0` (arm 0 always loses, arm 1 never),
  `Pool.P0069.zeroThenOne L` = "arm 0 for L rounds, then arm 1" has regret exactly L over L + m rounds
  (`Pool.P0069.zeroThenOne_regret`). The right-hand side of `regret_seq_le` also equals L + 0 (an `example`).
- Negative control: for L ≥ 1 that regret is not 0.
- Edge case L = 0: `seq A B 0` behaves as B from round 0.
- The anytime theorem is instantiated at n = 2, T = 100. Its bound is attained (= 0) at m = 0.

## Why it matters
- Restarts are used throughout the pool designs: per-epoch learners (PR23, P0045's C8), BCC/P0015-style blocks, and the
  recursive instance A′ of the boosting notes P0020/P0043/P0055. `regret_seq_le` and `regret_chain_le` are the generic
  accounting for "restart a learner at epoch boundaries" on P0001 machines.
- `anytimeExp3` is a homogeneous base learner with one constant for all prefixes. That is exactly the hypothesis shape
  of P0055's recursion.


## Issues and discussion
(no issues)

## Panel 1 (first): final votes
- Reviewer A: accept — All three reviews independently checked the restart semantics (including L = 0 and the switch round), the direction of the subadditivity via bestLoss_add_le, the coverage and per-epoch horizons of the doubling chain, homogeneity through withClock and its interplay with P0055's Sub (the clock counts updates, at most T), and the linear-in-n memory limitation, which the description states up front. The one point less explicitly attacked, whether Sub's use of act 0 / next 0 is compatible with the clocked chain, is covered: withClock makes act and next independent of t, with the clock stored in the state. No defect found.
- Reviewer B: accept — All three reviews independently checked the restart semantics (fresh B, time shifted by L, L = 0), the direction of the subadditivity, the coverage of the doubling epochs, homogeneity with P0055's Sub, and the memory bound. They also matched the description to the gate statements. Two points I had not emphasised were covered by others: the n = 2 non-vacuity threshold, and that the clock saturation at T is harmless inside Sub because Sub advances the clock only on updates (≤ T over T rounds). No defect stands; the limitations (textbook results, O(n log nT) memory) are stated up front.
- Reviewer C: accept — The three blind reviews independently checked seq's switch semantics (including L = 0), the direction of the bestLoss subadditivity, regret_chain_le's quantifiers and coverage, doubling coverage up to T, homogeneity and its fit with P0055's Sub (whose clock counts updates), the linear-in-n memory bound, and the P0067 comparison. One thing was left unattacked: whether the epoch EXP3s' own time-indexing interacts badly with restarts. It is handled by seq's t − L shift together with stateDist_seq_ge, which states the exact state law. No defect found. The description matches the Lean and states its limitations.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands