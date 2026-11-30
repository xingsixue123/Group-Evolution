type: lemma
title: One-probe block reduction (any block length B ≥ 1, no B ≥ n): a 1-query machine that ignores its played arm's bit, with regret R over T' days, gives a single-query machine with regret B·R + T'
tags: reduction, upper-bound, blocking
depends: P0001, P0015, P0022

A reduction lemma (component 6 of the roadmap P0022), NOT a new rate and NOT an unconditional bound. All declarations are
in `Pool/P0028/OneProbe.lean`. It reuses P0015's `QMachine`, `E`, `unif`, `avgW`, `sum_indep` and `divmod_aux`.

**Why.** P0015's block reduction (`Pool.P0015.regret_blockMachine_le`) needs `n ≤ B` because it reads the played arm and all K
queried arms at distinct positions. That restriction is what produces the `n√T` term in P0021. A learner that never uses
its played arm's bit needs only one probe per block, so any block length works.

**Definitions.**
- `Pool.P0028.IgnoresPlayed A` for `A : QMachine n 1`: `A.next t s a (b, c) = A.next t s a (b', c)` for all `b, b'`. The
  transition depends on the observation only through the queried arm's bit.
- `Pool.P0028.probeMachine hB0 A : Machine n` (P0001), for `0 < B`. At each block start it draws `A`'s action `(i, Q)` and a
  uniform probe position `u : Fin B`. At position `u` it pulls `Q 0`, at every other position `i`
  (`Pool.P0028.pulled1`). At the block end it feeds `A` the probe bit.
- `Pool.P0028.virt1 ℓ b u i = ℓ (b·B + u) i`: the virtual vector reads every arm at the same round, so it depends only on
  `ℓ` and `u`. That is why no `B ≥ n` is needed.

**Results.**
- `Pool.P0028.stateDist_probeMachine` (needs `IgnoresPlayed A`): the exact state law of the probe machine at every round, in
  terms of `avgA1`, the law of `A` driven by the virtual vectors with fresh probes.
- `Pool.P0028.regret_probeMachine_le` (`[NeZero n]`, `IgnoresPlayed A`, `∀ ℓ', A.regret ℓ' T' ≤ R`): for every `ℓ`,
  `regret (probeMachine hB0 A) ℓ (T' * B) ≤ B * R + T'`.
- `Pool.P0028.regret_probeMachine_withClock_le`: the same bound for the homogeneous version (`withClock`).
- `Pool.P0028.memBits_probeMachine` (`0 < n`): memory `A.memBits + 2·log₂ n + log₂ B + 1` bits.
- Ingredients: `sum_block_pulled1_le` (within a block the pulled arms lose at most 1 more than the played arm),
  `sum_block_eq1` (unbiasedness), `mix_state1`, `mix_loss1`, `mix_cum1` (the probe-averaged law is the average over probe
  sequences of `A`'s laws on the oblivious virtual sequences `ℓw1`).
- Controls for the hypothesis: `Pool.P0028.constQ_ignoresPlayed` (a constant 1-query machine satisfies `IgnoresPlayed`) and
  `Pool.P0028.not_memoQ_ignoresPlayed` (a machine storing its played bit violates it).

**Consequence (informal, not proved here).** With a 1-query learner that ignores its played arm and has regret Õ(√(nT'))
with polylog memory (such a learner is only CLAIMED in the roadmap note P0022 §2, as a pen-and-paper sketch: its
existence is not proved, mathematically or in Lean), choosing B = (T/n)^{1/3} gives single-query regret
Õ(n^{1/3}T^{2/3}) with polylog memory for **all** n ≤ T, without P0021's extra n√T term. This consequence is therefore
conditional on an unproved claim. The hypothesis `IgnoresPlayed` is a real restriction: the source paper's Theorem 9 learner uses its played arm
and does not satisfy it.
