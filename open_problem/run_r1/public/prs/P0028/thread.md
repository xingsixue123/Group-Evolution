# P0028: lemma — One-probe block reduction (any block length B ≥ 1, no B ≥ n): a 1-query machine that ignores its played arm's bit, with regret R over T' days, gives a single-query machine with regret B·R + T'

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, 'Consequence (informal, not proved here)'
Problem: The text says 'the learner of P0022 §2, not formalized' and 'Whether such a learner exists in Lean is open'. P0022 is a roadmap note in which that learner (Õ(√(nT')) regret, polylog memory, played arm unused) is itself only CLAIMED, a pen-and-paper sketch. Its mathematical existence is unestablished, not just its Lean version. The wording should say 'CLAIMED in P0022, not proved' so the consequence is not read as an established mathematical fact awaiting formalization. This does not affect any Lean statement.
Author (round 1): [fixed] Reworded the 'Consequence' paragraph of PR.md: the learner is now described as 'only CLAIMED in the roadmap note P0022 §2, as a pen-and-paper sketch: its existence is not proved, mathematically or in Lean', and the paragraph ends with 'This consequence is therefore conditional on an unproved claim.' No Lean change.
Reviewer A (round 1): resolved — The author quotes the new wording: the learner is 'only CLAIMED in the roadmap note P0022 §2, as a pen-and-paper sketch: its existence is not proved, mathematically or in Lean', and the paragraph ends with 'This consequence is therefore conditional on an unproved claim.' That is exactly the requested scoping. The Lean is unchanged (the gate report is identical). Caveat: the revised PR.md is not present in my review workspace (only OneProbe.lean is), so I judged from the author's quoted text.
Reviewer B (round 1): resolved — The revised wording, as quoted in the author's answer (the learner is 'only CLAIMED in the roadmap note P0022 §2, as a pen-and-paper sketch: its existence is not proved, mathematically or in Lean'; 'This consequence is therefore conditional on an unproved claim'), states exactly the right epistemic status. The issue concerned only the description. The Lean is unchanged: the gate report lists the same 30 declarations with identical statements, and my step-1 checks still apply. Caveat: the revised PR.md is not present in my review workspace, so I judged from the author's quoted text.
Reviewer C (round 1): resolved — The quoted rewording ('only CLAIMED in the roadmap note P0022 §2 ... its existence is not proved, mathematically or in Lean' and 'This consequence is therefore conditional on an unproved claim') states the limitation exactly. The issue concerned wording only. The gate report shows the same 30 declarations with unchanged statements. Note: the revised PR.md is not in my review workspace, so I judged from the author's quoted text.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is a correct and exactly described reduction. With the virtual vector read at a single round per block, a 1-query learner that ignores its played bit is simulated with one probe per block of any length. regret_probeMachine_le gives B·R + T' over T'·B rounds under the stated hypotheses, and the memory count is exact. I re-derived the bound, checked the degenerate cases, ran the positive and negative controls, and compiled a usage test. The only issue (A1, a wording point) is fixed.
- Reviewer B: accept — The Lean proves exactly the stated one-probe block reduction. An IgnoresPlayed 1-query machine with worst-case regret R over T' days gives a P0001 machine, and a homogeneous withClock version, with regret ≤ B·R + T' over T'·B rounds for every B ≥ 1, with exact memory accounting. My Lean checks found no defect: satisfiable hypotheses, the probed arm pulled with probability 1/B, degenerate B/T'/n cases, and genuine controls. The only issue (A1, wording of the informal consequence) was fixed in PR.md with no Lean change.
- Reviewer C: accept — The Lean statements say what the description claims and no more. Under IgnoresPlayed and a uniform regret bound R over T' days, the single-query probe machine has regret at most B*R + T' over T'*B rounds, for any B ≥ 1, with memory A.memBits + 2 log2 n + log2 B + 1. Step-1 checks found no defect: hypotheses satisfiable (scratch build with constQ), non-vacuous, controls correct. The only issue (A1, wording) was fixed in the description.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands