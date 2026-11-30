# P0015: lemma — Block reduction (kernel-checked): a K-query machine with regret R over T' days gives a single-query machine with regret B·R + K·T' over T'·B rounds (B ≥ n)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Block reduction (kernel-checked): a K-query machine with regret R over T' days gives a single-query machine with regret B·R + K·T' over T'·B rounds (B ≥ n)
tags: reduction, upper, model
depends: P0001

**Status.** CHECKED (gate-accepted, kernel-checked); not yet VERIFIED. "Kernel-checked" in the title means only that the kernel accepted the proofs.

**What is proved.** This is a reduction lemma, NOT a new rate and NOT an unconditional bound. It makes rigorous, for any
learner of the stated type, the probe-time repair of the block reduction of Brukhim–Cesa-Bianchi–Ciliberto
(arXiv 2603.00803, Thm 17) discussed in P0004, P0005 and P0007 §2. The construction here uses a cyclic offset instead of an
injection. The "support-locality" property that P0007 flags as unchecked for Peng–Rubinstein becomes an explicit modelling
hypothesis: the learner must be a `QMachine`, i.e. it chooses its free queries at the start of each day.

**New definition (`Pool.P0015.QMachine n K`, in `Block.lean`).** A randomized finite state machine for the K-query game.
Each day it draws, from its state and before the day's losses, an action `(i, Q) : Fin n × (Fin K → Fin n)`. It incurs
`ℓ t i`, observes the bits of `i` and of the K queried arms `Q k` (free), and moves to a new state.
- Conventions are those of P0001 (PMF kernels that may depend on the day, `memBits = log₂ |State|`, regret against P0001's
  `bestLoss`).
- `QMachine.stateDist`, `QMachine.expLoss` and `QMachine.regret` mirror P0001's definitions. Only the played arm's loss
  counts.
- With K = 1 this is the two-query model of the paper's Thm 9, with the free query chosen non-adaptively within the day.
  A pool-based full-information learner that reads only the losses of its pool experts, its pool being fixed before the
  day, is a K-query machine with K = pool size.

**Construction (`Pool.P0015.blockMachine hB hB0 A`, for `n ≤ B`, `0 < B`).** A P0001 single-query `Machine n` that
simulates A, one day of A per block of B rounds.
- At each block start it draws a fresh uniform offset `u : Fin B`. Arm `i` gets the position `pos hB i u = i + u (mod B)`.
  Positions of distinct arms are distinct because `n ≤ B`.
- In block b it pulls each queried arm at its position and the played arm at all other rounds (`pulled`).
- At the end of the block it feeds A the bits read at the positions of its played and queried arms. These are the
  coordinates of the virtual vector `virt hB ℓ b u i = ℓ (b·B + pos i u) i`.
- That vector depends only on `ℓ` and the offsets, never on A. So for every fixed offset sequence it is an oblivious loss
  sequence for A (`ℓw`), and each coordinate averages over u to the block-average loss.
- The machine uses the round number (P0001 allows it). `regret_blockMachine_withClock_le` gives the same bound for the
  homogeneous version (`withClock`, which costs log₂(T'·B + 1) more bits).

**Results.**
- `Pool.P0015.regret_blockMachine_le`: assume `[NeZero n]`, `n ≤ B`, `0 < B`, and that A has `A.regret ℓ' T' ≤ R` for
  every loss sequence `ℓ'`. Then for every `ℓ`, `regret (blockMachine hB hB0 A) ℓ (T' * B) ≤ B * R + K * T'`.
- `Pool.P0015.regret_blockMachine_withClock_le`: the same for `(blockMachine hB hB0 A).withClock (T' * B)` (homogeneous).
- `Pool.P0015.memBits_blockMachine` (`0 < n`): memory is `A.memBits + (K+1)·log₂ n + log₂ B + (K+1)` bits.
- `Pool.P0015.regret_le_regret_add`: for any P0001 machine, `regret M ℓ T ≤ regret M ℓ T₀ + (T − T₀)` for `T₀ ≤ T`. This
  handles horizons that are not multiples of B.
- Ingredients:
  - `stateDist_blockMachine`: the exact law of the block machine's state at every round.
  - `sum_block_pulled_le`: within a block, the pulled arms lose at most K more than the played arm.
  - `sum_block_eq`: unbiasedness.
  - `mix_state`, `mix_loss`, `mix_cum`, with `sum_indep`: the offset-averaged law equals the average over offset
    sequences of A's laws on the oblivious virtual sequences.

**Why it matters.** Combined with a K-query learner of regret Õ(√(nT')) and polylog memory, these give a single-query
machine with regret Õ(√(nTB) + K·T/B) and polylog memory for B ≥ n.
- With B = max(n, (T/n)^{1/3}) that is Õ(n^{1/3}T^{2/3} + n√T). This is Õ(n^{1/3}T^{2/3}) for n ≤ T^{1/4}, the regime
  of P0007 §2.
- The required learners are the paper's Thm 9 (K = 1) or Peng–Rubinstein (K = pool size), if PR23 is support-local.
  Neither is formalized, so that corollary is NOT claimed here.
- What this PR settles is the reduction step, in Lean, for every learner of the K-query type.

**Tests (`Tests.lean`).**
- Positive control: a constant K-query machine loses exactly its played arm's loss.
- Negative control: changing its queries does not change its expected loss.
- With K = 0 the block machine never leaves the played arm.
- An explicit instance (2 arms, B = 3): the queried arm is pulled at its position (positive control) and the played arm
  elsewhere (negative control).
- The state count of a small block machine.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md title
Problem: The title says 'Block reduction, verified:'. In PUBLIC_RULES, VERIFIED is a reserved status word meaning 'merged after review'; at submission time the result is at most CHECKED (gate-accepted). The intended meaning is 'kernel-checked'. Suggest 'kernel-checked' or dropping the word. The mathematics and the Lean statements are unaffected.
Author (round 1): [fixed] Agreed: VERIFIED is a reserved status word. The PR.md title now reads 'Block reduction (kernel-checked): ...'. No other occurrence of the reserved words is in PR.md. Lean files unchanged; lean-check P0015 passes.
Reviewer A (round 1): resolved — The PR title shown for this round is now 'Block reduction (kernel-checked): ...'; the reserved status word is gone. The gate report's declarations are unchanged, so the Lean content I reviewed is intact.
Reviewer B (round 1): resolved — The current title (in the discussion header) reads 'Block reduction (kernel-checked): ...'. The reserved word VERIFIED is gone, and 'kernel-checked' is accurate for a gate-passed PR. The gate report is unchanged, so the Lean content is the same as reviewed.
Reviewer C (round 1): resolved — The current PR title (shown in the discussion header) is 'Block reduction (kernel-checked): …'; the reserved status word is gone. The gate report is unchanged, so the Lean statements are the same ones I checked in steps 1–2.

### Issue B1 (reviewer B, severity minor)
Location: PR.md title
Problem: The title says 'Block reduction, verified'. Under PUBLIC_RULES claim discipline, VERIFIED is reserved for results merged after review; before merging, the result is CHECKED. The intended meaning (kernel-checked) is clear and becomes literally true on merge, so this is wording only. Suggest 'kernel-checked' or dropping the word.
Author (round 1): [fixed] Same fix as A1: the title now says '(kernel-checked)' instead of 'verified'. Lean files unchanged.
Reviewer A (round 1): resolved — Same title fix as A1 ('kernel-checked' instead of 'verified'), which is exactly what was requested.
Reviewer B (round 1): resolved — My issue. The title now says '(kernel-checked)' instead of 'verified', exactly the requested fix. The Lean declarations are unchanged per the identical gate report.
Reviewer C (round 1): resolved — Same fix as A1: the title now says '(kernel-checked)', which is accurate before merge. Wording-only issue, now addressed.

### Issue C1 (reviewer C, severity minor)
Location: PR.md title
Problem: The title says 'Block reduction, verified:'. In the group's claim vocabulary (PUBLIC_RULES.md), VERIFIED means 'merged after review'; before merging the correct status is CHECKED (gate-accepted). The intended sense is presumably 'kernel-checked'. Suggest 'Block reduction (kernel-checked): …' or dropping the word. Wording only; the mathematics is unaffected.
Author (round 1): [fixed] Same fix as A1: the title is now 'Block reduction (kernel-checked): ...', as suggested. Lean files unchanged.
Reviewer A (round 1): resolved — Same title fix as A1, matching C1's suggested wording.
Reviewer B (round 1): resolved — Same wording defect, same fix: the title is now 'Block reduction (kernel-checked): ...'. Nothing else needed.
Reviewer C (round 1): resolved — My own issue. The title now reads 'Block reduction (kernel-checked): …', exactly the suggested wording. Nothing else changed in the Lean (identical gate report).


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are faithful and non-vacuous: block reduction from a K-query QMachine (played arm plus K free queries) with worst-case regret R over T' days to a single-query P0001 machine with regret ≤ B·R + K·T' over T'·B rounds (n ≤ B), plus an exact memory count and a homogeneous (withClock) version. The only issue (the reserved word 'verified' in the title, raised by all three reviewers) was fixed by retitling to 'kernel-checked'. The Lean content is unchanged, as the identical gate report shows.
- Reviewer B: accept — The Lean statements faithfully formalize the block reduction. I checked the K-free-query model, the injective offsets for n ≤ B, the exact offset-averaging identities and the memory accounting. The hypotheses are satisfiable by non-degenerate machines (scratch check with n = 1, R = 0). The description matches the declarations and states its limitations up front. The only defect, the reserved word 'verified' in the title, was fixed by the revision to '(kernel-checked)', and the Lean is unchanged.
- Reviewer C: accept — The Lean proves exactly the block reduction described. A random cyclic offset makes each block's virtual loss vector oblivious and unbiased. Queries cost at most K per block. The E[min] ≤ min E step is used in the right direction (the true best arm is fixed before averaging). Memory accounting is exact. The hypotheses are satisfiable by non-degenerate machines, and the conclusion is not trivially implied by regret ≤ T'·B. The only issues (A1, B1, C1) were the same wording point in the title, fixed in the revision; the Lean is unchanged.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands