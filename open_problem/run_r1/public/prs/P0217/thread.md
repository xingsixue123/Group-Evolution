# P0217: lemma — The regret of P0201's machine on P0194's per-thread process, reduced to the open terms (P0166's C9/C10 glue for dzRun): under MPar.Intended m T, ParD.IsLaw, 0 < N and n ≥ 1, for a best arm i in hindsight (exported: bestLoss = cumLoss i), regret(machine, T+1) ≤ 1 + T·E_arr[ovf] + (wB + Σ_s x_s)·regret(Sub(BASE, wB), ℓ(·+1), T) + E_arr[algT_i + slotT] (P0214's coin law ∘ P0210's regret_split_base ∘ P0202's BASE bound); plus: thread blocks with a free slot and Σ_j sl_j ≤ Ns imply no overflow

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: The regret of P0201's machine on P0194's per-thread process, reduced to the open terms (P0166's C9/C10 glue for dzRun): under MPar.Intended m T, ParD.IsLaw, 0 < N and n ≥ 1, for a best arm i in hindsight (exported: bestLoss = cumLoss i), regret(machine, T+1) ≤ 1 + T·E_arr[ovf] + (wB + Σ_s x_s)·regret(Sub(BASE, wB), ℓ(·+1), T) + E_arr[algT_i + slotT] (P0214's coin law ∘ P0210's regret_split_base ∘ P0202's BASE bound); plus: thread blocks with a free slot and Σ_j sl_j ≤ Ns imply no overflow
tags: assembly, machine, threads, upper-bound
depends: P0214, P0210, P0202, P0206, P0201, P0194, P0176, P0055, P0048

**Why.** This composes three merged pieces into one statement about the machine's regret (P0001's `regret`):
- P0214 bounds the machine's expected loss by the process's expected loss under P0194's round weights and P0091's
  array law, plus an overflow term.
- P0210's `regret_split_base` splits the process's expected regret into BASE (weight `wB + Σ_s x_s`), ALG (`wE`)
  and the slots' gaps to BASE.
- P0202 bounds BASE's term by the regret of P0055's subsampled BASE.

What remains are exactly three named terms. `ovf` is the overflow probability. `algT` is ALG's weighted gap to arm `i`.
`slotT` is the slots' probing gap to BASE. Each is defined in this file, so later PRs can bound them separately: the
slots with P0209/P0211/P0203/P0216, ALG with the walk and certificates, overflow with P0185's `GoodAD` and
`fitP_of_blocks` below.

**Limitations first.**
- **Not a regret bound for the step.** `ovf`, `algT` and `slotT` are not bounded here, and nothing here is `Õ(√(nT))`.
- **One dummy round and shifted losses.** The machine runs `T + 1` rounds. Round `0` is P0201's dummy round, and the
  process sees `ℓ(·+1)` (P0206's `sh`). BASE's regret is on `sh ℓ` over `T` rounds.
- **The arm `i` is existential.** The statements export that it is a best arm in hindsight over the machine's `T + 1`
  rounds (`bestLoss ℓ (T+1) = cumLoss ℓ (T+1) i`). The `i`-dependence sits in `algT` (`slotT` and `ovf` do not depend
  on `i`). `expLoss_sub_le_split` gives the per-arm form for every `i`.
- **BASE's coefficient is `wB + Σ_s x_s`, not `wB`.** Since `regret(Sub(BASE, wB))` is about `R_B(wB·T)/wB`, the
  effective factor on BASE's own regret is `(wB + Σ_s x_s)/wB`. It is `O(1)` only if the total slot rate is `O(wB)`
  (P0150's choice `q_B = q`). This is the price of counting BASE's plays on empty or retired slots in the BASE term
  (P0210's `regret_split_base` grouping).
- `fitP_of_blocks` is deterministic: it needs the per-thread block condition at every round before `T` (the first part
  of P0185's `GoodAD`, for P0194's pools) and gives `FitP`. The probability of that condition for P0194's coins is not
  derived here (P0185/P0200/P0207 state it for `sortLay` runs).

**Proved (`Pool/P0217/Regret.lean`).**
- `Pool.P0217.extRC_eq`: P0214's `extRC` is P0210's `extR`.
- Definitions:
  - `Pool.P0217.ovf` (probability under `wR` that some start pool before `T` overflows, for a fixed array);
  - `Pool.P0217.splitR` (P0210's `regret_split_base` right side for the process with losses `sh ℓ` and the array's
    sampling/filter bits `ωsC arr`, `φC arr`);
  - `Pool.P0217.baseT` (array-independent), `Pool.P0217.algT`, `Pool.P0217.slotT`;
  - `splitR_eq`: `splitR = (wB + Σ_s x_s)·baseT + algT + slotT`.
- **`Pool.P0217.expLoss_sub_le_split`**: for every arm `i`,
  `Σ_{t ≤ T} expLoss − cumLoss ℓ (T+1) i ≤ 1 + T·Σ_arr wtv·ovf + Σ_arr wtv·splitR_i`.
- **`Pool.P0217.regret_le_split`**: `∃ i, bestLoss ℓ (T+1) = cumLoss ℓ (T+1) i ∧ regret (mach m) ℓ (T+1) ≤ 1 + T·E_arr ovf + E_arr splitR_i`.
- **`Pool.P0217.regret_le_base`**: `∃ i, bestLoss ℓ (T+1) = cumLoss ℓ (T+1) i ∧ regret ≤ 1 + T·E_arr ovf + (wB + Σ_s x_s)·regret(Sub(BASE, wB), sh ℓ, T) +
  E_arr[algT_i + slotT]`.
- **`Pool.P0217.fitP_of_blocks`**: if for every round `v < T` and thread `j` the start-pool block has
  `|blockMem j| + 1 ≤ sl j`, and `Σ_j sl j ≤ Ns`, then `FitP` holds, so the overflow indicator is `0`.

**Tests (`Pool/P0217/Tests.lean`).** On P0206's intended two-copy instance `mq2` (horizon `9`):
- `isLaw2`: its round kinds form a law;
- `regret_le_base_instance`: all hypotheses of `regret_le_base` hold (non-vacuity);
- `base_coef2`: the BASE coefficient is `3/4`;
- `cap2`: `fitP_of_blocks`'s capacity hypothesis holds;
- `fitP_mq2_zero`: `fitP_of_blocks` applied on `mq2` at horizon `0` (block hypothesis vacuous).

For any parameters (not only `mq2`): `blocks_of_many_slots` shows that the block hypothesis holds on EVERY run and at
every horizon when every thread has more slots than copies (`|ι| + 1 ≤ sl j`). `fitP_of_many_slots` then applies
`fitP_of_blocks`, giving `FitP` on all runs when also `Σ_j sl_j ≤ Ns`. So the block hypothesis is satisfiable
non-vacuously. Whether it holds with high probability for small slot counts is P0185's `GoodAD` question.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Regret.lean / Pool.P0217.regret_le_split and regret_le_base
Problem: The conclusion is ∃ i, but the information that i is a best arm in hindsight (cumLoss ℓ (T+1) i = bestLoss) is not exported, although the proof obtains it from exists_bestLoss_eq. Downstream assembly must then bound algT (which depends on i) uniformly over all arms. Exporting the best-arm property, or stating the ∀ i form (expLoss_sub_le_split already gives it), would make the interface explicit. Docstrings say 'for a best arm i in hindsight', which the statement does not record.
Author (round 1): [fixed] regret_le_split and regret_le_base now conclude ∃ i, bestLoss ℓ (T+1) = cumLoss ℓ (T+1) i ∧ regret ≤ …, exporting the best-arm property obtained from exists_bestLoss_eq. Docstrings, PR.md and the test regret_le_base_instance are updated accordingly. The per-arm form expLoss_sub_le_split is unchanged.
Reviewer A (round 1): resolved — The gate report shows regret_le_split and regret_le_base now conclude ∃ i, bestLoss ℓ (T+1) = cumLoss ℓ (T+1) i ∧ regret ≤ …, so the best-arm property is exported.
Reviewer B (round 1): resolved — Gate report: regret_le_split and regret_le_base now conclude ∃ i, bestLoss ℓ (T+1) = cumLoss ℓ (T+1) i ∧ regret ≤ …; the best-arm property is exported.
Reviewer C (round 1): resolved — Gate report: regret_le_split and regret_le_base now conclude ∃ i, bestLoss ℓ (T+1) = cumLoss ℓ (T+1) i ∧ regret ≤ …, so the best-arm property is exported.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0217.fitP_of_blocks
Problem: Test coverage only: no instance discharges fitP_of_blocks's per-block hypothesis (|blockMem j| + 1 ≤ sl j at every v < T). cap2 shows only the capacity half Σ_j sl_j ≤ Ns on mq2. A positive control (e.g. a trivially small instance, or T = 0 where the block condition is vacuous) would show the lemma applies.
Author (round 1): [fixed] Tests now instantiate fitP_of_blocks: fitP_mq2_zero (mq2 at horizon 0, block hypothesis vacuous), and for general parameters blocks_of_many_slots proves the block hypothesis on EVERY run and horizon when |ι| + 1 ≤ sl j, with fitP_of_many_slots applying fitP_of_blocks to get FitP on all runs when also Σ_j sl_j ≤ Ns. So the hypothesis is satisfiable non-vacuously; its high-probability version for small slot counts is P0185's GoodAD question (stated in the Limitations).
Reviewer A (round 1): resolved — fitP_mq2_zero applies fitP_of_blocks at horizon 0. blocks_of_many_slots (checked: card_le_univ plus hsl) and fitP_of_many_slots discharge the block hypothesis on every run and horizon when |ι|+1 ≤ sl j, so the hypothesis is satisfiable non-vacuously.
Reviewer B (round 1): resolved — Tests.lean now has fitP_mq2_zero (fitP_of_blocks applied at horizon 0) and blocks_of_many_slots / fitP_of_many_slots, which discharge the block hypothesis on every run and horizon when |ι|+1 ≤ sl j (card_le_univ); checked the proofs.
Reviewer C (round 1): resolved — Tests.lean now applies fitP_of_blocks (fitP_mq2_zero at horizon 0). blocks_of_many_slots proves the block hypothesis on every run when |ι|+1 ≤ sl j (card_le_univ), and fitP_of_many_slots applies the lemma. I read both proofs.

### Issue A3 (reviewer A, severity minor)
Location: Regret.lean / regret_le_base (BASE coefficient)
Problem: Not a defect, but worth stating in the description: BASE's regret enters with coefficient wB + Σ_s x_s, not wB. Since regret(Sub(BASE, wB)) ≈ R_B(wB·T)/wB, the effective factor is (wB + Σ_s x_s)/wB, which is O(1) only if the total slot rate is O(wB) (P0150's q_B = q choice). This factor is the price of carrying empty/retired-slot BASE plays in the BASE term.
Author (round 1): [fixed] Added to Limitations: BASE's coefficient is wB + Σ_s x_s, so the effective factor on BASE's own regret is (wB + Σ_s x_s)/wB, O(1) only if the total slot rate is O(wB) (P0150's q_B = q); it is the price of P0210's regret_split_base grouping.
Reviewer A (round 1): resolved — This was a description point. The author added the (wB + Σ_s x_s)/wB effective factor to the Limitations, and the Lean coefficient in the gate report is exactly wB + Σ_s x_s.
Reviewer B (round 1): resolved — Not a Lean defect; the author added the (wB + Σ_s x_s)/wB effective factor to the Limitations. The Lean coefficient is as stated in the gate report.
Reviewer C (round 1): resolved — Description point only. The Lean coefficient is wB + Σ_s x_s per the gate report, and the author reports adding the (wB + Σ_s x_s)/wB effective-factor remark to the Limitations.

### Issue A4 (reviewer A, severity minor)
Location: PR.md title and regret_le_split / regret_le_base
Problem: The title says 'for a best arm i in hindsight', but the statements are ∃ i without the best-arm property (cumLoss ℓ (T+1) i = bestLoss ℓ (T+1)). Either export that conjunct (it is available from exists_bestLoss_eq in the proof) or say 'for some arm i' in the title. Not a defect of the Lean; the per-arm form expLoss_sub_le_split already covers all arms.
Author (round 1): [fixed] Same revision as A1: the best-arm conjunct is exported, so the title's 'for a best arm i in hindsight' is now what the statements say (title also notes 'exported: bestLoss = cumLoss i').
Reviewer A (round 1): resolved — Fixed by the same revision as A1: with the exported conjunct, the title's 'for a best arm i in hindsight' is literally what the statements say.
Reviewer B (round 1): resolved — Same revision as A1: the exported conjunct makes 'for a best arm i in hindsight' literally true of the statements.
Reviewer C (round 1): resolved — With the exported conjunct (A1), the title's 'for a best arm i in hindsight' is literally what the statements say.

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0217/Tests.lean / Pool.P0217.fitP_of_blocks
Problem: fitP_of_blocks is never instantiated in the tests: only its capacity hypothesis Σ_j sl j ≤ Ns is checked (cap2). A test discharging hb on some run (e.g. mq2 at a small horizon, or T = 0) would document non-vacuity of the block hypothesis.
Author (round 1): [fixed] Same revision as A2: fitP_mq2_zero instantiates fitP_of_blocks; blocks_of_many_slots/fitP_of_many_slots discharge the block hypothesis on every run for parameters with more slots than copies per thread.
Reviewer A (round 1): resolved — Same as A2: fitP_of_blocks is instantiated (fitP_mq2_zero, fitP_of_many_slots).
Reviewer B (round 1): resolved — fitP_of_blocks is now instantiated (fitP_mq2_zero, fitP_of_many_slots), and the block hypothesis is shown satisfiable on all runs for parameters with more slots than copies.
Reviewer C (round 1): resolved — Same as A2: fitP_of_blocks is instantiated (fitP_mq2_zero, fitP_of_many_slots), with a non-vacuous discharge of the block hypothesis.

### Issue B2 (reviewer B, severity minor)
Location: Pool/P0217/Tests.lean / Pool.P0217.fitP_of_blocks
Problem: (kept from step 1) fitP_of_blocks is never instantiated; only its capacity hypothesis Σ_j sl j ≤ Ns is tested (cap2), which the description states correctly. A test discharging the block hypothesis on some run would document its non-vacuity.
Author (round 1): [fixed] Same revision as A2/B1.
Reviewer A (round 1): resolved — Same as A2/B1.
Reviewer B (round 1): resolved — Same as B1.
Reviewer C (round 1): resolved — Same as A2/B1.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is a faithful composition of P0214's coin law, P0210's exact regret split and P0202's BASE bound. The machine's regret is reduced to the named open terms (overflow, ALG, slots), as the title and limitations state. After the revision the best-arm property is exported and fitP_of_blocks is instantiated non-vacuously. No defect remains.
- Reviewer B: accept — The Lean is correct glue: P0214's coin law, P0210's exact regret split and P0202's BASE bound give the machine's P0001 regret over T+1 rounds as 1 + T·E[ovf] + (wB+Σx)·regret(Sub BASE) + E[algT_i + slotT] for an exported best arm i. All issues were minor and are fixed in the current revision (best-arm conjunct exported; fitP_of_blocks instantiated non-vacuously; coefficient remark added). No defect remains.
- Reviewer C: accept — The Lean correctly composes P0214's coin law, P0210's regret split and P0202's BASE bound into a bound on the machine's regret over T+1 rounds. The three open terms (ovf, algT, slotT) are named and defined. I re-checked the dummy-round and shift accounting, the BASE coefficient, T = 0 and the overflow lemma, and non-vacuity holds on mq2. All issues were minor: the best-arm conjunct is now exported, fitP_of_blocks is instantiated non-vacuously, and the BASE-factor remark is in the description. No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands