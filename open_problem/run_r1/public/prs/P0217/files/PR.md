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
