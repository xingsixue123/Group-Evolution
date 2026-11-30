type: lemma
title: Slot-data concentration for P0194's round-level per-thread process (P0191 on P0194's ROUND coins, with a coin-dependent retirement rule): with probability ≥ 1 − |ι|·2(T+1)²e^{−L} over P0194's round-coin law wR, for every copy and every interval [a,b) ⊆ [0,T), the sum over rounds where the copy is active (and all threads fit) of (slot estimate − loss) is < 2√(L·Σ_{[a,b)} 1/x_{curT}) + 2·max(1, max_{[a,b)} 1/x_{curT})·L in absolute value; the slot estimate is identified with the pool's data increment; P0166's C7 slot input for P0194
tags: concentration, threads, process, upper-bound
depends: P0194, P0191, P0158, P0176, P0156, P0065, P0095, P0092

**Why.** P0194 (merged) is the round-level process on P0176's per-thread pool `dzRun`, with units = rounds (`B = 1`).
Its round coins are `RC P = kind × ALG draw × BASE's coins`, with law `wR`. Its retirement rule `rhD` reads BASE's
estimate `B̂`, which depends on the coins. P0191's concentration is stated over P0191's own unit coins, for a FIXED
retirement rule (P0194's limitations name this). This PR proves the slot-data concentration directly on P0194's round
coins. The gate is read from the coin prefix, so the coin-dependent rule `rhD` is covered. These are the slot tails
(`hlo`, `hup`) needed for P0186's per-run hypotheses on P0194's process, with the width shape of P0193.

**Proved (kernel-checked), `Pool/P0203/DSlot.lean`.** Throughout, `P : ParD n ι` (P0194), `ℓ` the losses, `ωs, φ`
the sampling/filter bits (fixed), `rc0` a default coin.
- `Pool.P0203.nuD` (def): the law `wR` as a PMF, under `ParD.IsLaw` and `N > 0`, with `Pool.P0203.nuD_toReal`.
  `Pool.P0203.extD` (def): a coin prefix extended by `rc0`; `extD_snoc_agree`, `extD_snoc_last`, `extD_init_agree`.
- `Pool.P0203.sum_wR_kind`: `Σ_rc wR rc·G(rc.1) = Σ_κ wK κ·G κ` (marginalization to round kinds).
  `Pool.P0203.sum_wK_split`, `Pool.P0203.wK_some`: a sum over kinds is BASE's term plus P0176's round types with
  `w0 = wE`.
- `Pool.P0203.slotEst` (def): copy `c`'s slot estimate at round `u` (P0176's `dzC` with `B = 1`: `ℓ/x_j` when the
  round draws `c`'s slot of thread `j`, else `0`). `Pool.P0203.gateS` (def): `c` is active at `u` (P0194's
  `active`: start-pool member, not retired) and P0176's `Fits` holds, read from the coins before `u`.
  `Pool.P0203.DS` (def): the gated error `slotEst − ℓr`. `Pool.P0203.rS` (def): `1/x` at the copy's current thread
  (P0191's `rC` with `B = 1`).
- `Pool.P0203.act_facts`: an active copy sits in exactly one thread block, its current thread `curT` (via P0191's
  `start_loc`). `Pool.P0203.slotEst_snoc`: on `ω ++ [rc]` the estimate reads the prefix's start pools and `rc`'s kind
  (P0194's `sp_congr`).
- **`Pool.P0203.incrV_DS`**: P0158's `IncrV` for `DS` with range and variance proxy `rS = 1/x_{curT}`, and
  `DS ≥ −rS`. Proof: centring and the second moment `ℓ²/x − ℓ² ≤ 1/x` come from P0191's `round_mean` applied to the
  kinds' weights; the range comes from P0191's `dzC_le`. Needs `LayOK`, `IsLaw`, `N > 0` and rates in `(0, 1]`.
- **`Pool.P0203.prob_not_goodDS`** (one copy) and **`Pool.P0203.prob_not_goodDS_all`** (all copies, union bound):
  P0158's `GoodV` with interval ranges `rmax1 rS` fails with probability `≤ 2(T+1)²e^{−L}`, resp.
  `≤ |ι|·2(T+1)²e^{−L}`, over the round-coin prefixes of length `T` under `nuD`.
- **`Pool.P0203.slotEst_eq_inc`**: for a copy not retired at round `u`, its data increment in P0194's pool (P0156's
  `gChat` of `dzRun` with P0194's `rhD` and `zc`) at round `u` is `slotEst`. This links `DS` to the data that covers
  and rule (b″) read.

**Tests (`Pool/P0203/Tests.lean`)**, on P0194's test instance (one copy, one thread with one slot, `x = 1/2`,
`wB = wE = 1/4`):
- `Pool.P0203.Tests.layOK_par`, `Pool.P0203.Tests.isLaw_par`: the hypotheses hold.
- `Pool.P0203.Tests.goodDS_instance` (non-vacuity): `prob_not_goodDS_all` instantiates on the instance with `Lv = 2`
  (`parL`). P0194's own instance has `Lv = 1`, which fails P0065's level condition `lev + 1 < Lv`.
- `Pool.P0203.Tests.slotEst_slot` (positive control): on a slot round the sampled copy's estimate is its loss / (1/2).
- `Pool.P0203.Tests.gate_needed` (negative control): an unsampled copy has slot estimate `0` on every round, while its
  loss is `1`. Its ungated error would have mean `−1`, so the gate is necessary.

**Limitations (stated up front).**
- The sampling/filter bits `ωs, φ` are fixed. The bound is over the round coins only, as in P0187/P0188.
  Averaging over the sampling/filter coins is not done here; the bound holds for each fixed choice.
- The coin sequences are prefixes `Fin T → RC P` extended by a default coin (`extD`), as in P0187. Transport to
  P0194's `ℕ → RC P` statements uses P0194's causality lemmas; this PR does that only for the estimate
  (`slotEst_snoc`, `slotEst_eq_inc`).
- Needs P0191's `LayOK` (every member of a fitting thread holds exactly one slot), which P0194's `ParD` does not
  impose (its `OneSlot` is weaker: at most one). Needs rates `x_j ∈ (0, 1]`.
- The width uses P0158's canonical ranges `rmax1 (1/x_{curT})`. Variance bounds per interval (P0171's occupancy) and
  P0193's per-piece summation are not combined here. No certificate, cost or regret.
