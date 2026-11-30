type: lemma
title: The overflow term of P0217 for P0194's per-thread process, bounded (entry-order layout): E_arr[ovf] ≤ T·D·δs + T·D·(Lf+1)·K·delta (P0185's GoodAD failure probability, applied for every fixed round-coin prefix via P0207's identification), hence regret(machine, T+1) ≤ 1 + T·(that) + (wB + Σ_s x_s)·regret(Sub(BASE, wB), ℓ(·+1), T) + E_arr[algT_i + slotT]
tags: overflow, pool-size, assembly, threads, upper-bound
depends: P0217, P0207, P0185, P0200, P0214, P0206, P0201, P0194, P0176, P0048

**Why.** P0217 (merged) reduces the machine's regret to three named terms. This PR bounds the first one, `ovf`, the
probability that some start pool before `T` overflows the machine's capacity `Ns`. The path is: a run that is good in
P0185's sense (`GoodAD`, first part: every thread's block leaves a free slot) does not overflow when `Σ_j sl_j ≤ Ns`
(P0217's `fitP_of_blocks`). P0185's `prob_notGoodAD_le` bounds the failure probability over P0091's array law for
every fixed rule and slot-coin sequence. P0207's `pool_eq` identifies P0194's pool on a round-coin prefix with the
`dzRun` that has P0207's prefix rule `rhXR` and slot coins `zE`. Averaging over the round coins with P0194's `wR` gives
the bound. After this PR, the open terms of the machine's regret are `algT` (ALG) and `slotT` (slots).

**Limitations first.**
- **Entry-order layout only.** The hypothesis `m.P.lay = sortLay m.P.sl` is needed, because `GoodAD` and
  `prob_notGoodAD_le` are about the `sortLay` run. Other layouts are not covered.
- **P0185's side conditions are inherited, not simplified.** They include `hsl`, slot counts large enough for P0109's
  member bound, the sampling tail `hs`, and the merge conditions. The bound is `NE·D·δs + NE·D·(Lt+1)·K·delta` at
  `NE = T`, `Lt = Lf`. No asymptotic choice of parameters is made here.
- **Capacity: no per-thread saving.** `Σ_j sl_j ≤ Ns` is assumed, and P0185's `hsl` asks EVERY thread block to hold
  the bound on ALL members: `sl_j ≥ D·((s0 + D·Lv·S') + (Lv−1)·S') + D·s0 + 1` for every `j`. Together they force
  `Ns ≥ D·(that bound)`. The machine's capacity, and with it its memory (P0201's `Ns·log₂(…) + Ns²·log₂(TT+1)`), pays
  `D` times the per-block bound. This is polylog only for polylog `D`, `Lv`, `S'`, `s0`.
- **The tests show joint satisfiability only, not informativeness.** On the test instance `mB` (`ps = 1`, `q = 0`,
  `kk = 0`, `δs = 0`), `delta(2, 0, 1, 0, 16) ≈ 7.6` (the reviewers' evaluation of P0042's closed form), so the instantiated right-hand side of
  `sum_ovf_le` is about `304`. That is above the trivial bound `E_arr[ovf] ≤ 1`. No test exhibits parameters where
  `T·D·δs + T·D·(Lf+1)·K·delta < 1`. Whether the bound is below `1` depends on P0185's closed form (`q > 0`, `kk` large),
  which this PR does not evaluate.
- The combined bound `regret_le_ovf` still contains `algT` and `slotT`, which are not bounded.

**Proved (`Pool/P0221/Overflow.lean`).**
- **`Pool.P0221.sp_eq_sort`**: with `lay = sortLay`, P0194's start pools on the extended prefix `extRC rc₀ rc` (`u ≤ T`)
  are `startPools` of P0207's entry-order `dzRun` with rule `rhXR (extE extR none rc)` and slot coins `zE … rc`.
- **`Pool.P0221.fitP_of_goodAD`**: `GoodAD` of that run at horizon `T` (any size bound `S`) implies P0214's `FitP`,
  given `Σ_j sl_j ≤ Ns`.
- **`Pool.P0221.sum_ovf_le`**: `Σ_arr wtv(pC ps q) arr · ovf m T ℓ rc₀ arr ≤ T·D·δs + T·D·(Lf+1)·K·delta(|ι|, q, R, kk, M0)`
  under `lay = sortLay`, `Σ sl ≤ Ns`, `IsLaw`, `0 < N` and P0185's hypotheses.
  - This section has no `DecidableEq ι` variable, so the array sum uses the same `Fintype` instance as P0185's.
- **`Pool.P0221.regret_le_ovf`**: under `MPar.Intended m T` and the hypotheses above (`hlevLt` is derived from
  `Intended.hLf`), `∃ i, bestLoss ℓ (T+1) = cumLoss ℓ (T+1) i ∧ regret (mach m) ℓ (T+1) ≤ 1 + T·(T·D·δs +
  T·D·(Lf+1)·K·delta) + (wB + Σ_s x_s)·regret(Sub(BASE, wB), sh ℓ, T) + Σ_arr wtv·(algT_i + slotT)`. The two array
  sums with different `Fintype` instances are identified by `convert`.

**Tests (`Pool/P0221/Tests.lean`).** P0207's entry-order instance `parBig` (one thread of 53 slots, two copies, `sortLay`,
schedule `levTh 0`) wrapped as a machine parameter `mB` (kind law `wK`, `kx = 106`, `Ns = 53`, `ps = 1`, `q = 0`):
- `ovf_instance`: `sum_ovf_le` with every hypothesis discharged at horizon `2` (P0207's choices `δs = 0`, `S' = 16`,
  `M0 = 16`, `kk = 0`). This shows **joint satisfiability only**: the right-hand side there is about `304`, above the
  trivial bound `1` (see Limitations).
- `intended_mB`: `mB` is in P0201's intended regime at horizon `2`.
- An `example` instantiating `regret_le_ovf` on `mB` with all hypotheses discharged jointly (`sortLay`, `Intended`,
  P0185's conditions). This is again satisfiability only.
- **`goodAD_mB`**: a `GoodAD` witness on every run of `mB` (size bound `3`; two copies, so every block has `≤ 2 < 53`
  members and every sub-pool `≤ 2 < 3`). **`fitP_mB`** applies `fitP_of_goodAD` to it, so every start pool fits on every run
  (a direct positive test of `fitP_of_goodAD` with a non-vacuous `GoodAD` hypothesis).
