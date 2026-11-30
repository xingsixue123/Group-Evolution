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
- **Capacity.** `Σ_j sl_j ≤ Ns` is assumed. With P0185's `hsl` this makes `Ns` polylog only for polylog slot counts.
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
  `M0 = 16`, `kk = 0`);
- `intended_mB`: `mB` is in P0201's intended regime at horizon `2`;
- an `example` instantiating `regret_le_ovf` on `mB` with all hypotheses discharged jointly (`sortLay`, `Intended`,
  P0185's conditions).

These are instantiation checks only. With `ps = 1` every copy is sampled, as in P0207's tests.
