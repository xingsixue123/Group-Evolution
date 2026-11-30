type: lemma
title: F7 overflow piece at P0284's machine: P0221's averaged overflow probability E_arr[ovf] for famM is ≤ 1/(Tp+1)² (so the machine bound's term Tp·E_arr[ovf] ≤ 1/(Tp+1)), and P0257's averaged P(¬FitAll) for the self-rounding ALG on famM's margins (P0283's bound B) is ≤ 1/(Tp+1)², with every hypothesis of P0221/P0257 discharged from P0261/P0284 and the closed form T·D·δs + T·D·(Ld+1)·Kf·delta ≤ 1/(T+1)² proved for P0261's sizes
tags: overflow, parameters, assembly, upper-bound
depends: P0284, P0221, P0257, P0261, P0283, P0042, P0079, P0285

**Limitations up front.**
- This is the overflow piece of P0262's F7 only (announced in P0285). The ALG term, the probing remainder, the BASE
  term, the remaining bad-event tails, the horizon step and the final assembly are not here.
- The bounds are at P0284's process horizon `Tp T` (as P0221/P0257 are used at the process horizon).
- `notFitAll_famM` is stated for `QF` = P0283's `QG` for `famM` (P0236's self-rounding process `PG` on P0284's `P1`
  with P0284's ALG constants), with `ps = 1/n` (`famM`'s `ps`), filter rate `qf` (`famM`'s `q` field) and
  `Lt = Ld (Tp T)` (`famM`'s `Lf`); its use in P0283's `badTermP_twin_avg1` is not composed here.

**Proved (`Pool/P0287/Numerics.lean`).** With `a = Lam n T`:
- `nT_lt` (`n·T < 2^a`), `T_lt`, `logT_le_Lam`, `one_le_Lam`, `card_le` (`|CpG n T| ≤ 2^(2a)`).
- `two_pow40_le` (`2^40 ≤ e^32`), `two_pow_le_exp` (`2^(40a²) ≤ e^(32a²)`).
- `W_le`: `(N+1)·R·N + Σ_{m<R} N^m + 1 ≤ 2^(2a²+3a+3)` for `N ≤ 2^(2a)`, `R ≤ a+1` (naturals).
- `part1_le`: `T·D·exp(e − 1 − (s0 + 1)) ≤ 1/(2(T+1)²)` (P0261's `hs` tail `δs`).
- `delta_le_W`: P0042's `delta(|CpG|, qf, Rc, kk, M0) ≤ W·e^(−32a²)` (`qf·kk = 32a²`, `M0 ≥ 4·Rc·kk`).
- **`ovfB_le`**: `T·D·δs + T·D·(Ld+1)·Kf·delta(|CpG n T|, qf, Rc, kk, M0) ≤ 1/(T+1)²` for `1 ≤ n`, `1 ≤ T`.

**Proved (`Pool/P0287/Overflow.lean`).** For `1 ≤ n`, `0 < q ≤ 1/32`, every homogeneous BASE `A`, loss sequence and
`rc₀`:
- **`ovf_famM`**: `Σ_arr wtv(pC ps q)·ovf (famM n T q A) (Tp T) ℓ rc₀ arr ≤ 1/(Tp+1)²`. It is P0221's `sum_ovf_le` at
  `m = famM`, with `lay = sortLay` (rfl), `famM_cap`, `famM_isLaw` (P0284), P0261's `CpG_E_mono`, `btHyp`, `hlev`,
  `xmin_le` (`xmin = 1/θc`), `hT_cover`, `hM0`, `hk`, `hp`, `hs` (`δs = exp(e − 1 − (s0+1))`), `hM0S`, `hρS`, `hsl`, and
  `hlevLt_Tp`; then `ovfB_le` at `Tp`.
- **`Tp_mul_ovf_famM`**: the term `Tp·E_arr[ovf]` of P0246/P0258's machine bound is `≤ 1/(Tp+1)`.
- `QF` (abbrev) and **`notFitAll_famM`**: P0257's `sum_not_fitAll_le` at `QF` with the same discharges, then
  `ovfB_le`: the averaged `P(¬FitAll) ≤ 1/(Tp+1)²`. This is the form of P0283's hypothesis `hB`.
- Helpers: `hlevLt_Tp` (P0085's schedule stays `≤ Ld`), `xmin_pos`, `one_le_inv_xmin`.

**Tests (`Pool/P0287/Tests.lean`).** `ovfB_le` at `n = T = 1`; `ovf_famM`, `Tp_mul_ovf_famM`, `notFitAll_famM` at
`n = 2`, `T = 64`, `q = 1/32` (hypotheses jointly satisfiable, any BASE); `Tp 64 = 64`.
