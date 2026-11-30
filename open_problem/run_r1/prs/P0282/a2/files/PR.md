type: lemma
title: Thread arithmetic for P0261's family (P0262's F7, part 1): above the rate floor xf = 1/max(Kc, Bm) every thread has x_j·T/Bt_j ≤ 2n, P0238's counts C_j, N_j ≤ T/Bt_j + 1 (grid copies), lifetimes lenOf j ≤ 4·Bt_j, the floor costs xf·T ≤ 2√(nT); hence restD2_le's above-floor term is ≤ S'·D·((4n+2)α + 5β√(nT/Kc)) for any per-thread charges ≤ α + β√Bt_j (its per-copy-budget and floor terms are bounded separately), and P0275's margins satisfy ΛbarP j ≤ α₀ + β₀√Bt_j
tags: parameters, probing, margins, threads, upper-bound
depends: P0261, P0255, P0275, P0250, P0238, P0065, P0222, P0158

**Limitations up front.**
- Arithmetic only. Nothing here is instantiated in P0255's `restD2_le` for a concrete process; that composition, and
  the choice of the ALG and walk constants inside `α₀`, `β₀` (P0250's `AP`, `BP`), are later F7 steps. The `√(nT)`
  bookkeeping of `α₀` and `β₀` for a concrete parameter choice is CLAIMED, not done here.
- Horizon: the process horizon is P0261's `T` (so `T < 2·Bt 0`); the counts are over `range T`.
- The entry count `N_j` is for P0261's GRID copies `CpG n T` (entry round a multiple of the entry thread's epoch).

**Why.** P0255's `restD2_le` bounds the probing remainder by per-thread counts. The first term is
`Σ_j x_j·S'(C_j + N_j)·[xf < x_j]·Mb_j`. With P0261's rates `x_j = 1/max(Kc, min(Bm, T/(nBt_j)))`, every thread above
the floor `xf = 1/max(Kc, Bm)` has its rate set by the `T/(nBt_j)` branch or by the cap `Kc < Bm`. In both cases
`x_j·T/Bt_j ≤ 2n` (`xr_mul_le`). The count is then at most `n`-linear per thread. The `√Bt_j`-part of the charge
costs at most `min(2n√Bt_j, T/(Kc√Bt_j)) ≤ √(2nT/Kc)`. With `Kc ≈ polylog/q` this is the `√(nT/q)` scale (CLAIMED
bookkeeping, P0262 §2 F7).

**Proved (`Pool/P0282/Threads.lean`).**
- `xf n T Kc := 1/max(Kc, Bm)`.
- `card_dvd_le` (multiples of `b` below `T` are at most `T/b + 1`), `Bt_last` (`Bt (Dn−1) = 1`), `dvd_of_canonT`.
- **`card_canon_le`**, **`card_entry_le`**: P0238's `C_j` and `N_j` (grid copies) are `≤ T'/Bt_j + 1`.
- **`xr_mul_le`**: `xf < x_j ⇒ x_j·(T/Bt_j) ≤ 2n`.
- `T_lt_Bm_sq` (`T < 4n·Bm²`), **`xf_mul_T_le`** (`xf·T ≤ 2√(nT)`).
- `thread_term_le` (per-thread core inequality) and **`thread_sum_le`**: for any `Mb` with `Mb_j ≤ α + β√Bt_j` above
  the floor, `Σ_j x_j·(S'(C_j + N_j))·[xf < x_j]·Mb_j ≤ S'·D·((4n+2)α + 5β√(nT/Kc))`. This is the exact shape of
  `restD2_le`'s first term.
- `xr_Cp_le` (`x_j·Cp_j ≤ 2n+1`, P0255's `Cp`), **`rest_sum_le`**: `restD2_le`'s per-copy-budget sum is
  `≤ D·(S'ρ₀(2S'(2n+1)+1) + 2S'V + S'c√T√(2S'(2n+1)+1) + S'(2n+1)ρ₁)`.
- `sum_Bt_geom` (geometric epochs), **`lenOf_le`** (`lenOf Θn T' (Bt T) j ≤ 4·Bt_j` for `1 ≤ j`, `Θn ≤ Dp T`),
  `lenOf_le'` (all `j`, with `lenOf … 0 = T < 2·Bt 0`).

**Proved (`Pool/P0282/MargBound.lean`).**
- `sqrt_add_le'`, `sqrt_mul_le_two`: elementary square-root bounds.
- **`wP_le`**: on P0261's epochs, P0250's `wP A B (Bt T) (Dn T) i ≤ (2D+1)(A + B√Bt_i)`.
- `α₀`, `β₀` (explicit), `AP_nonneg`, `BP_nonneg`.
- **`ΛP_le`**: for a process with `P.Bt = Bt T`, `P.D = Dn T`, at ages `m ≤ 4·Bt_j`,
  `ΛP j m ≤ α₀ + β₀·√Bt_j`.
- **`ΛbarP_le`**: P0275's clock bound `ΛbarP i ≤ α₀ + β₀·√Bt_i` for every thread `i ≤ D−1` (`Θn ≤ Dp T`).
  It is attained at some finer thread `j' ≥ i` (P0275's `Λbar_eq`), with `lenOf j' ≤ 4·Bt_j'` and `Bt_j' ≤ Bt_i`.

**Tests (`Pool/P0282/Tests.lean`).** All at `n = 1`, `T = 16`, `Kc = 1` unless stated.
- `xf_16`: `xf = 1/4`.
- `thread1_16`: thread 1 has rate `1/2` and `x·T/Bt = 1`.
- `floor_thread_16` (negative control): at the floor thread 4, `x·T/Bt = 4 > 2n`, so `xr_mul_le` needs `xf < x_j`.
- `card_dvd_le` on multiples of 4 below 10 (`3 ≤ 3.5`).
- `lenOf_16`: `lenOf 4 16 (Bt 16) 1 = 30 ≤ 32` (nearly tight).
- `T_lt_Bm_sq`: `16 < 64`.
- **Headline bounds instantiated** (`example`s; joint satisfiability of their hypotheses):
  - `thread_sum_le` with `S' = α = β = 1` and charges `Mb ≡ 1 ≤ 1 + √Bt_j`;
  - `rest_sum_le` with all constants `1`;
  - `ΛP_le` on P0261's test instance `parT 16` (`P.Bt = Bt 16`, `P.D = Dn 16` hold by `rfl`), thread `1`, age `4`;
  - `ΛbarP_le` on `parT 16`, with entry threads `Θn = 2 ≤ Dp 16 = 4`, thread `1`.
  The ALG grid parameters and width constants are set to `1` (`ρG ≡ 0`). These check satisfiability only.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
