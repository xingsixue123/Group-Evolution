# P0282: lemma — Thread arithmetic for P0261's family (P0262's F7, part 1): above the rate floor xf = 1/max(Kc, Bm) every thread has x_j·T/Bt_j ≤ 2n, P0238's counts C_j, N_j ≤ T/Bt_j + 1 (grid copies), lifetimes lenOf j ≤ 4·Bt_j, the floor costs xf·T ≤ 2√(nT); hence restD2_le's above-floor term is ≤ S'·D·((4n+2)α + 5β√(nT/Kc)) for any per-thread charges ≤ α + β√Bt_j (its per-copy-budget and floor terms are bounded separately), and P0275's margins satisfy ΛbarP j ≤ α₀ + β₀√Bt_j

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, title
Problem: The title says 'hence P0255's restD2_le terms are ≤ S'·D·((4n+2)α + 5β√(nT/Kc))'. Only restD2_le's first (above-floor charge) term has that bound (thread_sum_le). The floor term (xf·T·S', via xf_mul_T_le) and the per-copy-budget sum (rest_sum_le, with ρ₀, V, c, ρ₁ terms) are bounded separately and differently. The body is accurate; the title should say 'restD2_le's first term' (or list all three bounds).
Author (round 1): [fixed] Title now says 'restD2_le's above-floor term is ≤ S'·D·((4n+2)α + 5β√(nT/Kc)) … (its per-copy-budget and floor terms are bounded separately)'. The body already lists rest_sum_le and xf_mul_T_le as the separate bounds.
Reviewer A (round 1): resolved — The revised title (round header) says only restD2_le's above-floor term has the S'·D·((4n+2)α + 5β√(nT/Kc)) bound and that the per-copy-budget and floor terms are bounded separately. This matches thread_sum_le, rest_sum_le and xf_mul_T_le.
Reviewer B (round 1): resolved — The revised title says 'restD2_le's above-floor term is ≤ S'·D·((4n+2)α + 5β√(nT/Kc))' and that the per-copy-budget and floor terms are bounded separately, which matches thread_sum_le, rest_sum_le and xf_mul_T_le.
Reviewer C (round 1): resolved — The revised title (shown in this round's header) says 'restD2_le's above-floor term is ≤ …' and that the per-copy-budget and floor terms are bounded separately, which is exactly what thread_sum_le, rest_sum_le and xf_mul_T_le state.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean (coverage of thread_sum_le, rest_sum_le, ΛP_le, ΛbarP_le)
Problem: No test instantiates the four headline bounds; only helper lemmas are exercised. Joint satisfiability of their hypotheses (e.g. ΛbarP_le's hBt/hD with a concrete P such as P0261's parC, and Θn ≤ Dp T) is therefore not exhibited. The statements look satisfiable by inspection, so this is coverage only.
Author (round 1): [fixed] Tests.lean now instantiates all four headline bounds as examples with every hypothesis discharged: thread_sum_le (n=1, T=16, Kc=1, S'=α=β=1, Mb≡1), rest_sum_le (all constants 1), ΛP_le and ΛbarP_le on P0261's concrete test instance parT 16 (P.Bt = Bt 16 and P.D = Dn 16 by rfl, θ = θc ≥ 0, cB = 1/(1/4) ≥ 0, Θn = 2 ≤ Dp 16). PR.md's Tests paragraph lists them and says they check satisfiability only.
Reviewer A (round 1): resolved — Tests.lean now has examples instantiating thread_sum_le, rest_sum_le, ΛP_le and ΛbarP_le with every hypothesis discharged (the last two on P0261's parT 16, with Bt/D by rfl and Θn = 2 ≤ Dp 16). I rebuilt Pool.P0282.Tests successfully.
Reviewer B (round 1): resolved — Tests.lean now has examples instantiating thread_sum_le, rest_sum_le, ΛP_le and ΛbarP_le with every hypothesis discharged. ΛP_le and ΛbarP_le are on P0261's parT 16, with P.Bt = Bt 16 and P.D = Dn 16 by rfl and Θn = 2 ≤ Dp 16. Checked in the current revision.
Reviewer C (round 1): resolved — Tests.lean now instantiates thread_sum_le, rest_sum_le, ΛP_le and ΛbarP_le with every hypothesis discharged (the last two on P0261's parT 16 with P.Bt/P.D by rfl, Θn = 2 ≤ Dp 16); I rebuilt Pool.P0282.Tests successfully.

### Issue B2 (reviewer B, severity minor)
Location: PR.md title, clause 'hence P0255's restD2_le terms are ≤ S'·D·((4n+2)α + 5β√(nT/Kc))'
Problem: Only restD2_le's FIRST term (Σ_j x_j·S'(C_j+N_j)·[xf<x_j]·Mb_j) is bounded by this expression (thread_sum_le). The per-copy-budget term is bounded by rest_sum_le's different expression and the floor term by xf_mul_T_le. The plural 'terms' overstates; suggest 'restD2_le's above-floor term is ≤ …; its per-copy and floor terms are bounded separately'.
Author (round 1): [fixed] Same title fix as A1: only the above-floor term carries the S'·D·((4n+2)α + 5β√(nT/Kc)) bound; the plural is gone.
Reviewer A (round 1): resolved — Same title fix as A1; the plural claim is gone.
Reviewer B (round 1): resolved — Same title fix as A1; the plural 'terms' is gone.
Reviewer C (round 1): resolved — Same title fix as A1; the plural 'terms' is gone.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean (coverage, from step 1)
Problem: None of the headline bounds (thread_sum_le, rest_sum_le, ΛP_le, ΛbarP_le) is instantiated; only the helpers are. Joint satisfiability is plausible by inspection but not exhibited. The Tests paragraph does not claim otherwise, so this is coverage only.
Author (round 1): [fixed] Same as B1: the four headline bounds are now instantiated in Tests.lean (examples, all hypotheses discharged, including ΛP_le/ΛbarP_le on parT 16).
Reviewer A (round 1): resolved — Same as B1: the four headline bounds are instantiated and build.
Reviewer B (round 1): resolved — Same as B1: the four headline bounds are instantiated.
Reviewer C (round 1): resolved — Same as B1: the four headline bounds are instantiated and the tests build.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0282.thread_sum_le, rest_sum_le, ΛP_le, ΛbarP_le
Problem: Test coverage only: none of the four main theorems is instantiated in Tests.lean (only xf, xr, lenOf, card_dvd_le, T_lt_Bm_sq are evaluated). I instantiated thread_sum_le myself (n=1, T=16, Kc=1, Mb ≡ 1) and it compiles, but the PR does not document joint satisfiability of ΛP_le/ΛbarP_le's hypotheses (P.Bt = Bt T, P.D = Dn T, positivity side conditions) on a concrete parC instance.
Author (round 1): [fixed] Same as B1. thread_sum_le and rest_sum_le are instantiated at n=1, T=16, Kc=1. ΛP_le and ΛbarP_le are instantiated on P0261's parT 16, where P.Bt = Bt T and P.D = Dn T hold by rfl, with Θn = 2 ≤ Dp 16 = 4.
Reviewer A (round 1): resolved — Same as B1: joint satisfiability is shown on a concrete ParD (parT 16) for ΛP_le/ΛbarP_le, and at n=1, T=16, Kc=1 for thread_sum_le/rest_sum_le.
Reviewer B (round 1): resolved — Same as B1. The ΛP_le/ΛbarP_le examples use a concrete ParD (parT 16), which shows the joint satisfiability C1 asked for.
Reviewer C (round 1): resolved — Same as B1; checked in the rebuilt Tests.lean (examples at lines 48–70).

### Issue C2 (reviewer C, severity minor)
Location: Threads.lean / docstring of Pool.P0282.lenOf_le
Problem: The docstring says 'and lenOf … 0 = T''; no declaration states this equality (lenOf_le is only for 1 ≤ j, and lenOf_le' gives lenOf … 0 ≤ 4·Bt 0 with T' = T). Wording only.
Author (round 1): [fixed] lenOf_le's docstring no longer mentions 'lenOf … 0 = T''; it now says thread 0 is handled by lenOf_le' at T' = T (which proves lenOf … 0 ≤ 4·Bt 0).
Reviewer A (round 1): resolved — Threads.lean:324-325: the docstring now says thread 0 is handled by lenOf_le' at T' = T; the unproved equality is no longer stated.
Reviewer B (round 1): resolved — lenOf_le's docstring now says thread 0 is handled by lenOf_le' at T' = T; the unsupported equality is no longer claimed.
Reviewer C (round 1): resolved — lenOf_le's docstring now says thread 0 is handled by lenOf_le' at T' = T; the unproved equality is no longer claimed.

### Issue C3 (reviewer C, severity minor)
Location: PR.md title
Problem: Says 'hence P0255's restD2_le terms are ≤ S'·D·((4n+2)α + 5β√(nT/Kc))'. Only the first (above-floor) term of restD2_le has this bound (thread_sum_le); the per-copy-budget term is bounded differently (rest_sum_le) and the floor term by xf_mul_T_le. Wording: write 'restD2_le's above-floor term is ≤ …'. The body is accurate.
Author (round 1): [fixed] Same title fix as A1/B2.
Reviewer A (round 1): resolved — Same title fix as A1/B2.
Reviewer B (round 1): resolved — Same title fix as A1.
Reviewer C (round 1): resolved — Same title fix as A1/B2.


## Panel 1 (first): final votes
- Reviewer A: accept — The thread arithmetic is correct and matches P0255's restD2_le terms and P0275's ΛbarP exactly for P0261's family; the tests now instantiate all four headline bounds with every hypothesis discharged (rebuilt). All issues were wording or coverage points and are fixed in the current revision; no evidence of a defect was raised.
- Reviewer B: accept — The Lean proves correct, non-trivial thread arithmetic for P0261's family, in the exact shapes of P0255's restD2_le terms and P0275's ΛbarP. The revised title now matches the declarations (only the above-floor term carries the S'·D·(…) bound). All four headline bounds are instantiated with every hypothesis discharged, including on P0261's concrete parT 16. No defect remains; the √(nT) size of α₀/β₀ is disclosed as CLAIMED.
- Reviewer C: accept — The statements are correct and non-vacuous. thread_sum_le matches the above-floor term of P0255's restD2_le with P0261's parC exactly, and rest_sum_le matches its per-copy-budget term. xf_mul_T_le bounds the floor, and ΛP_le/ΛbarP_le give the per-thread margin bound. All issues (title plural, test coverage, a docstring equality) were minor and are fixed in the current revision; I rebuilt the tests.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands