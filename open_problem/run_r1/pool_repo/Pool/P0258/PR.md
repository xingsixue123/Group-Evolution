type: lemma
title: The expectation step and P0246's machine-level regret bound with P0255's refined probing remainder restD2 (check-round margins, positive-jump credit, lifetime cap) in place of P0228's restD: slot_expect_path2 (P0233's slot_expect_path) and regret_le_absorbedP2 (P0246's regret_le_absorbedP) with goodTermP2 = E_T[[G]·restD2], same bad term; goodTermP2 ≤ P0246's goodTermP
tags: probing, expectation, assembly, upper-bound
depends: P0255, P0233, P0246, P0239, P0228

**Limitations up front.**
- Re-derivation only. P0233's `slot_expect_path` and P0246's `regret_le_absorbedP` are restated with P0255's
  `restD2` in place of P0228's `restD`, with the extra rate-floor hypothesis `hfl : ∀ j, xf ≤ x_j` that P0255's
  pathwise bound needs. No new probability; the bad-event term is P0246's `badTermP` unchanged.
- `goodTermP2` is not bounded here. P0255's `restD2_le` bounds its integrand on no-overflow paths, and the C11
  bookkeeping that the result is `Õ(√(nT/q))` for P0244's parameters is CLAIMED, not proved.
- `algT`, `ovf`, the BASE term and `badTermP` are as in P0246 (bounded elsewhere or open).

**Why.** P0246's machine-level bound charges `E_arr[goodTermP]` with P0228's `restD`. For P0194's 1-round finest
threads that remainder is linear in `T` (P0255's description: end terms, credit for jumps into floored threads, and
last-round margins). P0255 replaces it pathwise by `restD2`. This PR carries the replacement through the two
expectation-level theorems that consume it, so the final assembly can use `restD2`'s count bound (P0255's
`restD2_le`) instead of P0238's.

**Proved (`Pool/P0258/Exp2.lean`).**
- **`Pool.P0258.slot_expect_path2`**: P0233's `slot_expect_path` (path-dependent budgets `v`, `r`) with the good term
  `E_T[[G]·restD2]`. The same proof via P0228's `slot_expect_of`, with P0255's `probe_le_restD2` as the pathwise step
  on `G`.
- `Pool.P0258.goodTermP2` (`E_T[[G]·restD2]`), `Pool.P0258.slot_expectP2` (named right-hand side), and
  **`Pool.P0258.regret_le_absorbedP2`**: P0246's `regret_le_absorbedP` with `goodTermP2`:
  `regret(T+1) ≤ 1 + T·E_arr[ovf] + (wB + X₁ + κ)·regret(Sub(BASE, wB), ℓ(·+1), T)
  + E_arr[(1 − κ/wE)·algT_i + goodTermP2 + (X₁ + κ)·T·badTermP]` (same proof: P0217's `regret_le_base`,
  `slot_expectP2`, P0234's `absorb_le`).
- `Pool.P0258.goodTermP2_le`: `goodTermP2 ≤` P0246's `goodTermP` (P0255's `restD2_le_restDcap` and P0239's
  `restDcap_le_restD`), for a law of round kinds, `Λ ≥ 0`, `ρ₀, c ≥ 0`. The new bound is never weaker.

**Tests (`Pool/P0258/Tests.lean`).** On P0228's test instance `parΛ` (one copy, one thread, rate `1/2`):
`slot_expect_path2` with every parameter hypothesis discharged, once with the floor `xf = 0` (below the rate) and once
with `xf = 1/2` (equal to the rate, so the floor hypothesis holds with equality); and `goodTermP2_le`. On P0234's
informative instance `mpK` (`T = 1`, rate `1/8`): the machine-level statement `regret_le_absorbedP2` with every
hypothesis discharged jointly, the floor `xf = 1/8` equal to the rate and a path-dependent variance budget (as in
P0246's test). These show joint satisfiability only. **No test exhibits a strict improvement** (`goodTermP2 <
goodTermP` on some instance); the PR claims only `goodTermP2 ≤ goodTermP` (`goodTermP2_le`).
