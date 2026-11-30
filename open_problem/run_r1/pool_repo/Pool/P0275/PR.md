type: lemma
title: Rule margins for P0194 that meet BOTH the walk's margin link and the probing remainder's per-thread clock bound (P0262's F0; P0268's compatibility, which it left CLAIMED, now proved): margOf x u := Λr(min(curT x (u+1), D−1), u+1−E x) for any record margins Λr j m ≤ B j, Λbar j := max of B over the threads min(j, D−1) ≤ j' ≤ D−1 (antitone, attained, nonnegative); for P0268's ΛPc this gives margP with P0268's hΛ' (equality) and P0255's hΛn, hΛa, hΛ0 with ΛbarP j = max of ΛP j' (lenOf j') over min(j, D−1) ≤ j' ≤ D−1; plus nonnegativity of margP's process margins (P0255's margin-level hΛ0)
tags: margins, threads, assembly, upper-bound
depends: P0268, P0255, P0250, P0194, P0065

**Limitations up front.**
- Only the margins. Their size is not evaluated: `ΛbarP j` is P0250's `ΛP j' (lenOf j')` at the worst finer
  thread `j'`, and turning that into `Õ(√(nT))` per thread for P0261's parameters is P0262's F7, not done here.
- `margP` installs the margins on a `ParD` and changes no other field (`withΛ` replaces only `Λ`). That P0261's static
  side conditions therefore still hold for `margP` is NOT formalized here; it is expected because those conditions do
  not read `Λ`. What is proved is narrower: `ΛPc_margP` (`rfl`) shows that `ΛPc` itself does not read the margins.
  No machine-level statement is re-proved for `margP`.
- The clock bound reads `curT` at the next round, as P0255's `hΛn` does. P0238's `hΛ` (the current round) is not
  provided: with coarse restarts it is the obstruction P0255 removed.

**Why.** P0268 caps P0250's record margins at the thread lifetime, `ΛPc j m = ΛP j (min m (lenOf j))`, and states
(CLAIMED) that rule margins can then satisfy both its link `hΛ' : ΛPc(min(curT c (u+1), D−1), u+1−E c) ≤ Λ c u` and
the probing remainder's clock bound (P0255's `restD2_le` asks `Λ x c ≤ Λbar(curT x (c+1))` with `Λbar` antitone and
nonnegative). Here this is proved. The rule margin is the record margin itself, read at the next round's thread. For the
clock bound, `Λbar` must be antitone, and `ΛP j (lenOf j)` need not be. P0250's `wP j` sums over the threads
finer than `j`, so it shrinks for finer threads. But P0238's `lenOf` is not antitone: `lenOf 0 = T`, while
`lenOf 1 = Σ_{1 ≤ i ≤ Θn} Bt (i−1)`, which is at least `Bt 0 + Bt 1 > T` for P0261's epochs on a power-of-two horizon `T = Bt 0` when `Θn ≥ 2` (not formalized). So `Λbar` is the
RUNNING maximum over the finer threads, which is antitone by construction. The
next-round thread is clipped to `D − 1` (as in the link). `Λbar` clips its argument too, so no bound `curT ≤ D − 1`
is needed.

**Proved (`Pool/P0275/Margins.lean`).**
- Generic, for any `Λr : ℕ → ℕ → ℝ` and `B : ℕ → ℝ`:
  - `Pool.P0275.margOf E thr0 D Bt Λr x u` (definition above) and `Pool.P0275.Λbar D B j`
    (`sup'` of `B` over `Icc (min j (D−1)) (D−1)`).
  - `margOf_link`: the link, with equality.
  - `Λbar_anti`, `le_Λbar` (`B (min j (D−1)) ≤ Λbar j`), `Λbar_eq` (attained at some `j'` in that range),
    `Λbar_nonneg`, `margOf_nonneg`.
  - **`margOf_le_Λbar`**: if `Λr j m ≤ B j` for all `j, m`, then `margOf x c ≤ Λbar(curT x (c+1))` at every copy
    and round.
  - `withΛ`, `withMarg P Λr` (install the margins in a `ParD`), `withMarg_Λ` and `withMarg_hyps` (link, clock bound
    and antitonicity together).
- For P0268's family:
  - `Pool.P0275.margP P η L N G γ wE ρG T δ … Θn := withMarg P (ΛPc P …)`; `ΛPc_margP` (`rfl`: `ΛPc` reads no
    margin).
  - **`margP_hΛ'`**: P0268's `hΛ'` for `margP`, in the exact form of `run_bound_param_age` and
    `alg_expect_final_age` (with `withAlgG (margP …)`).
  - `ΛbarP j := Λbar D (fun j => ΛP j (lenOf Θn T Bt j))`.
  - **`margP_hΛn`**: P0255's `hΛn` for `withAlgG (margP …)` with `ΛbarP`, via P0268's `ΛPc_le`, under
    `cB, Lb, Ls, M ≥ 0`.
  - `ΛbarP_anti` (P0255's `hΛa`).
  - `wP_nonneg`, `ΛP_nonneg` and `ΛbarP_nonneg` (P0255's `hΛ0` of `restD2_le`, on `Λbar`), under
    `η, γ, wE, κ, xmin > 0`, `δ, Ls, Lb, Lc, Lt, M ≥ 0` and `θ ≥ 0`.
  - **`margP_Λ_nonneg`**: `∀ x c, 0 ≤ (withAlgG (margP …)).Λ x c`, under the same conditions. This is the margin-level
    `hΛ0 : ∀ x c, 0 ≤ P.Λ x c` that P0255's `probe_pathD2`, `probe_credit_pathD2`, `ΛMc_nonneg` and `MOfWc_le_MOfW`
    take on the process margins.

**Tests (`Pool/P0275/Tests.lean`).**
- Per-thread bounds `5, 1, 3` (not monotone):
  - `Λbar_B3_1`: `Λbar` at thread 1 is `3`, not its own bound `1` (the running maximum matters).
  - `Λbar_B3_0`: it is `5` at thread 0.
  - `Λbar_B3_clip`: it is `3` at thread 7 (clipping).
- `margOf_values`: on a one-thread process the margin at round `u` is `min(u+1, 2) + 3`, which depends on the round.
- An `example` applying `withMarg_hyps` to every `ParD`.
- An `example` giving, for `margP` and with concrete constants, the three margin hypotheses of P0255's `restD2_le`
  (`hΛ0`, `hΛa`, `hΛn`) together with the margin-level nonnegativity `margP_Λ_nonneg`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
