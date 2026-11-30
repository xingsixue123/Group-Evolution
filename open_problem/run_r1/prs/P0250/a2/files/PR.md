type: lemma
title: ALG's term of P0217/P0234/P0245 (algT for P0225's withAlgG, e.g. the self-rounding ALG of P0236's finite twin) in expectation over P0194's round coins, for fixed sampling/filter bits: a concrete walk-shape family f(m) = A + B√m discharges every walk-shape hypothesis of P0242's per-run bound, giving algT ≤ wE·(T·(A/Bt₀ + B/√Bt₀) + E[Σ_{1≤j<D} ρ(A + B√Bt_j)·nBad_{j−1} + (A + B√Bt_{D−1})·nBad_{D−1}] + E[[G]·Σ_{u<T}((η/2)VR + slT)]) (per-thread weights; thread-dependent rule-margin budget) + wE·T·(P(¬FitA) + P(¬FitF) + 4|ι|(T+1)²e^{−Ls} + 2(T+1)²e^{−Lb} + (|ι|+1)(T+1)²e^{−Lc} + (T+1)²e^{−Lt}); E[nBad_j], E[[G]·ΣV] and the overflow probabilities are NOT bounded here
tags: assembly, expectation, design-z, walk, upper-bound
depends: P0242, P0234, P0228, P0226, P0222, P0218, P0216, P0231, P0240, P0225, P0186, P0065

**Limitations first.**
- **Fixed sampling/filter bits.** The expectation is over P0194's round coins only. P0217/P0234 take `E_arr` outside.
  `E_arr E[Σ_j nBad_j]` is P0207's `exp_walkRHS_round` territory. Bridging this file's `nbad` (P0242's run:
  `rhD`, `lay`, `zc`, `lev`) to P0207's form (entry-order layout, `levTh`, `rhXR`, `zE`) is **not done**.
  P0207 gives `E[NE·a₀ + Σ Bt(j−1)·nBad·a_j + nBad·c] ≤ NE·a₀ + M·count` with `Bt(j−1)·a_j ≤ M` and `c ≤ M`. This
  family meets that per thread with `Bt(j−1)·a_j ≤ ρ(A + B√Bt_j)` (`weight_le`).
- **Three terms stay open.**
  - `E[[G]·Σ_{u<T}V]`, where `V = (η/2)·VR + slT`. This is P0233/P0243's `vOK`; P0243, in review, bounds it per
    fitting round by `Cb`.
  - `P(¬FitA)`, no overflow of the actual run (P0221 bounds P0217's `ovf`, a related event).
  - `P(¬FitF)`, no overflow of the forced runs of the unsampled comparator copies (not bounded anywhere yet).
- **Whether `A` is √(T/n)·polylog is not checked here.** `A = θ + R(2αT + 2Γ) + (R+1)(2Ls/xmin + 2√(Ls·Θ·ρT/n)) + Lt/κ`
  (`Pool.P0250.AP`) contains P0226's `αT`, which has the horizon term `2δT(2L+1)/η`. For P0225's ρ⋆, `δ = ε`, so `ε`
  must be about `η/T` for `A` to be √(T/n)-scale. `B = (R+1)·2√(Ls·M)` (`BP`). The tests contain an arithmetic scale
  check only (`T = 10⁶`, `n = 100`: the horizon part is `2√(nT)` when `A = √(T/n)`, `B = 1`, `Bt₀ = T/n`).
- **Scale (revised after review).** The rule-margin budget is THREAD-DEPENDENT: `wP i` is exactly P0186's `hw` left
  side for thread `i`, `Σ_{j−1 ≥ i} Bt(j−1)·a_j + c`. So `wP i ≤ D·ρ·(A + B√Bt_{i+1})` (by `weight_le`). The process
  margins (hypothesis `hΛ'`) must dominate `ΛP` at the copy's current thread. These are fine-scale for fine threads,
  not the coarse `B√Bt₀`. The walk's bad-epoch part is charged PER THREAD (`rhs_le_thread`, `walkW`): a bad start of
  thread `j−1` costs `ρ(A + B√Bt_j)`. Two things remain:
  - `ΛP` still contains P0226's `αT` (with its horizon term `2δT(2L+1)/η`), `Wocc(age)` and the B̂ width, as P0242's
    `hΛ` requires.
  - Reaching `√(nT)` from `E[walkW]` needs per-thread bounds on `E[nBad_j]`. The natural input is
    `E[nBad_j] ≲ min(n·polylog, T/Bt_j)`, which gives `Σ_j ρB·min(n√Bt_j, T/√Bt_j) ≤ ρBD√(nT)`. Neither bound is
    proved here. The pathwise bound `nBad_j ≤ T/Bt_j` (number of epoch starts) is not stated.
  - Whether P0194's `Λ` is set to dominate `ΛP` is a parameter choice, not checked here.
- Further hypotheses: `1 ≤ A + B` (for P0186's `hfB` with `Bt(D−1) = 1`), `0 ≤ Θ·(ρ·TT/nn)`. All other hypotheses are
  P0242's `run_bound_occ`'s. (`1 ≤ ρ` is no longer needed and was removed.)
- **Coverage gap (conceded).** `run_bound_param`, `alg_expect_param`, `prob_not_goodAll` and `alg_expect_final` are
  not instantiated on a concrete run, as for P0242/P0235. The joint satisfiability of `hΛ'` (process margins ≥ `ΛP`)
  with `h1`, `hT`, `BtHyp`, the `cstar` facts and P0242's occupancy hypotheses on a `withAlgG` instance is not
  exhibited in Lean. The generic step `alg_expect_of` and the deterministic lemmas (`hbig_P`, `hsmall_P`, `hfB_P`,
  `wP`, `rhs_le_thread`, `walkW`, `Wocc_le`) are instantiated.

**Why.** P0217 reduces the machine's regret to open terms, and P0234/P0246 absorb the probing credit. P0245 plugs
P0236's finite twin in: `algT(twin) ≤ algT(withAlgG … ρStar) + wE·T·ovf`, with "no bound on the self-rounding ALG's
term". P0242 gives the per-run walk bound for `withAlgG`, but with the walk-shape parameters (`ff`, `aa`, `cc`, `w`,
`Λ'`) as hypotheses. P0226/P0235/P0242 all list "whether one parameter family meets all of them" as unchecked. This PR
(1) exhibits such a family and evaluates the walk's right-hand side, and (2) takes the expectation over the round coins
of P0234's `algTerm` for `withAlgG`, with all concentration failures of the good event collected.

**Proved.**
`Pool/P0250/AlgExp.lean`:
- **`Pool.P0250.alg_expect_of`** (generic, any `ParD`): if on a decidable event `G` of the `T`-coin path
  `Σ_{u<T}(aPol − ℓ_u(i)) ≤ rest`, then `algTerm ≤ wE·E[[G]·rest] + wE·T·P(¬G)` (P0228's `marg`; off `G` the gap is
  at most `T`).

`Pool/P0250/WalkParam.lean`:
- `ffP A B m = A + B√m`, `aaP A B Bt j = A/Bt j + B/√(Bt j)`, `ccP = A + B√(Bt(D−1))`, and the thread-dependent budget
  `wP i = Σ_{1≤j<D} [i ≤ j−1]·Bt(j−1)·aaP j + [i ≤ D−1]·ccP` (P0186's `hw` left side of thread `i`).
- `hbig_P` (`m ≥ Bt j > 0 ⇒ f(m) ≤ m·a_j`), `hsmall_P`, `hw_P` (with equality), `hfB_P` (under `Bt(D−1) = 1`,
  `1 ≤ A + B`), `aaP_nonneg`, `ccP_nonneg`.
- **`weight_le`**: `Bt(j−1) ≤ ρ·Bt j ⇒ Bt(j−1)·a_j ≤ ρ(A + B√Bt_j)`. `walkW` (the per-thread weight),
  `walkW_nonneg`.
- **`rhs_le_thread`**: `T·a₀ + Σ_{1≤j<D} Bt(j−1)·nb(j−1)·a_j + nb(D−1)·c ≤ T·(A/Bt₀ + B/√Bt₀) + walkW(nb)`.
- `Wocc_le`: `Wocc(m) ≤ (2Ls/xmin + 2√(Ls·Θ·(ρT/n))) + 2√(Ls·M)·√m` (`sqrt_add_le'`).
- `AP`, `BP` (the constants for P0242's `hf`), `ΛP` (the margins for `hΛ`), `nbad` (P0242's `nBadB` as a real).
- **`run_bound_param`**: P0242's `run_bound_occ` with `ff, aa, cc, w, Λ'` := this family. Every walk-shape hypothesis
  is discharged (`w = wP` thread-dependent). On the good events,
  `Σ_{u<T}(aPt − ℓ_u(i) − V) ≤ T·(A/Bt₀ + B/√Bt₀) + walkW(nbad)`.
- `GoodAll` (the eight path events of P0242's bound as one predicate), `FitA`, `FitF`.
- **`alg_expect_param`**: `algTerm ≤ wE·E[[GoodAll]·(the right side above + Σ_{u<T}V)] + wE·T·P(¬GoodAll)`.
- **`prob_not_goodAll`**: `P(¬GoodAll) ≤ P(¬FitA) + P(¬FitF) + 2·|ι|·2(T+1)²e^{−Ls} + 2(T+1)²e^{−Lb} +
  |ι|(T+1)²e^{−Lc} + (T+1)²e^{−Lc} + (T+1)²e^{−Lt}`, from P0218's `prob_not_goodRec` (slot + forced-run events),
  P0216's `prob_not_goodB`, P0231's `prob_not_ixGood_all`/`_meta` and P0240's `prob_not_goodHT`.
- `split_good` (averaging `C + K·nb + V` on an event; used with `K = 1`, `nb = walkW`).
- **`alg_expect_final`**: the title's bound.

**Tests (`Pool/P0250/Tests.lean`).**
- Positive controls of `hbig_P` (`A = B = 1`, `Bt₀ = 4`, `m = 9`: `f(9) = 4 ≤ 27/4`, with `ffP_9`, `aaP_0` evaluated),
  `hsmall_P`, `hfB_P` and `Wocc_le` at a concrete point (two-thread schedule `bt4`).
- **Negative control** `hbig_fails_short`: for a record shorter than its thread's epoch (`m = 1 < Bt₀ = 4`),
  `f(1) = 2 > 1·a₀ = 3/4`. So `hbig_P`'s hypothesis `Bt j ≤ m` is needed.
- **Thread-dependent budget**: `wP_fine` (`wP 1 = 2`), `wP_coarse` (`wP 0 = 10`), `wP_fine_lt_coarse` on `bt4`.
- `rhs_le_thread` instantiated on `bt4` and `walkW_bt4` (`= 10`, below the coarse `rhs_le` weight `24`).
- Scale check (arithmetic only): `10⁶·(100/10⁴ + 1/√10⁴) = 2·√(100·10⁶)`.
- `alg_expect_of` instantiated on P0194's `par` with `G = True` and the trivial bound `rest = 2`.
