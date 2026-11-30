type: lemma
title: Concentration of the slot estimates of P0088's one-free-query process (Freedman/Bernstein-type, variance S per round, union bound over copies and windows with window-length widths), and the cover sandwich: on the concentration event estimated chain covers are covers under Ctrue (true losses over slot-occupied epochs only) with margin θ + (len+1)·z(lifespan)
tags: concentration, one-free-query, estimation, pool, upper-bound
depends: P0088, P0070, P0023, P0030, P0068

**Limitations up front.**
- No regret bound, no certificate transfer for a full walk, no machine. This PR is P0083's planned step FO4
  (concentration of slot-IW estimates) for the **one-level** process of P0088, plus a deterministic step toward FO5: an
  estimated cover implies a cover under `Ctrue`, the true loss **counted only over the epochs in which the copy occupies
  a slot**. This is not yet a cover under the true cumulative losses (P0061's `cumL`), see the next bullet. The threaded (P0065) analogue of P0088's process (FO2) is not done here.
- The losses are in `[0, 1]`, the slot draws are uniform and independent (P0070's `wR` with `μ ≡ 1/S`), and the
  sampling and filter bits are fixed. Averaging over them is outside.
- `Ctrue` is the copy's true loss **over the epochs in which it occupies a slot**. It depends on the run (slot draws,
  pools), and it is `0` on every epoch whose start pool overflows the `S` slots (`trueOn_eq_zero_of_overflow`; a test
  shows `trueOn = 0` on a concrete overflowing epoch). `trueOn_eq_of_present` identifies it with the true loss on a
  window where the copy is a member in every epoch and the pool fits in the slots. To turn `covered_true_of_good` into a
  cover under the true cumulative losses, one still needs, on the cover's intervals: (i) **no overflow** on `[E j, t)`,
  a good-run event with estimate-driven merges whose probability is NOT proved (P0063 assumes fixed cover data); and
  (ii) **persistence**: every chain member and `j` is a pool member in every epoch since its entry, a lemma NOT proved
  here. Neither is assumed by `covered_true_of_good`.

**Relation to P0092** (merged while this was being written). P0092 is range-based Azuma–Hoeffding for adapted coin
sums: deviation `b√(T)` for increments in `[−b, b]`. The generic part here (`AdaptedTail.lean`) is variance-sensitive:
- Freedman/Bernstein-type, `exp(−min(x²/(4V), x/(2c)))` with `V` the sum of conditional second moments;
- for slot estimates `V = S·len` instead of `S²·len`, which saves the factor `√S` that P0092's limitations mention.

The application to a concrete slot process (P0092's "CLAIMED application") is in `SlotConc.lean`.

## Generic: adapted sums over a product coin law (`Pool/P0097/AdaptedTail.lean`)

Coins `ω : Fin T → Y` with weight `Pool.P0070.wR μ ω`. The increment of round `u` is `X u p y` (`p` = earlier coins),
and `Pool.P0097.adSum X T ω` is the partial sum.
- `Pool.P0097.sum_exp_adSum`: conditional mean `≤ 0`, conditional second moment `≤ b u` and `κX ≤ 1` give
  `E[exp(κ·adSum)] ≤ exp(κ²·Σ_{u<T} b u)` (via P0023's `sum_exp_le`).
- `Pool.P0097.tail_adSum`: for `0 ≤ x ≤ 2V/c`, `P(adSum ≥ x) ≤ exp(−x²/(4V))`.
- `Pool.P0097.tail_adSum_all`: for every `x ≥ 0`, `P(adSum ≥ x) ≤ exp(−min(x²/(4V), x/(2c)))`.
- Two-sided, all deviations (conditional mean exactly `0`, `|X| ≤ c`): `Pool.P0097.tail_abs_adSum_all`.
- `Pool.P0097.adSum_eq_sum`: the recursive sum is `Σ_u X u (prefix of ω before u) (ω u)`.
- `Pool.P0097.sum_wR`, `Pool.P0097.wR_nonneg`.

## Cover sandwich (`Pool/P0097/CoverClose.lean`)

- `Pool.P0097.Close E C C' F w lo hi`: every interval loss `Lint · f e₁ e₂` of a copy `f ∈ F` with `E f ≤ e₁`,
  `lo ≤ e₁ ≤ e₂ ≤ hi` differs by at most `w` between `C` and `C'`.
- `Pool.P0097.pieceSum_close`: chain sums starting at or after `lo` and ending by `hi` differ by at most
  `(chain length)·w`.
- **`Pool.P0097.covered_of_close`**: if `w ≥ 0` and the data are close on `F` and on `j` inside `j`'s lifespan
  `[E j, t]`, then P0030's `Covered E C t θ F j len` implies `Covered E C' t (θ + (len + 1)·w) F j len`.

## Application to P0088's process (`Pool/P0097/SlotConc.lean`)

Fix a slot order `ord` with `Pool.P0097.GoodOrd ord` (each pool member listed exactly once; `goodOrd_plain`,
`goodOrd_last` for P0088's two orders), losses in `[0, 1]` and `S ≥ 1`, `B ≥ 1`.
- `Pool.P0097.Xerr x e₁ e₂`: the per-round error increment of copy `x`'s estimate over the epoch window `[e₁, e₂)`.
  The observation list is computed from the earlier draws (`Lst`, equal to the actual one by P0088's `runO_ylocal`,
  `Lst_pre`).
  - `mean_Xerr`: conditional mean `0` (P0088's `mean_round`, `mean_centered`).
  - `sq_Xerr`: conditional second moment `≤ S` on the window (`sq_centered`).
  - `abs_Xerr`: `|Xerr| ≤ S`.
- **`Pool.P0097.adSum_Xerr`** (identity): for `e₁ ≤ e₂`, `e₂·B ≤ T`, the adapted sum equals `errE`, i.e. the estimate
  minus `trueOn`:
  `(Cfin x e₂ − Cfin x e₁) − trueOn x e₁ e₂`. Here `Cfin` is P0088's realized estimate, and `trueOn` is the true loss
  over the window's epochs in which `x` occupies a slot (via `Cfin_eq_sum`, `sum_range_mul_eq`, `sum_Ginc_epochs`).
- **`Pool.P0097.tail_err`**: for `e₁ < e₂ ≤ A` and every `z ≥ 0`,
  `P(|errE x e₁ e₂| ≥ z) ≤ 2 exp(−min(z²/(4S(e₂−e₁)B), z/(2S)))` (Bernstein form; for `z ≤ 2(e₂−e₁)B` the minimum is
  the Gaussian term). An earlier separate Gaussian-range lemma `tail_estimate` was removed as implied by it.
- **`Pool.P0097.prob_bad_le`** (union bound, window-dependent widths). Let `z : ℕ → ℝ` be a width depending on the
  window length `d` (in epochs), with `min(z(d)²/(4S·dB), z(d)/(2S)) ≥ L` for all `d ≥ 1`. Then
  `P(∃ x, ∃ e₁ < e₂ ≤ A, |errE x e₁ e₂| ≥ z(e₂ − e₁)) ≤ |ι|·(A+1)²·2e^{−L}`.
  - For example `z(d) = max(√(4S·dB·L), 2S·L)` with `L = log(2|ι|(A+1)²/δ)` gives probability `≤ δ` (this example
    and its arithmetic are not formalized). The width is `√(4S·dB·L)` (√ of the window) only when `dB ≥ S·L`; for
    shorter windows it is `2S·L`, i.e. `S·polylog`, so the widening of young copies is at least `(len+1)·2S·L`.
- **`Pool.P0097.covered_true_of_good`**: let `z` be nondecreasing and nonnegative. On the concentration event (every error over
  a window `[e₁, e₂)` with `e₂ ≤ A` is `< z(e₂ − e₁)`), and for merge times `t ≤ A`, an estimated chain cover of `j`
  with margin `θ'` (data `Cfin`) is a chain cover with margin `θ' + (len + 1)·z(t − E j)` under the true data `Ctrue`
  (`Lint_err`, `covered_of_close`). The widening scales with `j`'s lifespan, as PR23's margins do.
- `Pool.P0097.trueOn_eq_of_present`: if `x` is a member of the start pool in every epoch of the window and the pool fits
  in the slots, `trueOn` is `x`'s true loss `Σ_a Σ_r ℓ (aB + r) (arm x)`.
- `Pool.P0097.trueOn_eq_zero_of_overflow`: if every epoch of the window overflows the slots, `trueOn` is `0`.

## Tests (`Pool/P0097/Tests.lean`)

- Non-vacuity: `tail_abs_adSum_all` applied to a fair `±1` random walk (mean `0`, second moment `1`).
- **Negative control:** with a constant increment `1` (mean `1`, so the mean hypothesis fails), `P(adSum₄ ≥ 4) = 1`,
  which exceeds the bound `e^{−1}`. The mean hypothesis cannot be dropped.
- `covered_of_close` with identical data and `w = 0` recovers the cover.
- `GoodOrd` holds for P0088's plain and copy-last orders.
- On a concrete process (two copies entering at epoch 0, `B = 3`):
  - **positive control:** with `S = 2` slots, `trueOn` over epoch 0 is the copy's true loss;
  - **negative control:** with `S = 1` slot the pool overflows and `trueOn = 0` whatever the losses, documenting that
    `Ctrue` counts only slot-occupied epochs;
  - `tail_err` instantiated on this process.

## What this gives, and what remains (CLAIMED, not formalized here)

- With P0088's `runO_eq_pools`, the one-level one-free-query process is P0052's process on `Cfin`. On the concentration event its
  covers are covers under `Ctrue` up to `(len+1)·z`; under no overflow and persistence (both unproved) these are covers
  under the true losses. So the K-query certificates (P0061) and pool-size bounds (P0052, P0053)
  should transfer with the margin widened by `(len+1)·z(lifespan) = Õ(√(S·B·lifespan))`.
- Remaining for a one-free-query one-level learner:
  - certificate transfer with cover data agreeing only off the copy (P0083's congruence, P0088's `runO_erase`);
  - the good-run probability with adapted covers;
  - Hedge on IW losses;
  - the assembly and machine (P0071/P0078/P0087 analogues).
