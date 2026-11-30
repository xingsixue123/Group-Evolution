type: lemma
title: Concentration of the slot estimates of P0088's one-free-query process (Freedman/Bernstein-type, variance S per round, union bound over copies and windows with window-length widths), and the cover sandwich: on the good event estimated chain covers are true covers with margin θ + (len+1)·z(lifespan)
tags: concentration, one-free-query, estimation, pool, upper-bound
depends: P0088, P0070, P0023, P0030, P0068

**Limitations up front.**
- No regret bound, no certificate transfer for a full walk, no machine. This PR is P0083's planned step FO4
  (concentration of slot-IW estimates) for the **one-level** process of P0088, plus the deterministic half of FO5 (an
  estimated cover implies a true cover). The threaded (P0065) analogue of P0088's process (FO2) is not done here.
- The losses are in `[0, 1]`, the slot draws are uniform and independent (P0070's `wR` with `μ ≡ 1/S`), and the
  sampling and filter bits are fixed. Averaging over them is outside.
- `Ctrue` is the copy's true loss **over the epochs in which it occupies a slot**. `trueOn_eq_of_present` identifies it
  with the full true loss on epochs where the copy is a member and the pool fits in the slots. Linking this to
  lifespans in certificates (P0061-style) is not done here.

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
- Two-sided (conditional mean exactly `0`, `|X| ≤ c`): `Pool.P0097.tail_abs_adSum`, `Pool.P0097.tail_abs_adSum_all`.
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
- **`Pool.P0097.tail_estimate`**: for `e₁ < e₂ ≤ A` and `0 ≤ z ≤ 2(e₂−e₁)B`,
  `P(|errE x e₁ e₂| ≥ z) ≤ 2 exp(−z²/(4S(e₂−e₁)B))`.
- **`Pool.P0097.tail_err`**: for every `z ≥ 0`, `≤ 2 exp(−min(z²/(4S(e₂−e₁)B), z/(2S)))` (Bernstein form).
- **`Pool.P0097.prob_bad_le`** (union bound, window-dependent widths). Let `z : ℕ → ℝ` be a width depending on the
  window length `d` (in epochs), with `min(z(d)²/(4S·dB), z(d)/(2S)) ≥ L` for all `d ≥ 1`. Then
  `P(∃ x, ∃ e₁ < e₂ ≤ A, |errE x e₁ e₂| ≥ z(e₂ − e₁)) ≤ |ι|·(A+1)²·2e^{−L}`.
  - For example `z(d) = max(√(4S·dB·L), 2S·L)` with `L = log(2|ι|(A+1)²/δ)`: probability `≤ δ`, and widths
    `√(S·dB)·polylog`, growing like the square root of the window.
- **`Pool.P0097.covered_true_of_good`**: let `z` be nondecreasing and nonnegative. On the good event (every error over
  a window `[e₁, e₂)` with `e₂ ≤ A` is `< z(e₂ − e₁)`), and for merge times `t ≤ A`, an estimated chain cover of `j`
  with margin `θ'` (data `Cfin`) is a chain cover with margin `θ' + (len + 1)·z(t − E j)` under the true data `Ctrue`
  (`Lint_err`, `covered_of_close`). The widening scales with `j`'s lifespan, as PR23's margins do.
- `Pool.P0097.trueOn_eq_of_present`: if `x` is a member of the start pool in every epoch of the window and the pool fits
  in the slots, `trueOn` is `x`'s true loss `Σ_a Σ_r ℓ (aB + r) (arm x)`.

## Tests (`Pool/P0097/Tests.lean`)

- Non-vacuity: `tail_abs_adSum` applied to a fair `±1` random walk (mean `0`, second moment `1`).
- **Negative control:** with a constant increment `1` (mean `1`, so the mean hypothesis fails), `P(adSum₄ ≥ 4) = 1`,
  which exceeds the bound `e^{−1}`. The mean hypothesis cannot be dropped.
- `covered_of_close` with identical data and `w = 0` recovers the cover.
- `GoodOrd` holds for P0088's plain and copy-last orders.

## What this gives, and what remains (CLAIMED, not formalized here)

- With P0088's `runO_eq_pools`, the one-level one-free-query process is P0052's process on `Cfin`. On the good event its
  covers are true covers up to `(len+1)·z`. So the K-query certificates (P0061) and pool-size bounds (P0052, P0053)
  should transfer with the margin widened by `(len+1)·z(lifespan) = Õ(√(S·B·lifespan))`.
- Remaining for a one-free-query one-level learner:
  - certificate transfer with cover data agreeing only off the copy (P0083's congruence, P0088's `runO_erase`);
  - the good-run probability with adapted covers;
  - Hedge on IW losses;
  - the assembly and machine (P0071/P0078/P0087 analogues).
