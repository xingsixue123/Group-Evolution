type: lemma
title: Coin-law step for P0201's machine on P0194's per-thread process (P0166's C10 for dzRun, part 3): under MPar.Intended m T, the machine's expected loss over machine rounds 0..T is at most E[1 + Σ_{u<T} ℓ_{u+1}(play_u) + T·[some start pool overflows]], the expectation over i.i.d. round coins with P0194's weights wR and P0091's Bernoulli law on the sampling/filter coin array (horizon T)
tags: machine, coin-model, threads, upper-bound, assembly
depends: P0206, P0205, P0201, P0194, P0116, P0091, P0084, P0082, P0050, P0048

**Why.** P0206 (merged) proves that P0201's machine runs P0194's process on every coin path where the start pools fit,
with the process driven by explicit maps of the machine's coins. This PR turns that pathwise statement into a statement
about the machine's expected loss (P0001's `expLoss`). The machine's coin law is P0050's `CoinAlg.W`. The result is an
expectation of the process's loss under the two laws the analysis uses: P0194's round-coin weights `wR`, and P0091's
coin law `wtv (pC ps q)` on P0116's array, which is the law P0185/P0200's bad-point counts are stated for. It is the
dzRun analogue of P0116's coin-law step for P0078. After P0210 (in review), a follow-up composes it with P0210's
regret split to bound the machine's regret.

**Limitations first.**
- **Overflow is not bounded here.** The bound contains `T·[some start pool before T overflows Ns]` inside the
  expectation. Its probability is not estimated.
- **Upper bound only, one dummy round.** The `1` is P0201's dummy machine round `0`. The process sees the losses
  `ℓ(·+1)` (P0206's `sh`).
- **Horizon.** The array has P0116's horizon `NE = T`. The regime is P0201's `MPar.Intended m T` (it includes the caps
  for `T` process rounds and `κl = wK`).
- The internal statements (`path_le`, `sum_expLoss_le`, `sum_expLoss_le_wR`) use P0206's `Hyp` and explicit caps; the
  exported one uses `MPar.Intended`.

**Proved (`Pool/P0214/CoinLaw.lean`).**
- `Pool.P0214.FitAll`; **`Pool.P0214.path_le`** (per machine coin path: machine loss over rounds `0..T` ≤ `1` + the
  process's loss over `0..T−1` + `T·[¬FitAll]`, from P0206's `act_run`).
- Weights: `μM_apply`, `νM_apply` (P0201's coin laws factor into kind × draw × BASE action × BASE update × day bits).
- Locality: `rcOf`, `extRC`, `jsOf`, `arrM` (machine coins ↦ round coins and P0116's array); `agree_R`, `agree_S`
  (with P0205's `AgreeS'`); `FitP`, **`Pool.P0214.Hf`** (the per-coin integrand: `1 + Σ_{u<T} ℓ_{u+1}(play u) +
  T·[¬FitP]`, with the process driven by `extRC rc₀ rc`, P0082's `ωsC arr`, `φC arr`); `pathRHS_eq`.
- Change of variables: `wK'`, `splitE`, `wK'_nonneg`, `sum_wK'`, `W_split`, `sum_split_coins`, `sum_cons` (the dummy
  round's round coin integrates out), `sum_js` (the day bits marginalize to P0091's array law, via P0116's `σT`/`arrOf`
  and P0084's sum lemmas), `W_nonneg`.
- **`Pool.P0214.sum_expLoss_le`**: `Σ_{t ≤ T} expLoss ≤ Σ_arr wtv(pC ps q) arr · Σ_{rc : Fin T → RC} (Π_u wK'(rc u)) ·
  Hf rc arr` (under `Hyp` and caps).
- `wK'_eq_wR` (when `κl = wK`), `sum_expLoss_le_wR`.
- **`Pool.P0214.sum_expLoss_le_intended`**: under `MPar.Intended m T`, the same with P0194's `wR`.

**Tests (`Pool/P0214/Tests.lean`).** On P0206's two-copy intended instance `mq2` (horizon `9`): `bound_instance`
(the hypotheses of `sum_expLoss_le_intended` hold), `weights_instance` (`wK' = wR`), `Hf_ge_one` (the integrand is at
least `1`). Positive control `rhs_zero_loss`: with zero losses on `mq2` (every start pool fits, `Ns = 2 = |ι|`) the
right-hand side equals exactly `1`, far below the trivial `T + 1 = 10`, so the bound is informative. Overflow control
`overflow_exercised`: on `mq0` (= `mq2` with `Ns = 0`, still intended: `intended_mq0`) and the array sampling every copy, copy `0` is a
start-pool member at round `0`, so `FitP` fails and the integrand is at least `T + 1 = 10`.
