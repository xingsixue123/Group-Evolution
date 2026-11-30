type: lemma
title: P0236's finite twin plugged into P0201's machine (P0217's ALG term): with the finite-state ALG, algT ≤ (the same sum for P0225's self-rounding ALG) + wE·T·ovf, on every sampling/filter array; and the machine's memory with the twin's state count made explicit (O((Ns+1)(L+1)·log(KM·Imx·Bmx·|ι|) + Ns²·log TT) bits on top of P0201's other terms: logarithmic in KM, Imx, Bmx, |ι|, linear in (Ns+1)(L+1), quadratic in Ns; polylog(nT) only when Ns, L are polylog); no bound on the self-rounding ALG's term
tags: assembly, design-z, finite-state, memory
depends: P0236, P0217, P0201, P0225, P0228, P0202

**Limitations first.**
- This PR moves P0217's ALG term `algT` from the finite-state machine to P0225's self-rounding ALG
  (`PG = withAlgG … ρStar`). It does **not** bound the self-rounding ALG's term. That is the walk line
  (P0226/P0235 instance with P0225/P0240's withAlgG ports, expectation, parameters), which is not done here.
- The overflow term is `wE·T·ovf(mTwin …)`, P0217's per-array `ovf` for the twin machine. Its expectation is not
  bounded here. P0221's bound should apply because the pools do not depend on ALG (`sp_swap`), but that is not
  instantiated here.
- Hypotheses of `algT_twin_le`: `T ≤ 2^L`, `T ≤ KM`, P0215's level conditions (`0 < D`, `0 < Lv`,
  `lev + 1 < Lv`), `0 < G`, `0 < γ`, `0 < wE`, `0 < ε`, `0 ≤ η`, `0 ≤ M0.P.wE` and `IsLaw` for the twin machine's
  parameters. The twin's capacity is `S = Ns + 1` entries, so every fitting round (members ≤ Ns) leaves room for
  BASE's meta-arm, as P0236's `aPol_twin` requires (active set ≤ S − 1).
- The memory corollary is a plain inequality. Whether it is polylog depends on the final parameters: KM ≈ T,
  `Bmx = ⌊G/(wE·γ)⌋`, `Imx = ⌊(η/G)·Bmx/ε⌋ ≈ η/(wE·γ·ε)`, with `L = ⌈log₂ T⌉` (all inside logarithms, except the `L + 1` exponent,
  which gives `(Ns+1)(L+1)·log₂(…)` bits).
- Tests instantiate `algT_twin_le` on P0206's two-copy instance `mq2` with `T = 1` (`L = 0`, `KM = 1`) and with
  `T = 2` (`L = 1`, `KM = 2`, so the prefix sum contains a nonempty prefix). These are satisfiability checks only; the
  bound is not informative there. There is NO negative control of `FitU` (a run whose members exceed `Ns`): it would
  need an explicit pool computation for a modified `mq2` with `Ns = 0`, which is not in the pool. `FitU` is just the
  card bound `∀ v ≤ u, |members| ≤ Ns`, and its failure is charged to `ovf`.

**Why.** P0236 (merged) built a FINITE-state ALG (`withTwin`) that plays exactly like P0225's self-rounding ALG on
runs whose active sets fit in `S − 1`. P0217 (merged) reduces the machine regret on P0194's process to
`1 + T·E[ovf] + (wB + Σx)·Reg(Sub BASE) + E_arr[algT + slotT]`, where `algT` is ALG's policy-loss term (P0234 also
absorbs the probing multiplier into the same algT). For the final machine, ALG must be finite-state, i.e. P0201's
machine must be built from `withTwin`. The walk-line bounds (P0226, P0235, P0240, P0231, P0225's learner
inequality) are about the self-rounding ALG `PG`. This PR is the bridge between the two. On fitting paths the twin
machine's `algT` equals the self-rounding ALG's. On non-fitting paths it pays at most `wE·1` per round, and those
paths are contained in P0217's overflow event (only this inclusion, {prefix does not fit} ⊆ {full-horizon overflow},
is proved and used, in `hov`).

**Proved** (`Pool/P0245/Glue.lean`):
- `Pool.P0245.mTwin M0 η ε L N G γ wE KM`: P0201's machine parameters `M0` with `M0.P`'s ALG replaced by
  `withTwin M0.P η ε L N G γ wE (M0.Ns + 1) KM`; every other field is `M0`'s.
- `Pool.P0245.sp_swap`, `Pool.P0245.wR_swap`: an ALG swap changes neither the start pools nor the round-kind law
  (so `pw (wR …)` agree).
- `Pool.P0245.aPol_nonneg`: ALG's policy loss is nonnegative.
- `Pool.P0245.FitU`: the start pools of rounds `≤ u` have at most `Ns` members on the coin prefix `ω'`.
- **`Pool.P0245.algT_twin_le`**: for every array `arr`,
  `algT (mTwin …) T ℓ rc₀ i arr ≤ Σ_{u<T} Σ_{ω'} pw(wR PG) ω'·(M0.P.wE·(aPol_PG(…, extR PG rc₀ ω', u) − ℓ_u(i)))
  + M0.P.wE·T·ovf (mTwin …) T ℓ rc₀ arr`.
  The proof is per prefix: if the prefix fits, P0236's `aPol_twin` gives equality; otherwise the difference is
  ≤ `wE·pw`, and the summed indicator of non-fitting prefixes is ≤ `ovf` (P0202's `sum_pw_prefix`, P0194's
  `sp_congr`).
- **`Pool.P0245.logb_card_twin_le`**: `log₂|σA(mTwin)| ≤ log₂(KM+1) + log₂(KM·Imx+1) +
  (Ns+1)·log₂((|ι|+1)·((KM·Bmx+1)(KM·Imx+1))^(L+1) + 1)` (from P0236's `card_withTwin`).
- **`Pool.P0245.memBits_mTwin_le`**: P0201's `memBits_mach_le` for `mach (mTwin …)` with ALG's term replaced by the
  bound above. Memory = BASE's bits + pool + counts + twin + clock + round-kind coin + `log₂ N`.

`Pool/P0245/Tests.lean`: `mTwin`'s ALG is `withTwin` by `rfl`; full instances of `algT_twin_le` on `mq2`
(every hypothesis discharged, with `T = 1`, `L = 0`, `KM = 1` and with `T = 2`, `L = 1`, `KM = 2`) and of
`memBits_mTwin_le`; a positive control of
`FitU` (`Ns ≥ |ι|`); `Bmx 1 1 (1/4) = 4`.
