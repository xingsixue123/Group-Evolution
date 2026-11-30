type: lemma
title: Forced runs of unsampled copies fit whenever the actual run keeps one free slot per thread (pathwise, entry-order layout, via P0185's Vblk_forced_card_le); hence P0218's hfF and P0228's Fits event fail together with averaged probability ≤ T·D·δs + T·D·(Lt+1)·K·delta (P0221's bound), under P0185's hypotheses; no parameter choice
tags: overflow, forced-runs, upper-bound
depends: P0185, P0194, P0207, P0218, P0221, P0228, P0210

**What it is.** P0218's `hup_rec` (P0186's `hup` for P0194's process), and every walk-line bound built on it, needs two
no-overflow hypotheses on the round coins: the actual run fits before `T` (`hfA`; also P0228's `P(¬Fits)` term in
`badTerm`) and, for every UNSAMPLED comparator copy `c`, `c`'s forced run (P0218's `PL c`: layout `lastLay c`, forced
bits `forceS ωs c`, `forceF φ c`) fits before `T` (`hfF`). P0221 bounds the actual run's overflow for the machine's
`ovf`; nothing in the pool bounded the forced runs' overflow. This PR does, by a pathwise reduction to P0185's good
event of the actual run, so the forced runs cost nothing beyond P0221's bound.

**Proved (`Pool/P0257/Fit.lean`).**
- **`Pool.P0257.fits_forced`** (pathwise): if `P.lay = sortLay P.sl`, `ωs c = false`, and at round `u` every thread of
  the actual run has a free slot (`(blockMem (sp P ℓ ω ωs φ u) j).card + 1 ≤ sl j` for all `j`), then
  `Fits P.Lv P.sl (sp (PL P c) ℓ ω (forceS ωs c) (forceF P.K φ c) u)`. Any coin sequence `ω`. Proof: P0185's
  `Vblk_forced_card_le` (each block of the forced copy-last run exceeds the actual run's by at most one) after
  identifying the forced run's rule with the actual one (P0218's `rhD_PL`; slot coins and losses agree by `rfl`).
- `Pool.P0257.sp_eq_pre`: with `P.lay = sortLay`, P0194's start pools on `Pool.P0210.extR P rc₀ rc` (`u ≤ T`) are
  `startPools` of P0207's prefix run (rule `rhXR`, slot coins `zE`, layout `sortLay`) — P0207's `pool_eq`.
- `Pool.P0257.FitAll P T ℓ rc₀ ωs φ rc` (a `Prop`): the actual run fits at every round `< T` AND for every `c` with
  `ωs c = false` the forced run of `c` fits at every round `< T` (exactly the conjunction of P0228's `Fits` event and
  the `hfF` hypotheses of P0218's `hup_rec` for all copies).
- **`Pool.P0257.fitAll_of_goodAD`**: P0185's `GoodAD` of the prefix run at horizon `T` (any size bound) implies
  `FitAll` (the actual run fits since `|block| ≤ |block| + 1 ≤ sl`; the forced runs by `fits_forced`).
- **`Pool.P0257.sum_not_fitAll_le`**: under `P.lay = sortLay`, `P.IsLaw`, `0 < P.N` and P0185's hypotheses at horizon
  `NE = T` (exactly those of P0221's `sum_ovf_le`, stated for P0194's `ParD` instead of a machine `MPar`):
  `Σ_{ω2} wtv(pC ps q)(ω2) · Σ_{rc : Fin T → RC P} pw(wR P)(rc) · [¬FitAll (ωsC ω2) (φC ω2) rc]
  ≤ T·D·δs + T·D·(Lt+1)·K·delta(|ι|, q, R, kk, M0)`.
- `Pool.P0257.sum_not_le_of_imp`: for any event `G` implied by `FitAll` (for instance P0228's `Fits` event alone, or
  the forced-run part alone), its averaged failure probability is at most that of `FitAll`.

**Tests (`Pool/P0257/Tests.lean`).**
- On P0207's entry-order instance `parBig` (two copies, one thread of 53 slots), **joint satisfiability only** (no run
  can overflow there, so the free slot is never used): `goodAD_big` (a `GoodAD` witness on every run, horizon `2`, size
  bound `3`), `fitAll_big` (`fitAll_of_goodAD` applied to it: `FitAll` holds on every run), and `fitAll_instance`
  (`sum_not_fitAll_le` with every hypothesis discharged, P0221's choices `ps = 1`, `q = 0`, `kk = 0`, `M0 = S' = 16`;
  the right-hand side is P0221's test bound, above `1`, so not informative).
- Tight instances `parS s` (`parBig` with `s` slots), round `0`, nothing sampled (`ωs ≡ false`), copy `0` unsampled.
  `block0`, `blockF0`, `actual_block`, `forced_block` compute the round-`0` blocks: the actual run's block is empty,
  the forced run of copy `0` has exactly one member (copy `0`).
  - **`free_slot_needed`** (negative control, `s = 0`): the actual run FITS at round `0` but the forced run of copy `0`
    does NOT fit. So `fits_forced`'s hypothesis `|block| + 1 ≤ sl` cannot be weakened to `Fits` of the actual run.
  - **`tight_forced`** (tight positive control, `s = 1`): the free-slot hypothesis holds with equality (`0 + 1 ≤ 1`),
    `fits_forced` is applied, and the forced copy uses the free slot (forced block size `1 = sl`).
- `sum_not_le_of_imp` is not instantiated on `parBig` (elaborating the forced-run event there hits Lean's recursion
  limit); its proof is a pointwise indicator comparison.

**Limitations.**
- Entry-order layout `P.lay = sortLay P.sl` only (as P0185, P0207, P0218, P0221).
- No parameter choice: whether `T·D·δs + T·D·(Lt+1)·K·delta` is small is P0185/P0042's closed form (cf. P0079's and
  P0121's `delta_le` for other families); the probability tests are satisfiability only.
- The probability is averaged over the sampling/filter array (P0091's law); for a FIXED array the forced runs' overflow
  probability over the round coins is not bounded (nor is the actual run's — the same situation as P0221).
- The forced part covers ALL unsampled copies, not only grid comparator copies; any per-copy `hfF` follows by
  projection (`FitAll.2`).
- Under review elsewhere (not in the pool at submission): a walk-line expectation bound that lists the forced-run
  overflow probability as an open term; this PR is stated for P0194's objects so that it applies to any such form via
  `sum_not_le_of_imp`.
