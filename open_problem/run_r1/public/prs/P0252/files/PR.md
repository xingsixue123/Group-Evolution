type: lemma
title: The two fit hypotheses of P0242's run_bound_occ (hfit: the actual run fits; hfF: every unsampled copy's forced copy-last run fits) follow from P0185's GoodAD, because forced runs are the actual run plus one copy and GoodAD leaves one free slot per thread block; hence, for every fixed round-coin prefix, both fail with array probability ≤ P0221's overflow bound T·D·δs + T·D·(Lf+1)·K·delta
tags: assembly, design-z, overflow, forced-runs
depends: P0185, P0176, P0065, P0207, P0218, P0221, P0242

**Limitations first.**
- The statements are about the run of a given P0194 parameter set `P` (resp. `m.P` for an MPar `m`). P0242's
  `run_bound_occ` is stated for `withAlgG P … ρG`, and the finite-state machine (P0245's `mTwin`) uses
  `withTwin`. Their pools are the same (P0245's `sp_swap`), but the transfer of `FitsAll` between these parameter
  sets (actual run and `PL` forced runs) is not done here.
- Entry-order layout (`P.lay = sortLay P.sl`) is needed for the actual run (`fits_actual`), as in P0221. The forced
  runs use P0218's `PL P c` (layout `lastLay`) and need no layout hypothesis.
- `prob_not_fitsAll` is for a FIXED round-coin prefix `rc` (expectation over the sampling/filter array only), in the
  same form as the per-prefix step `hrc` inside P0221's `sum_ovf_le`. Averaging over round coins is not done here.
- The hypotheses of `prob_not_fitsAll` are exactly those of P0221's `sum_ovf_le` (minus `hcap`, which is not
  needed). The bound is P0185's `prob_notGoodAD_le`. Nothing about its size is new.
- Both fit lemmas are stated on the coin path `extω rc0 rc` (the prefix `rc` extended by `rc0`). P0242's
  `run_bound_occ` takes an arbitrary path `ω`, so it is used with `ω := extω rc0 rc`, the natural choice for prefix
  expectations. For other paths, nothing is claimed here.
- The process-level tests use P0221's tiny instance `mB` (horizon 2, two copies). There every run fits regardless of
  `GoodR`, so they are satisfiability checks of the hypotheses. The "+1 forced copy" content is tested separately on
  explicit pools (see Tests below), not on a non-trivial forced run of the process.

**Why.** P0242 (merged) gives the per-run walk bound `run_bound_occ` for the self-rounding ALG on P0194's process.
Two of its good-event hypotheses are not concentration events: `hfit` (every start pool before `T` fits P0176's
`Fits`) and `hfF` (for every unsampled comparator copy `c`, the forced run `sp (PL P c) … (forceS ωs c)
(forceF φ c)` fits). P0221 bounds the probability of overflow of the actual run through P0185's `GoodAD`, but nothing
in the pool gave `hfF`. This PR shows that `GoodAD` (which already asks for `card + 1 ≤ sl j`, one spare slot per
block) gives both. The forced run is the actual run plus `c`, via P0065's `startPools_erase` and P0176's
`dz_forced_erase` + `dz_free_eq` (the copy-last layout without the forced copy is the entry-order run). So the
expectation step of the walk line can pay both fit events with P0221's existing bound.

**Proved** (`Pool/P0252/Fits.lean`):
- `Pool.P0252.GoodR P ℓ T S rc ωs φ`: P0185's `GoodAD` for P0194's run on the prefix `rc` (P0207's prefix rule
  `rhXR` and slot coins `zE`), the event P0221 uses.
- `Pool.P0252.sBE_PL`, `Pool.P0252.BhE_PL`, `Pool.P0252.rhXR_PL`: P0207's recomputed BASE state, estimate and rule are
  the same for `PL P c` and `P` (by induction; not definitional because of the recursive definitions).
- `Pool.P0252.blockMem_subset_insert`: if `(A r ℓ).erase c = B r ℓ` for all `r ℓ`, then block members of `A` ⊆
  `insert c` (block members of `B`).
- **`Pool.P0252.fits_actual`**: `GoodR` (and `lay = sortLay`) ⇒ `∀ u < T, Fits P.Lv P.sl (sp P ℓ (extω P rc0 rc) ωs φ u)`.
- **`Pool.P0252.fits_forced`**: `GoodR` ⇒ for every `c` with `ωs c = false`, `∀ u < T`,
  `Fits (PL P c).Lv (PL P c).sl (sp (PL P c) ℓ (extω (PL P c) rc0 rc) (forceS ωs c) (forceF (PL P c).K φ c) u)`.
  This is the form of `run_bound_occ`'s `hfF`, with the path `ω = extω rc0 rc`.
- `Pool.P0252.FitsAll m T ℓ rc0 rc arr`: both fit events with the array's sampling/filter bits (`ωsC`, `φC`).
- **`Pool.P0252.prob_not_fitsAll`**: for every round-coin prefix `rc`,
  `Σ_arr wtv(pC ps q) arr · [¬FitsAll] ≤ T·D·δs + T·D·(Lf+1)·K·delta(|ι|, q, R, kk, M0)`, under P0221's hypotheses.

`Pool/P0252/Tests.lean`:
- Process level (satisfiability only): `goodR_mB` (P0221's `GoodAD` witness is a `GoodR` witness on `mB`);
  `fits_actual_mB`, `fits_forced_mB` and `prob_not_fitsAll_mB` (named instances with every hypothesis
  discharged); `not_goodR_zero` (a control of `GoodR`'s definition: with sub-pool bound `S = 0` it is false).
- The core of `fits_forced`, on explicit pools: actual pools `Bact` (block `{1}`) and forced pools `Afor` (block
  `{0, 1}`, the actual pools plus the forced copy `0`, `Afor_erase`). These give:
  - `tight_subset` (`blockMem_subset_insert` on this instance);
  - `tight_card` (the `+1` is attained);
  - positive control `actual_fits_one` (the actual block fits one slot exactly, with no free slot);
  - negative control `forced_not_fits_one` (the forced block then does NOT fit, so without GoodAD's free slot a
    forced run can overflow);
  - `forced_fits_two` (with one free slot it fits).
