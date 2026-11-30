type: lemma
title: For the ENTRY-ORDER layout (lay = sortLay sl) only, and under P0185's slot condition that EVERY thread block holds P0109's bound on ALL members (total slots ≈ D × the member bound, no per-thread saving), the fit-failure probability inside P0234's badTerm / P0246's badTermP, averaged over the sampling/filter arrays, is at most P0221's overflow bound T·D·δs + T·D·(Lf+1)·K·delta (per-thread Fits from P0185's GoodAD)
tags: overflow, pool-size, assembly, threads, upper-bound
depends: P0221, P0185, P0217, P0176

**What.** P0234's `badTerm` and P0246's `badTermP` (the failure part of the probing term) contain
`P_rc(some thread does not fit before T)`, with P0176's per-thread `Fits` (block members ≤ `sl j`). This is not
P0217's `ovf`, which is about total members ≤ `Ns`. P0221 bounded only `E_arr[ovf]`. Here the same argument bounds
the array average of the per-thread fit failure. That discharges the first summand of `E_arr[badTermP]` with the
same failure probability as the overflow term.

**Proved.**
- `Pool.P0251.fits_of_goodAD`: entry-order layout (`lay = sortLay sl`). If P0185's `GoodAD` holds for the run with
  P0207's prefix rule and slot coins (horizon `T`), then every thread fits at every round before `T`. It is stated on
  P0194's start pools `sp m.P (sh ℓ) (extR m.P rc₀ rc) (ωsC arr) (φC arr) t`, exactly the form in
  `badTerm`/`badTermP`. Proof: `GoodAD.1` gives `blockMem + 1 ≤ sl j`, and P0221's `sp_eq_sort` identifies the pools.
- `Pool.P0251.sum_notFits_le`: under P0221's `sum_ovf_le` hypotheses (minus `Σ_j sl_j ≤ Ns`, which is not needed
  here),
  `Σ_arr wtv(arr)·Σ_ω pw(ω)·[¬ ∀ t < T, Fits(…)] ≤ T·D·δs + T·D·(Lf+1)·K·delta`.

**Limitations.**
- **Entry-order layout only.** Both `fits_of_goodAD` and `sum_notFits_le` assume `hlay : m.P.lay = sortLay m.P.sl`
  (inherited from P0221/P0185's `GoodAD`). The consumers P0234's `regret_le_absorbed` and P0246's `regret_le_absorbedP`
  hold for any `LayOK` layout, so the combined bound holds only for entry-order instances; the consumer must add `hlay`.
- **No per-thread saving in slots.** `sum_notFits_le` inherits P0185's `hsl`: every thread block needs at least
  `D·((s0 + D·Lv·S') + (Lv−1)·S') + D·s0 + 1` slots, i.e. room for P0109's bound on all members of ALL threads. So
  `Σ_j sl_j` is about `D` times the global member bound, and the probing cost, which scales with `Σ_j sl_j` (e.g. the
  multiplier `κ = (Σ_j sl_j)(Σ_j x_j)` of P0234), pays that factor. This is P0185's conceded limitation, now
  propagated into `badTerm`/`badTermP`.
- No parameter choice. The right-hand side is P0185/P0109's failure probability, small only for
P0221's intended parameters. This PR does not combine the bound with P0246's `regret_le_absorbedP`. The concentration
and `AlgOK` parts of `badTermP` are untouched (P0233's `prob_not_algOK` bounds the latter for P0212's ALG).

**Tests (`Pool.P0251.Tests`).**
- `fits_mB`: on P0221's instance `mB`, with P0221's `GoodAD` witness, every thread fits on every run.
- `sum_notFits_le` instantiated on `mB` at horizon `2`, with every hypothesis discharged (satisfiability only).
- `not_fits_toy`: one thread with `0` slots and a hand-made nonempty start-pool family does not fit, so P0176's
  `Fits` is a nontrivial predicate. This is NOT an instance of P0194's `sp` along a run; it does not show that the
  bounded event fails for the process.
