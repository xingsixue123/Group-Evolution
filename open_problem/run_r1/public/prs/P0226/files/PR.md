type: lemma
title: P0186's per-run hypotheses ActHyp, and its per-run walk bound, for P0194's process with P0212's ALG, on the good events (P0203 slot + fit, P0216 B̂, P0220 IX, P0224 DA, P0218 record events): pathwise Σ_{u<T}(aPol − ℓ_u(i) − (η/2)·VR) ≤ T·a₀ + Σ_j Bt_{j−1}·nBad_{j−1}·a_j + nBad_{D−1}·c; every ActHyp field and run_bound_mix hypothesis discharged except the good events, the per-round bias bound bmax, the rounding bound δ (with T ≤ 2^L) and the walk-shape parameters; HORIZON-SCALE constants Ψ and α charged per record (not informative at the √(nT) rate); no probability, no expectation
tags: assembly, design-z, walk, upper-bound
depends: P0186, P0212, P0220, P0224, P0208, P0215, P0216, P0218, P0207, P0197

**Limitations first.**
- **Horizon-scale constants (main limitation).** P0186's `ActHyp` has ONE constant `Ψ` for `htrue` and one `α` for
  the learner. Here they are instantiated as `Ψ = widV(T·Rm, Rm, Lc) + T·bmax` (with `Rm = (1 + 1/(Nγ))/wE`) and
  `αT`, which contains `(2L+1)·2δT/η`. P0224's interval `htrue_run` is length-scale (`widV((s'−s)·Rm, …) + Σ_{[s,s')}
  bias`), but it is collapsed here to its `[0, T)` value. Through P0186's `hf`, `Ψ` and `α` are paid on EVERY record,
  including finest-thread ones. Through `hΛ`, every rule margin `Λ' j n` must be at least `Ψ + α + …`, for every
  thread `j` and length `n`. With `hbig`/`hsmall` this forces `c ≥ Ψ` and `a (D−1) ≥ Ψ`. So the per-run bound is at
  least about `#bad·2√(T·Rm·Lc) + (#records)·T·bmax`, and `T·a₀ ≥ T·Ψ/Bt 0`, which is about `T·√(n·Lc/wE)·(1+1/(Nγ))`
  for `Bt 0 = B_min = √(T/n)`. This is NOT informative at the intended √(nT) rate. The margins `≈ √(B_j/x_j)` that
  P0150's thread-rate bookkeeping needs would require a length- or interval-dependent `Ψ` (and `α`), i.e. a change
  of P0186's `ActHyp` interface. That change is not made here. The statements are correct as stated; this PR only
  discharges the hypotheses at this weaker scale.
- **Tests are instantiation checks only.** `run_bound_alg` is NOT instantiated: on P0203's instance `parL` its grid
  hypotheses force `T ≤ 1`, and a non-degenerate instance needs more copies. The `actHyp_alg` example discharges
  every non-event hypothesis but takes all six good events (`hS`, `hfit`, `hB`, `hX`, `hXm`, `hA`) and `hbmax` as
  free hypotheses, and concludes `True`. So no path satisfying the good events is exhibited. P0208's deterministic
  `goodV_parL`/`fits_parL` are stated for `parL`, not for `withAlg parL` (different coin type), so they do not apply
  directly.
- **Pathwise.** The good events are HYPOTHESES (their probabilities are P0203/P0208, P0216, P0218, P0220, P0224's
  bounds; the no-overflow `hfit` is P0185/P0221's `GoodAD` event). The expectation (C9's last step: averaging the
  walk right-hand side with P0207's `exp_walkRHS_round` and paying `T` on the bad events) is not done here.
- The per-round bias of P0224 is assumed `≤ bmax` on the run (`hbmax`); bounding it through the support size
  (≤ pool size on fitting rounds) is not done here.
- Entry-order layout (`hlay : lay = sortLay`), comparator copies of arm `i` on the grid (`harm`, `hE`, `hthr`),
  the rule's margins `Λ c u` dominating P0186's `Λ'` (`hΛ'`), `θ ≥ 0`, `R ≥ 1`, and P0186/P0184's walk-shape
  conditions on `f a c w Λ'` (`hbig`, `hsmall`, `hf`, `hfB`, `hΛ`, `hw`) are hypotheses.
- The learner is P0212's infinite-state ALG (`withAlg`); a finite-state twin is P0225's subject, not used here.
- `V u = (η/2)·VR u` stays on the left; its expectation (P0224's `meanV_le`, summed) is not done here.

**Why.** P0186 (merged) reduces C9's per-run bound for any P0156 `gRun` to the bundle `ActHyp` plus `hup`, `hrule`,
`hcoup`, `hg`, `hBep`. For P0194's process (dzRun with rule (b″) reading B̂) with a concrete learner, every piece now
exists in the pool: learner P0212 (`hL`, `hLB`), IX P0220 (`hIX`, `hIXB` with `drawn := bPol`), `htrue` P0224, slot
tails P0208 (`hlo`) and P0218 (`hup`), B̂ P0216 (`hBh`), rule P0207 (`dz_hrule`), coupling P0197 (`coup_dz`),
`PresAct ⇔ active` P0208/P0215. This PR puts them together, handling the intervals past `T` that P0186 quantifies
over by truncating the true sequences at `T` (the learner's data vanish there).

**Proved.**
`Pool/P0226/Act.lean`:
- `sA_c_zero`, `kE_le_of_le`, `cuR_zero_ge`, `AR_zero_ge`, `VR_zero_ge` (P0212's learner data vanish from the horizon
  on), `cuR_nonneg`, `VR_nonneg`, `sum_trunc`.
- `αT`, `αT_nonneg`, **`learner_all`** (the learner hypothesis on EVERY interval), `ℓt`, `bPt`, `aPt` (truncated
  copy, BASE and ALG losses), `ℓt_nonneg`, **`ix_all`**, **`ixm_all`**, `widV_mono2`, `widV_nonneg`,
  **`htrue_all`** (`Ψ = widV(T·Rm, Rm, Lc) + T·bmax`), **`bh_all`**, `incr_nonneg`, **`lo_all`**.
- **`actHyp_alg`**: `Pool.P0186.ActHyp` for P0194's actual run with P0212's ALG, with
  `ℓ = ℓt`, `cI = cuR (some ·)`, `A = AR`, `Atrue = aPt`, `V = (η/2)·VR`, `cB = cuR none`, `drawn = bpol = bPt`,
  `Bhat = incBD` (B̂'s increments), `α = αT`, `Γ = Lc/(2wEγ)`, `Ψ` as above, `W(m) = 2√(Ls·m/xmin) + 2Ls/xmin`,
  `WD = 0`, `WB(m) = widV(m·cB, max 1 cB, Lb)`.

`Pool/P0226/Run.lean`: `rhD_eq_rhOf`, `aPol_le_one`, `gT`, **`run_bound_alg`**: P0186's `run_bound_mix` for this
run with `hcoup` (P0197's `coup_dz`), `hg` (comparator copies of arm `i`), `hup` (P0218's `hup_len` for the
comparator's record runs, sampled or forced), `hrule` (P0207's `dz_hrule`, with B̂ increments by P0216's `Bh_sum`) and
`hBep` (`Bep = 1`) discharged. The sampled comparator copies' slot events come from `hS` itself (no separate
hypothesis):
`Σ_{u<T}(aPt − gT − (η/2)·VR) ≤ T·a₀ + Σ_{1≤j<D} Bt_{j−1}·nBadB_{j−1}·a_j + nBadB_{D−1}·c`.

**Tests (`Pool/P0226/Tests.lean`).** `trunc_unit` (truncation unit test), `trunc_needed` (negative control: past the
horizon the truncated loss is 0 while the loss is 1), and an `example` instantiating `actHyp_alg` on P0203's test
instance `parL` with P0212's ALG (`η = 1`, `L = 1`, `N = 2`, `G = 1`, `γ = 1`, `wE = 1/4`, `T = 2`): every non-event
hypothesis discharged, good events as hypotheses (joint satisfiability only).
