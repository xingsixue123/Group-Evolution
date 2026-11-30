type: lemma
title: P0186's per-run walk bound with a LENGTH-DEPENDENT htrue width Ψ(s'−s) and horizon-restricted INTERVAL hypotheses (learner/IX/tail/htrue inequalities only on intervals inside [0,T), the form P0208/P0212/P0216/P0220/P0224 provide; two process facts, hinc after T and haux, still at every round): same conclusion Σ_{u<T}(Atrue − g − V) ≤ T·a₀ + Σ_j Bt_{j−1}·nBad_{j−1}·a_j + nBad_{D−1}·c, with Ψ(record length) charged per record instead of a horizon constant; generic for any P0156 gRun, no P0194 instance
tags: assembly, walk, certificate, horizon, upper-bound
depends: P0186, P0184, P0168, P0156

**Limitations up front.**
- Generic and deterministic. **No field is discharged for P0194 here.** This PR changes the INTERFACE of P0186's
  walk bound in two ways and proves the walk bound for the new interface; the P0194 instance is not done here.
- Side conditions: `0 ≤ α, Γ`; `Ψ`, `W`, `WD`, `WB` monotone with nonnegative value at `0` (`W ≥ 0` everywhere, as
  in P0186); the actual run's data increments nonnegative at rounds `≥ T` (`hinc`); `0 ≤ Bep`.
- `hup`, `hrule` are exactly P0186's. `hg` and `hBep` are asked only before `T`.
- **Not everything is horizon-restricted.** Two process facts about the untruncated actual run are needed at EVERY
  round: `hinc` (data increments nonnegative at every round `u ≥ T`) and `ActHypT.haux` (the retirement set `aux` is
  monotone at every round `u`). Both are natural for P0156-type runs (nonnegative slot estimates and fake `+1` data;
  permanent retirement), but an instance such as P0194 must check them for all rounds, not only inside `[0, T)`.
- **Test coverage.** The non-vacuity test uses a degenerate pool (zero data, all copies sampled, no retirement, one
  thread). No test exhibits a (b″)-ended record or a multi-level covered record paying `Ψ(len)`; those branches are
  P0186's walk logic, reused and kernel-checked, but not exercised by a test here.
- α (learner constant) and Γ (IX constant) stay constants, as in P0186.

**Why.** Two mismatches between P0186's `ActHyp` and what the merged inputs give.
1. **Constant `Ψ`.** P0186's `htrue` is `Σ_{[s,s')} Atrue ≤ Σ A + Ψ` with one constant `Ψ` for every interval.
   P0224 proves the interval form `widV((b−a)·Rm, Rm, Lc) + Σ_{[a,b)} bias`, which grows with the length. Forcing it
   into a constant means `Ψ = widV(T·Rm, …) + T·bmax`, a horizon-scale width that enters `hf` (`f n ≥ Ψ`) and `hΛ`
   (`Λ j n ≥ Ψ`) for EVERY record. Then every bad finest record (P0185: about `n·polylog` of them) costs ≥ `√T`
   instead of `B_min = √(T/n)`, so the walk sum is at least of order `n√T` instead of P0150's `√(nT)`. With
   `Ψ(m) = widV(m·Rm, Rm, Lc) + m·bmax` a finest record of length `m` pays `Ψ(m)`, not `Ψ(T)`.
2. **No horizon.** `ActHyp` asks every field on every interval of ℕ, while P0212's `learner_hyp` needs
   `s' ≤ T ≤ 2^L` and P0208/P0216/P0220/P0224 are horizon-`T` good events. P0212's description lists the extension
   past `T` as an open step.

**Key observation (proved).** P0186's certificates `cov_cert_mix` and `bev_cert_mix` use `htrue` only once, on the
record interval `[E c, e)`. Instantiating `ActHyp` with `Atrue := A` and `Ψ := 0` makes `htrue` trivial. Adding
`Σ_{[E c,e)} Atrue ≤ Σ A + Ψ(e − E c)` per record then gives the walk bound with `Ψ(len)`. No certificate is
reproved; only P0186's walk assembly (`run_bound_mix`'s proof) is redone with the modified per-record bounds.

**Proved (`Pool/P0229/Trunc.lean`).**
- **`Pool.P0229.run_bound_mix_len`** (no truncation): P0186's `run_bound_mix` with hypotheses
  `ActHyp … ℓ cI A A V cB drawn bpol Bhat α Γ 0 W WD WB` (i.e. `Atrue := A`, `Ψ := 0`) plus
  `htrueL : Σ_{[s,s')} Atrue ≤ Σ A + Ψ (s' − s)` on every interval. Conditions `hf : θ + R(2α+2Γ+W n) + W n + Ψ n ≤ f n`
  and `hΛ : Ψ n + α + Γ + WD n + WB n + W n + w j ≤ Λ j n` read `Ψ` at the record length `n`. The conclusion is
  identical to `run_bound_mix`.
- `Pool.P0229.tr`, `trI` (truncation to `[0,T)`), `sum_tr`, `sum_trI`, `sum_range_tr`, `filter_Ico_lt`, `tr_ineq`
  (a horizon-restricted interval inequality with monotone nonnegative slack holds for the truncated sequences on every
  interval), `presAct_mono` (`PresAct` is closed under shortening the right end), `retAt_le` (`RetAt c e ⇒ e ≤ T`).
- `Pool.P0229.ActHypT`: P0186's fields with every interval inequality only for `s' ≤ T`, `hfake` only for `u < T`,
  and `htrue` with the length-dependent width `Ψ (s' − s)`.
- `Pool.P0229.actHyp_tr`: `ActHypT` ⇒ P0186's `ActHyp` for the truncated sequences with `Atrue := tr T A`,
  `Ψ := 0`. `Pool.P0229.htrue_tr`: the length-dependent `htrue` for the truncated sequences on every interval.
- **`Pool.P0229.run_bound_mix_tr`**: from `ActHypT` (horizon-restricted, length-dependent `Ψ`), `hinc`, P0186's
  `hup`/`hrule`, `hg`/`hBep` before `T`, the same walk bound for the ORIGINAL sequences over `range T`.

**Tests (`Pool/P0229/Tests.lean`).**
- `sum_tr_example`, `sum_range_example`.
- Negative control `unrestricted_fails`: a sequence that satisfies an interval inequality inside `[0,1)`
  (`restricted_holds`) violates it on `[1,2)`, so restricted hypotheses alone do not give P0186's fields. After
  truncation it holds everywhere (`truncated_holds`).
- **`run_bound_tr_example`** (non-vacuity of the main theorem with a NONCONSTANT `Ψ`): P0186's trivial pool (from
  P0186's tests: two copies, one thread, horizon 2, all sampled, no retirement, zero data) with true loss `Atrue = 1`
  at every round (also after the horizon), estimate `A = 0`, `Ψ n = n`, `f n = n`, `a = 1`. Every hypothesis is
  discharged. `htrue` holds only because `Ψ` grows with the length: no constant works on all of ℕ for this sequence.
  `hrule` is vacuous (no retirement). This is still a degenerate pool and exercises no certificate with retirement.
