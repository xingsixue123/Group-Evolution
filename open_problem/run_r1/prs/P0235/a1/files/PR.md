type: lemma
title: P0226's ActHyp and per-run walk bound for P0194's process with P0212's ALG, with P0222's THREAD-AWARE slot width Wocc in both slot tails (hlo and hup) instead of the rate-floor width, and P0227's deterministic htrue constant Ψ = Lt/κ (slack moved into A and V); pathwise on the good events, no probability, no expectation; α keeps P0226's horizon part 2δT/η
tags: design-z, assembly, widths, upper-bound
depends: P0226, P0227, P0222, P0218, P0208, P0216, P0220, P0215, P0207, P0186, P0194

**Limitations first.**
- **Pathwise and conditional on the good events**, exactly like P0226. The good events are P0203's slot event with
  every thread fitting, P0216's B̂ event, P0220's IX events, P0227's `DT` event, and P0218's forced-run events for
  unsampled comparator copies. No probability and no expectation here.
- **α is P0226's `αT`, including its horizon part `2δT(2L+1)/η`** (the normaliser rounding). This is not changed here.
- The walk-shape parameters (`ff`, `aa`, `cc`, `w`, `Λ'`) and the occupancy hypotheses (`hx0`, `hx`, `hρ`, `hΘ`) are
  hypotheses, as in P0226 and P0222. Whether one parameter family meets all of them at the √(nT) scale is not checked.
- **Overlap with P0232** (under review). P0232 replaces P0226's horizon-scale Ψ by an interval-derived constant
  (AM-GM). Here Ψ = `Lt/κ` comes from P0227's variance-adaptive event instead. The new part of this PR is the slot
  width (see Why). Nothing here depends on P0232.
- Tests are partial. There is a positive control for `htrue_sl` on an actual good path (an interval running past the
  horizon) and the truncation of the slack. Neither `actHyp_occ` nor `run_bound_occ` is instantiated on a concrete
  run. Their hypotheses are those of P0226 with P0222's occupancy hypotheses and P0227's event added; each of those
  PRs instantiates its own hypotheses on test instances.

**Why.** P0226's `actHyp_alg` uses P0208/P0218's rate-floor width `W(m) = 2√(Ls·m/xmin) + 2Ls/xmin` for `hlo` and
`hup`. P0186's walk charges `R·W(m)` and `W(m)` once per record (`hf`), and `W(m)` in every (b″) margin (`hΛ`). With
P0150's `xmin = √(n/T)`, a coarse record of length `m ≈ T/n` gets `W ≈ (T/n)^{3/4}`, about `n^{1/4}T^{3/4}` over the
≈ n coarse records, which is above √(nT). P0222's `Wocc(m) = 2Ls/xmin + 2√(Ls·(m·M + Θ·ρT/n))` is the thread-aware
width of P0150 §1.1: about `√(T/n)` plus `√(m·M)`. This PR re-derives P0226's `ActHyp` and its walk bound with `Wocc`
in both tails (`hlo` via `hlo_occ`, `hup` via `hup_occ`). It also uses P0227's constant `Ψ = Lt/κ` (deterministic,
about √(T/n) at the right κ) in place of P0224's `widV(T·Rm, Rm, Lc) + T·bmax`. So no field of the per-run bound
carries a constant above √(T/n)·polylog except α's `2δT(2L+1)/η` term.

**Proved (`Pool/P0235/ActOcc.lean`).**
- `Pool.P0235.slT`: the positive part of P0227's `slack`, truncated after `T`. `slT_nonneg`.
- `Pool.P0235.learner_sl`: P0226's `learner_all` with `slT` added to `A` and `V` (P0227's `shift_learner`).
- `Pool.P0235.htrue_sl`: on P0227's good event `StepGood (DT κ) (Lt/κ)`, for EVERY `s ≤ s'` (not only inside
  `[0, T)`): `Σ aPt ≤ Σ (AR + slT) + Lt/κ`.
- `Pool.P0235.lo_occ_all`: P0186's `hlo` on every interval with `Wocc` (P0222's `hlo_occ`, truncated as in P0226's
  `lo_all`).
- **`Pool.P0235.actHyp_occ`**: P0186's `ActHyp` for P0194's run with P0212's ALG. Here `A := AR + slT`,
  `V := (η/2)·VR + slT`, `Ψ := Lt/κ`, `W := Wocc`. All other fields are P0226's (`ix_all`, `ixm_all`, `bh_all`,
  `hfake`, `haux`).
- **`Pool.P0235.run_bound_occ`**: P0226's `run_bound_alg` with this `ActHyp` and P0222's `hup_occ` for the records.
  On the good events, with P0186's walk-shape conditions (where `hf` and `hΛ` now contain `Wocc` and `Lt/κ`):
  `Σ_{u<T} (aPt − ℓ_u(i) − ((η/2)·VR + slT)) ≤ T·a 0 + Σ_{1≤j<D} Bt(j−1)·nBad(j−1)·a j + nBad(D−1)·c`.

**Tests (`Pool/P0235/Tests.lean`, P0194's instance `par` with P0212's ALG as in P0227's tests).**
- `htrue_past_T`: on the coin path of P0227's `good_nonempty` (the good event derived nonempty), `htrue_sl` holds on
  `[0, 5)` with horizon `T = 2`. The interval runs past `T`, which exercises the truncation.
- `slT_after`: `slT = 0` after the horizon, and `slT ≥ 0`.
