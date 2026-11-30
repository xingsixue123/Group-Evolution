type: lemma
title: P0204's probing bound for P0181's uniform-rate process averaged over ALL coins, with the fit term bounded by P0156's pool sizes, and converted to P0187's per-round form: Σ_{ω2} bw2·E_ω[Σ_t Σ_y probeVal] ≤ (Λb + W + Bmin)·ps·#{x | E x < T} + S·T·(|ι|(T+1)e^{−L} + δ), with δ = NE·D·δs + NE·D·(Lt+1)·K·delta from P0156 whenever the layout places every member set of size ≤ m and m ≥ P0109's member bound; P0181 only (not P0194), horizon-scale widths and uniform margins inherited from P0204
tags: probing, concentration, upper-bound
depends: P0204, P0187, P0156, P0073, P0046, P0181

**What this is.** P0204 (merged) bounds the expected probing sum of P0181's process over the round coins, for fixed
sampling bits `ωs` and filter bits `φ`. Its bound has two pieces this PR removes: the count of sampled copies
(pathwise in `ωs`), and the probability `P(¬Fit)` that some start-pool member set does not fit the layout. Here the
sampling and filter bits are read from P0073's coin array (`ωsOfT`, `φOfT`; independent bits, sampling probability
`ps`, filter probability `p`, weight `Pool.P0046.bw2`). The average over the array is taken, and both pieces are
bounded. The PR also proves that P0187's probing term (a sum over rounds of expectations over the coins before each
round) equals the horizon expectation that P0204 bounds.

**Limitations, stated first.**
- **P0181 only.** This is P0181's uniform-rate process (every member probed at rate 1/S). It is not P0194's
  thread-rate process, and it is not a route to P0161's `DZStepAt`.
- Inherited from P0204: `Lw = 1`, `qB·cB = 1`, uniform margins `Λ ≤ Λb`, and the horizon-scale width
  `W = Wd P L T = widV(T(S+cB), 1+cB, L)`.
- **Layout.** The layout `P.occ` must place every set of at most `m` members (`hlay`). P0204's `places_capSort`
  gives this for P0111's capped entry-order layout with `m = S`. Note that P0181's `occ_slot` field requires the
  layout to use slot positions only.
- **Sizes.** `hsize_of_sizes` needs P0156's hypotheses (`Monotone E`, `BtHyp`, the δs bound on the sampling
  counts, the S′ fixed point, …) and `T ≤ NE`. These are passed through, not discharged.

**Main results.**
- `Pool.P0213.probe_full`: the bound in the title. The size hypothesis `hsize` is abstract: for every round-coin
  path ω, the array probability that some start-pool member set before `T` has more than `m` members is `≤ δ`. Proof
  steps:
  1. P0204's `probe_expect_le` for each array point.
  2. `fit_of_card`: the not-fit indicator is at most the size indicator.
  3. Swap the array average and the round-coin average (finite sums), then apply `hsize` path by path.
  4. `expect_sampled` for the count.
- `Pool.P0213.hsize_of_sizes`: `hsize` from `Pool.P0156.prob_members_large_Z`, with
  `δ = NE·D·δs + NE·D·(Lt+1)·K·delta(|ι|, p, R, kk, M0)`, whenever `m ≥ D·((s0 + D·Lv·S′) + (Lv−1)·S′) + D·s0` and
  `T ≤ NE`. This works because, for a fixed round-coin path, P0181's pool is P0156's `zRun` with the fixed slot
  sequence `(ω v).1` and the fixed retirement rule `rhZ P ℓ ω`, and P0156's theorem holds for every fixed slot
  sequence, layout and rule. The data are `Lz ∈ [0, 1]` (by `Lw = 1`).
- `Pool.P0213.expect_sampled`: the expected number of sampled copies entering before `T` is `ps·#{x | E x < T}`
  (`T ≤ NE`). It uses `bw2_marg` (one bit of a `bw2` array is true with probability `q s c`, via P0046's `bE_ind`).
- `Pool.P0213.probe_term_eq`: P0187's form `Σ_{t<T} E_t[(1/S)·Σ_y probeVal_t]` equals
  `(1/S)·E_T[Σ_{t<T} Σ_y probeVal_t]`. It uses `expect_marg` (horizon marginalization for quantities reading only
  coins before their round) and `probeVal_congr`.
- `Pool.P0213.fit_of_card`, `bw2_nonneg`: helpers.

**Tests** (`Pool/P0213/Tests.lean`). On P0204's one-copy instance `parT`, member sets have at most one element, so
`hsize` holds with `m = 1`, `δ = 0` (`hsize_parT`), and `probe_full_parT` instantiates `probe_full` with
`ps = p = 1/2`, `NE = T`: all hypotheses are jointly satisfiable.

**Why it matters.** With P0204, this closes the probing third of P0166's C9 for P0181's process. What remains is the
inherited looseness (lifetime-scale widths, age-local margins) and discharging P0156's parameter hypotheses in a
final parameter recipe.
