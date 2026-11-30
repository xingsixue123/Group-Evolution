type: lemma
title: P0204's probing bound for P0181's uniform-rate process averaged over ALL coins, with the fit term bounded by P0156's pool sizes (and the same bound divided by S for P0187's per-round form, probe_full_perRound): Σ_{ω2} bw2·E_ω[Σ_t Σ_y probeVal] ≤ (Λb + W + Bmin)·ps·#{x | E x < T} + S·T·(|ι|(T+1)e^{−L} + δ), with δ = NE·D·δs + NE·D·(Lt+1)·K·delta from P0156 whenever the layout places every member set of size ≤ m and m ≥ P0109's member bound; P0181 only (not P0194), horizon-scale widths and uniform margins inherited from P0204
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
- **Layout and the parameter constraint it forces.** The layout `P.occ` must place every set of at most `m` members
  (`hlay`). P0181's `occ_slot` puts members on slot positions only, one each, so `card_le_slots` proves
  `|V| ≤ #{slot positions}` for every placed set: `hlay` needs at least `min(m, |ι|)` slot positions. With
  `hsize_of_sizes`, `m ≥ D·((s0 + D·Lv·S′) + (Lv−1)·S′) + D·s0` (S′ ≥ 16R), so whenever `|ι|` exceeds that bound the
  number of SLOT positions (not `S`, which also counts BASE and exploitation positions) must be at least P0109's
  member bound. P0204's `places_capSort` (P0111's capped layout over all `S` positions) does NOT directly give an
  admissible P0181 layout; an admissible one is a capped entry-order layout on the slot positions (as in the tests,
  `occU`).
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
- `Pool.P0213.probe_full_perRound`: `probe_term_eq` composed with `probe_full`: the array average of P0187's
  per-round probing term `Σ_{t<T} E_t[(1/S)·Σ_y probeVal_t]` is at most `(1/S)·`(`probe_full`'s bound).
- `Pool.P0213.card_le_slots`: a set placed by P0181's layout has at most as many elements as slot positions.
- `Pool.P0213.fit_of_card`, `bw2_nonneg`: helpers.

**Tests** (`Pool/P0213/Tests.lean`).
- On P0204's one-copy instance `parT`, member sets have at most one element, so `hsize` holds with `m = 1`, `δ = 0`
  (`hsize_parT`), and `probe_full_parT` instantiates `probe_full` with `ps = p = 1/2`, `NE = T`.
- **The whole chain** (`Tests2`): a two-copy instance `parU θ` with P0156's test parameters (`R = 1`, `K = 10`,
  `D = 1`, `Lv = 2`, `θ = 3T`), three positions of which two are slots, `cB = 3`. `hsize_parU` instantiates
  `hsize_of_sizes` (`ps = 1/2`, `p = 0`, `s0 = 2`, `S′ = 16`, `m = 52`, `NE = T`), giving
  `δ = 10·T·delta(2, 0, 1, 0, 16)`. `probe_full_parU` feeds it into `probe_full`. `card_le_two` instantiates
  `card_le_slots`. This instance has `|ι| = 2 < m`, so the slot constraint above is not binding here; it shows that
  the hypotheses are jointly satisfiable, not that the δ is small (with these trivial parameters P0156's δ exceeds 1,
  as in P0156's own test).

**Why it matters.** With P0204, this gives a LOOSE bound on the probing third of P0166's C9 for P0181's process. It
is loose because the width is the horizon-scale `√(T·S·L)` per sampled copy, not the lifetime-scale per-member cost
the C9 bookkeeping needs. Remaining work: lifetime-scale widths, age-local margins, and discharging P0156's
parameter hypotheses (including the slot-count constraint above) in a final parameter recipe.
