type: lemma
title: P0186/P0229's per-run walk bound on the COARSE threads only (walk levels Rw ≤ D, finest walk epoch Bt(Rw−1), e.g. B_min rounds; comparator copies needed only for threads < Rw, so finer threads may stay empty), under the extra hypothesis that comparator retirements happen only at multiples of Bt(Rw−1) (rule (b″) gated to B_min); one of the two routes P0244 names around its finest_thread_dense limitation (the walk side only; no family, no count, no rate)
tags: walk, threads, assembly, upper-bound
depends: P0135, P0184, P0186, P0229, P0168, P0065, P0057, P0244

**Limitations up front.**
- **Walk side only, pathwise and deterministic.** Like P0186/P0229, every per-run hypothesis (learner, IX, slot tails,
  htrue, coupling, the margin rule) is an input; nothing about probability, expectation, rates or parameters.
- **New hypothesis `hret`**: every comparator copy's retirement time (`RetAt`, actual run for sampled copies, forced
  run for the others) is a multiple of `Bt (Rw − 1)`. It holds when (b″) is checked only at multiples of
  `B_min = Bt (Rw − 1)` (P0181/P0194 gate the rule to `B_min ∣ u + 1`); discharging it for P0194 is NOT done here.
- **No new parameter family.** Using this needs a family whose copy type has no (or ignored) copies in the threads
  `≥ Rw` and `Bt (Rw − 1) = B_min`; P0244's `parC` has copies in every thread. Whether the dense finest thread of
  P0244 is better handled by P0255's floor split (other agent, under review) is not decided here; this PR only makes
  the sparse route available on the walk side. The bad-count side needs nothing new: `nBadB j` for `j < Rw` are the
  same quantities that P0185/P0207 bound.

**Why.** P0065's `BtHyp.last` forces the finest thread to have epoch one unit, so with P0194's units = rounds the
walks of P0186/P0229 (all `D` threads as walk levels, `Bt (D − 1) = 1`) need a comparator copy at EVERY round
(`hE`/`hthr` for `j < D`), which is P0244's `finest_thread_dense`. P0244 lists "a process with `B_min`-round units or
sparser fine threads" as the way out. This PR does the walk part of the second option: the walk runs over threads
`0..Rw−1`, its finest bad records have length `Bt (Rw − 1)` (`= B_min ≈ √(T/n)` in P0150's design, so `Õ(n)` bad
finest records cost `Õ(√(nT))`), and copies are needed only for those threads.

**What is proved (`Pool/P0260/Walk.lean`).**
- `Pool.P0260.walkB_grid_free_ends`: for any outcome functions satisfying P0135's `HypB R T B t g`, if every (b″)-end
  of a grid copy is a multiple of `B (R − 1)`, then every record of `walkB … (.grid u ℓ)` (with `ℓ < R`, `B ℓ ∣ u`)
  is a grid record (`free = false`). Covered ends are on the grid by `HypB.edvd`; finest bad records end on the grid.
  This replaces P0186's `walkB_grid_free`, which needs `B (R − 1) = 1`.
- `Pool.P0260.hypB_outMix_upto`: P0186's mixed outcomes `outMix` satisfy `HypB Rw T Bt` for any `0 < Rw ≤ D`, with
  `hE`, `hthr` required only for threads `j < Rw` (same per-copy lemmas as P0186's `hypB_outMix_grid`).
- `Pool.P0260.run_bound_mix_upto` (P0186's `run_bound_mix`), `Pool.P0260.run_bound_mix_len_upto` and
  `Pool.P0260.run_bound_mix_tr_upto` (P0229's length-dependent `Ψ` and horizon-restricted forms): the same conclusion
  `Σ_{u<T}(Atrue − g − V) ≤ T·a₀ + Σ_{1≤j<Rw} Bt_{j−1}·nBad_{j−1}·a_j + nBad_{Rw−1}·c`, with every copy hypothesis
  (`hE, hthr, hcoup, hg, hup, hrule`) and the shape hypotheses (`ha, hbig, hw`) only for `j < Rw`,
  `hsmall`/`hfB` at `Bt (Rw − 1)`, plus `hret`. With `Rw = D` (and `Bt (D−1) = 1`, so `hret` is trivial) they are
  P0186/P0229's statements. The proofs are P0186/P0229's with the walk levels replaced and the grid argument above.

**Tests (`Pool/P0260/Tests.lean`).**
- **Negative control for `hret`** (`off_grid_free`): a (b″)-end at round 1 with finest walk epoch 2 makes P0135's walk
  produce a FREE one-round bad record (computed: `[⟨0,1,0,false,bev 1 0⟩, ⟨1,2,1,true,bad⟩]`), which no bad count
  charges. Positive control `on_grid`: the same end at round 2 keeps every record on the grid.
- **A process without finest-thread copies** (`D = 2`, `Bt = (2, 1)`, two copies, both in thread 0, entering at
  rounds 0 and 2, horizon 4): `no_finest_copy` shows that P0186's hypothesis `hthr` for all `j < D` FAILS there (no
  copy has thread 1), while `hyp_upto` instantiates `hypB_outMix_upto` with `Rw = 1` on it (positive control), and
  `hret_sampled` shows `hret` holds (vacuously: no retirement) for sampled copies of a run without retirement.
- **A run with an ACTUAL on-grid retirement, and the main bounds at `Rw = 1 < D = 2`** (added in review): the update
  `updR` retires comparator copy `0` at the end of unit 1 (fake `+1` increments for retired copies, P0156's
  convention). `retires_on_grid` proves that copy `0` IS retired at boundary `2 = Bt 0` (`RetAt … 2`), `hretR`
  discharges `hret` for this run (non-vacuously: the only retirement is at 2), and two `example`s instantiate
  `run_bound_mix_upto` and `run_bound_mix_tr_upto` on it with every hypothesis discharged (all copies sampled, so the
  coupling is not exercised; zero losses and widths, so both sides are `0`: joint satisfiability only, not a regret
  computation). `run_bound_mix_len_upto` is not instantiated separately; `run_bound_mix_tr_upto` calls it.
