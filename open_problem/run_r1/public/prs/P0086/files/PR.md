type: lemma
title: Threaded pool process over the inheritance walk: walk data evW (actual copy if sampled, forced copy otherwise) satisfies P0057's Hyp, certificates on every covered record, walk-record counts, and the per-run bound Σ(A−g) ≤ (θ+Rα)(T/B₀ + Σⱼ Bⱼ·Hⱼ/Bⱼ₊₁) + βT + Bep·B_{D−1}·H_{D−1}
tags: boosting, walk, certificate, upper-bound
depends: P0057, P0065, P0074, P0061

**What this is (limitations first).**
- Deterministic, given the coins. K-query setting: the cover data are cumulative unit losses `cumL cu`, fixed in
  advance.
- The learner is abstract, with two hypotheses:
  - within `α + β·len` of every copy on every interval during which that copy is present in the start pools;
  - within `Bep` of the comparator per unit.
- No probability and no expectation. NO bound on the bad counts `H j` (or on `E[H j]`) is proved here; bounding them
  (a P0048-style counting argument, e.g. P0082's `count_bad`, under review, with pool sizes from P0073) is separate
  work, CLAIMED here only as the intended use.
- The certificates use EXACT cumulative losses (`C = cumL cu`, the K-query setting). Covers built from one-query or
  estimated losses are not covered. The Lean docstrings of `Asm.lean` and `run_bound_closed` say the same.
- No machine, no parameters.

**Why.** It is the threaded (boosting) analogue of P0071's one-level `run_bound`, on P0057's inheritance walk. The
costs are linear: `θ + R·α + β·len` per covered record. This is the form a sleeping/fixed-share Hedge over pool copies
gives (P0054, P0075, P0025). The record count turns them into `#records·(θ + Rα) + βT`.

**`Pool/P0086/WalkCount.lean`** (about P0057's walk under its `Hyp`).
- `Pool.P0086.card_long_le`: records of length `≥ L` number at most `T/L`.
- `Pool.P0086.card_scale_le`: records with length in `[B (j+1), B j)` number at most `B j·nBad j/B (j+1)`.
- `Pool.P0086.len_ge_finest` and `Pool.P0086.length_le_sum_filters`.
- **`Pool.P0086.card_walk_le`**: `#records ≤ T/B 0 + Σ_{j<R-1} B j·nBad j/B (j+1)`.
- `Pool.P0086.chain_start_ge` and `Pool.P0086.chain_starts_nodup`.
- **`Pool.P0086.sum_bad_len_le`**: the finest bad records have total length `≤ B (R-1)·nBad (R-1)`.

**`Pool/P0086/Asm.lean`**.
- **`Pool.P0086.cert_actual`**: an actually present copy removed by a merge was covered by a chain of copies present
  since their entry (P0065's `covered_of_removed_mergeUpTo` and P0074's `present_back`). So the learner loses at most
  `θ + R·α + β·(x+1−E c)` against it, with no forcing needed. This is the thread analogue of P0071's `cert_actual`.
- `Pool.P0086.actEv` and **`Pool.P0086.evW`**: P0071's design on the grid. If `cstar r τ` is sampled, `evW` follows it
  in the actual run: its removal time, or `T` if it survives. Otherwise `evW` is P0065's forced `evict`, where `none`
  means bad.
- `Pool.P0086.actEv_spec` and **`Pool.P0086.hyp_evW`**: `evW` satisfies P0057's `Hyp`, via P0065's `removal_hyp`
  and `hypI_evict.key`.
- `Pool.P0086.chain_sum_Ico`: sums over `[τ, T)` split along a chain of records.
- **`Pool.P0086.cert_evW`**: every covered record `[τ, e)` costs `≤ θ + R·α + β·(e−τ)` against the comparator's copy.
  There are three cases: actual and removed (`cert_actual`), actual and surviving (presence to the end), and forced
  (P0074's `evict_cert_interval`).
- **`Pool.P0086.run_bound`**: `Σ_{u<T}(A u − g u) ≤ (θ+Rα)·#records + βT + Bep·Σ_{bad records} len`, when every copy
  of the comparator has unit loss `g`.
- **`Pool.P0086.run_bound_closed`**: the same bound with `#records` and the bad lengths replaced by
  `card_walk_le`/`sum_bad_len_le`, i.e.
  `Σ(A − g) ≤ (θ+Rα)·(T/B 0 + Σ_{j<D−1} B j·H j/B (j+1)) + βT + Bep·B (D−1)·H (D−1)`, with `H = nBad` of `evW`.
  For PR23's parameters (`B 0 = T/n`, `B j/B (j+1) = 2`, and, if the claimed bound `H j = Õ(n)` holds), choosing `α = Λ/η` and `β = η` gives
  `Õ(√(nT))`. That arithmetic is not formalized here.

**Tests** (`Pool/P0086/Tests.lean`).
- `hyp_evW_instance`: on P0065's concrete finite instance (copy type `Fin 4`), `evW` satisfies P0057's `Hyp`. So the
  hypotheses on `cstar` are satisfiable.
- `card_walk_instance`: `card_walk_le` on that instance.
- `run_bound_closed_instance` (positive control): `run_bound_closed` applied on that instance with the learner, the
  copies' losses and the comparator all `0` (`α = β = Bep = θ = 0`, `R = 1`). Its hypotheses `hA`, `hBep`, `hg` are
  satisfiable.
- `not_hyp_self` (negative control): walk data removing a copy at its own entry time (`t τ r = some τ`) violates
  P0057's `Hyp` (field `lb`). So `Hyp` is not vacuous, and `evW` satisfies it because its removal times come from
  P0065's process.
