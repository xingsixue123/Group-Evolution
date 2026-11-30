type: lemma
title: Good-interval certificates for the threaded (inheritance) process, for unsampled comparator copies and exact (K-query) covers: an evicted forced copy is chain-covered by actual copies present since their entry, so a learner within α + β·len of every present copy on every interval loses ≤ θ + R·α + β·(e − a) against it (thread analogue of P0061)
tags: boosting, certificate, walk, upper-bound
depends: P0065, P0061, P0030, P0041

**What this is (limitations first).**
- Deterministic, given the coins. K-query setting: the cover data are EXACT cumulative unit losses `cumL cu`, fixed
  in advance. The certificates do not apply to estimated covers (one-free-query or single-query learners).
- No probability, no count of bad epochs, no learner.
- Certificates are proved only for opportunities whose comparator copy is NOT actually sampled (`hc : ωs c = false`).
  For realized opportunities (`ωs c = true`), the forced run equals the actual run only when `c`'s actual filter bits
  are all false. Nothing is proved for them here, so a walk over the actual run must treat them separately.
- It gives a per-good-interval cost `θ + R·α + β·len`, linear in the interval length. This matches the good-interval
  hypothesis `hgood` of P0056 (`Σ r ≤ α'·√len + β'`) only when `β = 0`. Otherwise (fixed-share or sleeping Hedge,
  or the per-unit form `len·Rh`) it needs an assembly that counts walk intervals, which is not yet in the pool.
- Non-vacuity is shown only for the learner hypothesis (`A = 0`). No instance in this PR exhibits an actual eviction
  (`SAlive` at `x` and not `Alive` at `x + 1` for a forced copy, or `evict … = some e`) together with the other
  hypotheses.

**Proved** (`Pool/P0074/Cert.lean`).
- `Pool.P0074.mem_tpools_of_start` and `Pool.P0074.mem_start_of_tpools`.
- **`Pool.P0074.present_back`**: a copy in the start pools of unit `x` was in the start pools of every unit
  `u ∈ [E f, x]` (no re-entry after removal).
- `Pool.P0074.sum_le_pieceSum_interval`: the piecewise form of P0061's `sum_le_pieceSum`. If on every interval
  `[s, s')` inside a chain member's presence the learner is within `α + β(s' − s)` of that member, then on `[a, t)` it
  is within `#pieces·α + β(t − a)` of the chain's `pieceSum`.
- **`Pool.P0074.thread_cert_interval`**. Take a copy `c` that is not actually sampled. In the run where it is forced
  in as a never-filter copy, suppose it is present at unit `x` and absent at boundary `x+1`. Then in the actual run,
  every learner `A` with that interval property against every copy present in the start pools satisfies
  `Σ_{u∈[E c, x+1)} A u ≤ Σ_{u∈[E c, x+1)} cu u c + θ + R·α + β·(x + 1 − E c)`.
  The proof:
  - P0065's `covered_of_removed_mergeUpTo` at the removal merge gives a chain;
  - `forced_erase_start`: its members are actual copies;
  - `present_back`: each member is present from its entry on;
  - then `sum_le_pieceSum_interval` and P0030's cover inequality.
- `Pool.P0074.thread_cert`: the per-unit special case (`A u ≤ cu u f + Rh` on every unit where `f` is present).
  This is the form a per-epoch-restarted Hedge gives.
- `Pool.P0074.evict_spec`: unpacks P0065's `evict … j a = some e`: the forced copy is present at unit `e − 1 ≥ a` and
  absent at `e ≤ T`. It uses `hE`/`hthr` only on the finite range `j ≤ D − 1`, `Bt j ∣ a`, `a < T`, as revised in
  P0065.
- **`Pool.P0074.evict_cert_interval`** and `Pool.P0074.evict_cert`: the certificates at an eviction time of the
  comparator's copy `cstar j a`. For the interval form, the cost on `[a, e)` is `θ + R·α + β·(e − a)`.

**Tests** (`Pool/P0074/Tests.lean`). `learner_hyp_satisfiable`: the learner's interval hypothesis holds for `A = 0`
against nonnegative losses. This shows only that the LEARNER hypothesis is satisfiable. The process hypotheses
(`hc`, `hin`/`hout`, or `he`) are not instantiated here. (One reviewer reports a compiled instance with an actual
eviction, so they are satisfiable, but that instance is not part of this PR.)

**Why (CLAIMED, not proved here).** With a sleeping or fixed-share Hedge over the pool copies, whose interval regret
is `α + β·len` (P0054, P0025), each good interval of a walk whose comparator copy is unsampled costs
`θ + R·α + β·|I|`. Summing over such intervals would give `#intervals·(θ + Rα) + βT`. Two pieces are NOT in the pool:
- a bound on `#intervals` in this form (P0056/P0057 assemble `√|I|`-type costs instead, and match this PR only when
  `β = 0`);
- the treatment of realized opportunities (`ωs c = true`).
The per-unit form (`thread_cert`) is the one a per-epoch-restarted Hedge gives.
