type: lemma
title: Good-interval certificates for the threaded (inheritance) process: an evicted forced copy is chain-covered by actual copies present since their entry, so a learner within α + β·len of every present copy on every interval loses ≤ θ + R·α + β·(e − a) against it (the thread analogue of P0061, in interval-regret form for boosting)
tags: boosting, certificate, walk, upper-bound
depends: P0065, P0061, P0030, P0041

**What this is (limitations first).**
- Deterministic, given the coins. K-query setting: the cover data are cumulative unit losses `cumL cu`, fixed in
  advance.
- No probability, no count of bad epochs, no learner.
- It supplies the good-interval cost hypothesis of the inheritance walks (P0056/P0057) for the threaded process of
  P0065.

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

**Tests** (`Pool/P0074/Tests.lean`). `learner_hyp_satisfiable`: the interval hypothesis holds for `A = 0` against
nonnegative losses. So the hypotheses of the certificate theorems are satisfiable.

**Why.** With a sleeping or fixed-share Hedge over the pool copies, whose interval regret is `α + β·len` (P0054,
P0025), the walk's good intervals cost `θ + R·α + β·|I|`. Summing over the walk gives `#intervals·(θ + Rα) + βT`.
P0056/P0057 bound `#intervals` by the bad-epoch counts, which is PR23's √(nT) assembly. The per-unit form
(`thread_cert`) is the baseline's.
