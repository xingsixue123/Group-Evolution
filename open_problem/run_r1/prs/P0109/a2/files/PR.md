type: lemma
title: Pool sizes of the one-free-observation threaded process with ADAPTED cover data (its own realized estimates): for every fixed slot sequence, P0073's failure bound NE·D·δs + NE·D·(Lt+1)·K·delta still holds (Tmax = s·NE), so outside that event the start-pool members stay ≤ D((s0+D·Lv·S)+(Lv−1)S)+D·s0 (no overflow with that many slots); the "good run with adapted data" step listed as open in P0088/P0105, for the threaded process (P0088's one-level process not instantiated)
tags: one-free-query, pool, probability, upper-bound
depends: P0042, P0046, P0063, P0065, P0073, P0083, P0095

**Limitations up front.**
- **Fixed slot sequence.** The bound holds for every fixed slot sequence `y`, over P0073's coin array (sampling and
  filter bits). Averaging over random slots is immediate but not stated.
- **Actual run only.** The statement is about the run on P0073's coin array (`ωsOfT ω`, `φOfT ω`), with any slot
  layout `occ`. P0095's forced runs (`forceS`, `forceF`) are not coin-array runs and are not covered.
  - By P0095's `fo_forced_erase`, the forced copy-last run's pools are the copy-free run's plus `c`, so one extra
    slot should suffice there. That is CLAIMED, not formalized.
  - The copy-free run is the actual run with `c`'s sampling bit set to `false`. Its probability is not handled here.
- **Losses** are fixed in advance and lie in `[0, 1]`. The data bound `Tmax = s·NE` costs `R ≥ 1 + log₂(s·NE/θ)` in
  `hT`.
- **Small failure probability** needs P0042's parameter regime. As in P0063/P0073 this is hand arithmetic and is not
  formalized.
- **Tests:** they show the hypotheses are jointly satisfiable only in the trivial regime (`s0 = |ι|`, `p = 0`,
  `kk = 0`), as P0073's tests do. There the failure bound is `≈ 152 > 1`, so the tests are a satisfiability check
  only: **no test exhibits an admissible configuration with a non-vacuous (< 1) bound.**
- No regret bound, no learner and no machine.

## What is proved (`Pool/P0109/GoodFO.lean`)

P0073 bounds the threaded process's pool sizes for cover data `C` **fixed in advance**. P0095's one-free-observation
process (`Pool.P0095.foRun`) merges with its **own** realized estimates `Chat`, which depend on the sampling and filter
coins. P0088 and P0105 each list this as the open "good run with adapted data" step. The point is that a merge
iteration's data never read its own filter bits.

**Locality.**
- `Pool.P0109.foRun_congr_φ`: the FO state at boundary `a` reads only the filter bits of units `< a`.
- `Pool.P0109.Chat_congr_φ`: the realized estimates up to time `a + 1` read only the filter bits of units `< a`. The
  merges at the end of unit `a` come after its observation.
- `Pool.P0109.stage_congrC` and `Pool.P0109.iterInT_congrC`: P0073's merge-iteration input at the end of unit `a`
  reads the cover data only up to `a + 1`, by P0083's congruences.
- `Pool.P0109.Cof` is the FO estimates as a function of P0073's coin array, for a fixed `y`.
  `Pool.P0109.Cof_local` says that changing the filter bits of iteration `(a, r, ℓ, k)` does not change `Cof` up to
  time `a + 1`.

**Probability.**
- `Pool.P0109.Lint_Chat_bounds`: with losses in `[0, 1]`, `0 ≤ Chat i b − Chat i a ≤ s·(b − a)`.
- `Pool.P0109.abad_le`: P0042's `prob_bad_le` for one input set and any data with bounded increments (extracted
  from P0073's proof).
- **`Pool.P0109.iter_slot_le_FO`**: one FO merge iteration is bad with probability `≤ delta`. The iteration's
  input and its cover data both depend on the coins. The proof uses P0046's `fresh_slot` with a coin-dependent
  integrand. Its invariance is `Cof_local` plus P0083's `filterRound_congr`. Its input invariance is
  `iterInT_congrC` plus P0073's `iterInT_local`.
- **`Pool.P0109.prob_not_goodRunT_FO`**: for every `y`,
  `P(not GoodRunT E thr0 (Cof ω) …) ≤ NE·D·δs + NE·D·(Lt+1)·K·delta`, with P0073's hypotheses and `Tmax = s·NE`.
  The proof is P0073's union bound, with `goodRunT_of_noBad` applied pointwise at `C := Cof ω`.

**What the slots must hold.**
- `Pool.P0109.mem_inherit_sub`, `Pool.P0109.members_startPools_sub` and
  `Pool.P0109.members_startPools_card_le`: the start-pool members (P0095's `members`, the copies laid out in the
  slots) are old members or new samples of threads whose epoch starts. So they number at most
  `D·(S' + (Lv−1)·S) + D·s0` when the boundary pools have levels `≥ 1` of size `≤ S`, level 0 of size `≤ S'`, and
  samples of size `≤ s0`. P0073 notes that it does not state these intra-unit sizes.
- **`Pool.P0109.prob_members_large_FO`**: for every fixed slot sequence `y`, except with probability
  `≤ NE·D·δs + NE·D·(Lt+1)·K·delta`, at every unit `a < NE` the FO process's start-pool members number at most
  `D·((s0 + D·Lv·S) + (Lv−1)·S) + D·s0`. The proof uses P0073's `tpools_card_le`, P0095's `foRun_pools_eq` and the
  count above. So with at least that many slots the process never overflows outside that event. That gives the
  probability of the overflow-free event that P0105's estimates and certificates are restricted to, for the actual
  run.

## Tests (`Pool/P0109/Tests.lean`)
- Positive control: `prob_members_large_FO` instantiated with
  - two copies, one thread, two levels and `s = 3` slots;
  - unit losses, `NE = 2`, `R = 1`, `K = 10`, `θ = 6`;
  - `M0 = S = 16`, `p = 0`, `ps = 1/2`, `s0 = 2`, `δs = 0`.

  So the hypotheses (including `BtHyp`, `hT` and `hρS`) are jointly satisfiable. This is the trivial regime only:
  the bound is `≈ 152 > 1` there, so the conclusion is vacuous in this instance (satisfiability check only).
- `members_startPools_card_le` on empty pools.

## Why it matters

On the free-observation route to P0027's `PlayBlindLearners` (CLAIMED plan, P0083), this step needed a new
probabilistic argument rather than a transfer of a K-query lemma. It turns out the same per-iteration fresh-slot argument works,
because the data at a merge are "fixed before the merge's filter coins", which is what P0083 conjectured. With it, the
remaining FO steps are:
- the clock-slot forced run (for counting);
- the in-law step between `occSort` and `occLast c` (a cap or no-overflow version is drafted, to be submitted after
  P0105);
- the learner on IW losses;
- the assembly (P0086/P0091 analogue, with per-copy data);
- the machine.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
