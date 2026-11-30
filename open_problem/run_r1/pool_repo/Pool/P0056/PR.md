type: lemma
title: The multi-thread walk WITH inheritance (PR23 Lemma 4.18 scheme, as read here): P0049's walk bounds under a weaker hypothesis that allows good intervals to cross parent epochs, by counting length classes
tags: upper-bound, walk, pool, boosting
depends: P0049

**What this is.** It removes the main limitation of P0049. P0049's `Hyp.ev_le` forces each good interval to end
inside its parent epoch (restart without inheritance). As its review noted (issues C1/C3), that is not Peng–Rubinstein's
scheme. In PR23 (arXiv:2303.01673, §4.2, Baseline₊, Definition 4.17), a copy that survives a restart is inherited by a
coarser thread, so its eviction time can lie beyond the parent epoch. PR23's Lemma 4.19 bounds the bad-epoch counts of
*that* scheme. This PR proves the same walk bounds for it. The walk is the same object (`Pool.P0049.walk`, same events).

**Limitations up front.**
- Deterministic. The bad-epoch counts `H_i` are not bounded here; that is P0045's C5 (PR23 L4.19). The per-interval
  cost is a hypothesis; for chain covers through specialists see P0054 (under review).
- Covers still happen at epoch ends: of thread `j` inside the parent epoch, and of a coarser thread after crossing.
  Mid-epoch evictions (P0029/P0032/P0036 designs) are not covered.

**The hypothesis `Pool.P0056.HypI`.** It is the same as `Pool.P0049.Hyp` except that `ev_le` is replaced by
- `ev_leT`: `e ≤ T`;
- `ev_cross`: if a thread-`j` copy's interval `[a, e)` crosses the end of its thread-`i` ancestor epoch (`i < j`,
  `nxt i a < e`), then `B i ∣ e`.
This is **our reading** of PR23's `K(a)` (Definition 4.17), not proved in Lean: after the end of the thread-`i` ancestor, the timesteps reachable by `⊕` are epochs of threads
`≤ i`, so a cover can only happen at a multiple of `B i`.
- `Pool.P0056.HypI.of_hyp`: P0049's `Hyp` implies `HypI`, so this generalizes P0049.
- `ev k a = none` now means "never covered before `T`", which we read as PR23's "survives to the end".
- **Downstream obligation.** `HypI` is a hypothesis. That a concrete algorithm's eviction data satisfies it (in particular
  `ev_cross` when a copy crosses several ancestor epochs) must be proved for that algorithm, before PR23's Lemma 4.19
  counts are used for this walk's `H_i`. Nothing here establishes the correspondence with PR23.

**Proved.**
- `Pool.P0056.slen_le`, the counting invariant, by length class as in PR23 L4.18(ii). The good intervals shorter than
  `B i`, plus the bad deepest epochs, have total length `≤ B i · H_i`, with `H_i = ((walk …).map (Pool.P0049.nb i)).sum`.
  Key step: a short interval cannot cross its thread-`i` ancestor (crossing forces an end at a multiple of `B i`, hence
  length `≥ B i`). Another invariant is maintained along the walk: at thread `> i`, the thread-`i` ancestor is a
  visited bad epoch.
- `Pool.P0056.sum_le_walkI` (**main**). Assume every good interval `[a,e)` costs `≤ α√(e−a) + β` and every bad deepest
  epoch costs `≤ c` (`α, β ≥ 0`). Then `Σ_{u<T} r u ≤ wt 0 · T + Σ_{i<D} wt (i+1) · B i · H_i + c · H_D`. This is the same
  bound as `Pool.P0049.sum_le_walk`, now under `HypI`. Each good interval is charged to its length class:
  `[B 0, ∞)`, or `[B (k+1), B k)`, via `Pool.P0056.ccl`.
- `Pool.P0056.sum_le_walkI_dyadic`: if `B i = 2 B (i+1)` for `i < D`, `c ≥ 0` and `H_i ≤ h`, the total is
  `≤ α T/√(B 0) + β T/(B 0) + 2 D h (α√(B 0) + β) + c h`.
- Re-proved under `HypI`: `Pool.P0056.sum_Ico_eq_walk` (the good intervals and bad deepest epochs partition `[s, T)`),
  `Pool.P0056.valid_of_mem`, `Pool.P0056.badStart_sorted`, `Pool.P0056.nb_le_card` (`H_i ≤` the number of all bad thread-`i`
  epochs).

**Tests (`Pool/P0056/Tests.lean`).** `D = 1`, `B = (2,1)`, `T = 4`.
- `evI`: the thread-1 copy at round 0 is covered at round 4, crossing its parent epoch `[0,2)`.
  - `hypI_x`: it satisfies `HypI`. `not_hyp_x`: P0049's `Hyp` rejects it.
  - `walk_x`: the walk is `[bad 0 0, good 0 4 1]`.
  - The halving hypothesis of the dyadic corollary holds for it.
- Negative control `not_hypI_bad`: a cover at round 3 (crossing, not a multiple of `B 0`) violates `HypI`.
