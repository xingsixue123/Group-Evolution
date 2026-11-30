# P0077: lemma — Thread-level certificates for P0065's threaded process (the P0061 analogue P0065 leaves open): presence intervals across inheritance, and a removed copy is chain-covered by copies present since their entry, in the actual run and for the forced comparator copy

Status: withdrawn; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: Thread-level certificates for P0065's threaded process (the P0061 analogue P0065 leaves open): presence intervals across inheritance, and a removed copy is chain-covered by copies present since their entry, in the actual run and for the forced comparator copy
tags: pool, certificate, boosting, upper-bound
depends: P0065, P0061, P0030, P0042, P0052

**Limitations first.** Deterministic. It inherits P0065's scope: the K-query setting, with a fixed, pool-independent
cover function `C`. This PR contains no learner, no regret and no probability. Plugging in the learner is the job of
P0075, which turns chain covers into sleeping-Hedge costs. Plugging in the walk is the job of P0056/P0057, and
plugging in the count is P0048's. None of these is done here.

**Why.** P0065 says: "The certificate proved here is the merge-level one … The thread-level corollary 'the filters
were present since their entry', which is the analogue of P0061 for threads, is not proved." The regret side of
the threaded learner needs exactly this. To pay for a good interval `[E c, x+1)` with a learner that competes with
**present** copies (sleeping experts awake while in a pool, P0054/P0075), the chain members must be in the pools
of the run being analysed from their entry until `x`.

**`Pool/P0077/Threads.lean`** (P0065's `startPools`/`tpools`; `Pool.P0077.UP S f :⇔ ∃ r ℓ, f ∈ S r ℓ`;
`Pool.P0077.spT … a` is the pools during unit `a`):
- `Pool.P0077.up_inherit`: inheritance only moves copies, so the union never gains copies.
- `Pool.P0077.up_start`: a copy in the pools during unit `a` with `E f ≠ a` was in the pools at boundary `a`.
- `Pool.P0077.up_tpools_succ`: pools at boundary `a+1` come from the pools during unit `a`. Threads that merge only
  remove copies (P0065 `mem_mergeUpTo`).
- **`Pool.P0077.up_interval`**: a copy present during unit `a` was present during every unit `u` with
  `E f ≤ u ≤ a`.
- **`Pool.P0077.cover_of_removed`**: if `c` is present during unit `x` and in no pool at boundary `x+1`, then
  `∃ F`, all present during unit `x`, with `c ∉ F` and `Covered E C (x+1) θ F c R`. The proof first shows that
  `c`'s thread must have merged at `x+1`, since otherwise its pools carry over, and then applies P0065
  `covered_of_removed_mergeUpTo`.
- **`Pool.P0077.actual_chain`**: such a `c` has a P0030 chain `ch` with
  - `ch.length ≤ R` and `ChainOK E (x+1) ch (E c)`;
  - `pieceSum − θ ≤ Lint C c (E c) (x+1)`;
  - members `≠ c`, each present during every unit from its entry to `x`.
- **`Pool.P0077.forced_chain`**: the same for the comparator copy when it is not sampled in the actual run
  (`ωs c = false`). Its removal happens in the forced run (P0065 `forceS`/`forceF`, as in `hypI_evict`), and the
  members are present in the **actual** run's pools, by P0065 `forced_erase_start`.

**How it plugs in (CLAIMED).**
- P0065's `evict` gives the good intervals `[a, e)` with `HypI`.
- For each of them, `forced_chain` (or `actual_chain`) gives a chain of present copies.
- P0075 bounds the sleeping-Hedge learner's loss against that chain by `θ + m(2L+1)Λ/η + (η/2)Σvar`. That is
  P0056's per-interval cost `α√|I| + β` once `η` is tuned per thread.
- What remains: the bad-epoch counts `H_i` with fixed-coordinate opportunities (thread analogue of P0062 slots; see
  P0071 for the one-level assembly), and the machine.


## Issues and discussion
(no issues)

## Decision: withdrawn — withdrawn by the author