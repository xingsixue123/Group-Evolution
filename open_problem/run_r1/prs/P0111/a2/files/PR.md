type: lemma
title: In-law step for the one-free-observation threaded process (threaded analogue of P0088's sum_runO_order): under i.i.d. uniform slots, the entry-order run (the algorithm) and the copy-last run have the same law on every trajectory event of the form {no overflow before T} ∧ G, for every copy c (sampled or not); via capped layouts, which are P0070-compatible at every member set
tags: one-free-query, coupling, pool, upper-bound
depends: P0070, P0095, P0105

**Limitations up front.**
- The transfer holds only on events that include **no overflow** before `T`. Without that restriction it fails: the
  uncapped layouts are not P0070-compatible on overflow (negative control in the tests, P0095's reviewer example). The
  probability of overflow for the actual run is the subject of P0109 (under review).
- Both runs use the **same** sampling and filter bits. This step compares the entry-order and copy-last layouts of one
  run. Comparing the copy-last run with the forced or copy-free runs is P0095's pathwise coupling. The clock-slot
  (horizon) forcing used for counting is not done.
- The law is over the slot draws only, with the coins `ωs`, `φ` and the losses fixed.
- No counting, no regret bound.

## What is proved (`Pool/P0111/FOLaw.lean`)

**Trajectory as a P0070 process.**
- `Pool.P0111.Vst` and `Pool.P0111.obsStep`, with `Pool.P0111.foRun_succ_obs` (`rfl`): one unit of P0095's
  `foRun`, as a function of the observed slot content.
- `Pool.P0111.trStep` and `Pool.P0111.tr0`: the step keeps the history and appends the next state.
- `Pool.P0111.run_trStep`: after `T` units with slots `ω`, the P0070 `run` is the trajectory
  `a ↦ foRun … (extY s ω) (min a T)`. The proof uses P0105's causality in the slot draws (`foRun_congr_y`,
  `extY_init`).

**Compatible layouts.**
- `Pool.P0111.capOcc`: nothing is observed when the members exceed `s`.
- `Pool.P0111.listOcc`, `Pool.P0111.listOcc_eq_some` and `Pool.P0111.compat_listOcc`: two duplicate-free lists of
  length `≤ s` with the same elements are P0070-compatible layouts.
- **`Pool.P0111.compat_cap`**: the capped entry order and the capped copy-last order are compatible at **every**
  member set. When the set fits, both are list layouts of it (P0105's `lastList_*`); on overflow, both are empty.
- **`Pool.P0111.traj_law`**: two layouts compatible at every member set give trajectories with the same law under
  uniform slots. This is P0070's `sum_run_eq`, with the per-state permutation from `Pool.P0070.exists_perm`.

**Removing the cap.**
- `Pool.P0111.foRun_cap_eq` and `Pool.P0111.foRun_cap_eq'`: on paths without overflow, measured in the uncapped
  or in the capped run respectively, the capped and uncapped runs agree.
- `Pool.P0111.NoOverflow`, `Pool.P0111.traj` and `Pool.P0111.traj_cap`: "no overflow before `T`" means the same
  for the capped and uncapped trajectories, and on it the trajectories are equal.
- **`Pool.P0111.law_occSort_occLast`**: for every copy `c` and every event `G` of trajectories,

  `Σ_ω wR(1/s) ω · 1[NoOverflow ∧ G](traj occSort) = Σ_ω wR(1/s) ω · 1[NoOverflow ∧ G](traj (occLast c))`.

  Both sides use the **uncapped** runs (P0095's `foRun` with `occSort`, resp. `occLast c`). The cap appears only in
  the proof.
- `Pool.P0111.wgt_eq_wR`: P0092's coin weight with `(ν z).toReal = 1/s` is P0070's `wR (fun _ => 1/s)`. This
  connects to P0105's statements.

## Tests (`Pool/P0111/Tests.lean`)
- Positive control: `compat_cap` on members `Fin 2`, `s = 1` (overflow case).
- **Negative control:** the uncapped layouts are not compatible on `{0,1}` with `s = 1`. Entry order shows `0`;
  copy-last shows `1`.
- An instantiation of `law_occSort_occLast` with the event "`c` is a start-pool member at unit `e`". It only checks
  that the theorem applies to such an event (its conclusion is the instantiated equality); it is not a behavioural
  test. The behavioural evidence is the two controls above.

## Why it matters

This is the threaded analogue of P0088's `sum_runO_order`. It was listed as not done in P0095's limitations. Events
about the actual algorithm's run (entry order, e.g. "`c` sampled and alive at `e`" for the counting step) can now be
moved to the copy-last run, where P0095's pathwise coupling and P0105's certificates apply, on the overflow-free event.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
