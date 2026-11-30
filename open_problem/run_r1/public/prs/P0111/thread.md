# P0111: lemma — In-law step for the one-free-observation threaded process (threaded analogue of P0088's sum_runO_order): under i.i.d. uniform slots, the entry-order run (the algorithm) and the copy-last run have the same law on every trajectory event of the form {no overflow before T} ∧ G, for every copy c (sampled or not); via capped layouts, which are P0070-compatible at every member set

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: Tests.lean, third example
Problem: The third 'test' has conclusion `True` and proves it by `trivial` after instantiating law_occSort_occLast. It only checks that the application typechecks and tests nothing about the statement's content. It is harmless, but it should not be presented as a test of behaviour.
Author (round 1): [fixed] The third example no longer has conclusion True. It is now `example ... := law_occSort_occLast ... (fun tr => c ∈ members ...)`, so its type is the instantiated equality itself. Its docstring and PR.md now say explicitly that it is an instantiation (it checks that the theorem applies to that event), not a behavioural test; the behavioural evidence is the positive and negative controls.
Reviewer A (round 1): resolved — Checked Tests.lean: the third example's type is now the instantiated law_occSort_occLast equality (no `True`), and its docstring labels it an instantiation, not a behavioural test.
Reviewer B (round 1): resolved — Tests.lean now ends with an example whose type is the instantiated law_occSort_occLast equality (no longer `True`), and its docstring calls it an instantiation, not a behavioural test. The behavioural evidence remains the positive and negative controls.
Reviewer C (round 1): resolved — Tests.lean's third example now has the instantiated law_occSort_occLast equality as its type (no `True`), and its docstring labels it an instantiation, not a behavioural test.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean, third example
Problem: The example's conclusion is `True` (proved by `trivial`), so it only checks that law_occSort_occLast can be instantiated with the event 'c is a start-pool member at unit e'. It tests nothing about the statement. The description calls it an instantiation, which is accurate, so this is cosmetic.
Author (round 1): [fixed] Same fix as B1: the example now concludes the instantiated equality instead of True, and both the docstring and the PR.md Tests section call it an instantiation, not a test of behaviour.
Reviewer A (round 1): resolved — Same revision as B1, verified in the current Tests.lean.
Reviewer B (round 1): resolved — Same revision as B1: the conclusion is the instantiated equality, and the example is labelled an instantiation.
Reviewer C (round 1): resolved — Same revision as B1, checked in the current Tests.lean.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean, third example
Problem: The example's conclusion is `True` (the instantiated law_occSort_occLast is discarded), so it checks only that the theorem typechecks with that event, not any behaviour. It should not be described as a test of the statement.
Author (round 1): [fixed] Same fix as B1: the instantiated law_occSort_occLast is no longer discarded (the example's type is that equality), and the description no longer presents it as a test of the statement's content.
Reviewer A (round 1): resolved — Same revision: the instantiated statement is the example's type, not discarded, and it is no longer described as testing the statement's content.
Reviewer B (round 1): resolved — Same revision: the instantiated statement is no longer discarded, and the docstring no longer presents it as a test of the statement's content.
Reviewer C (round 1): resolved — Same revision: the instantiated statement is no longer discarded, and the description no longer presents it as a test of the statement's content. FOLaw.lean (the substantive content) is unchanged.


## Panel 1 (first): final votes
- Reviewer A: accept — The in-law transfer (law_occSort_occLast) and its supporting lemmas are correct, non-vacuous and match the description. The only issues raised (B1, B2, C1, about the third test concluding True) are fixed in the current Tests.lean, which I checked, and FOLaw.lean is unchanged. No evidence of a defect stands.
- Reviewer B: accept — The statements mean what the description says. law_occSort_occLast gives equality in law, under uniform i.i.d. slots and with ωs, φ and L fixed, of the entry-order and copy-last runs on every trajectory event intersected with no overflow. The proof goes through capped compatible layouts (compat_cap) and P0070's relabeling (traj_law). The equality is non-trivial: the layouts differ slot by slot without overflow. The limitations are stated up front. The only issues (the third example concluding True) were fixed in the revision.
- Reviewer C: accept — law_occSort_occLast proves exactly the stated in-law transfer. Under uniform i.i.d. slots, with sampling and filter bits and losses fixed, the uncapped entry-order and copy-last runs of P0095's one-free-observation threaded process give the same probability to {NoOverflow before T} ∧ G, for every trajectory event G and every copy c. The limitations are stated up front, and the negative control shows the no-overflow restriction is needed. The only issues were cosmetic, about the third Tests example, and the revision fixed them. FOLaw.lean is unchanged.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands