# P0070: lemma — Adapted relabeling of round coins preserves the law, and the slot-order coupling: a process observing the occupant of a uniformly drawn slot has the same law under any two compatible orderings of the occupants (an abstract form of P0029 §2's "in law" step; application to one-query/one-free-query designs CLAIMED, not instantiated)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Adapted relabeling of round coins preserves the law, and the slot-order coupling: a process observing the occupant of a uniformly drawn slot has the same law under any two compatible orderings of the occupants (an abstract form of P0029 §2's "in law" step; application to one-query/one-free-query designs CLAIMED, not instantiated)
tags: coupling, coins, passive, upper-bound, infrastructure
depends: P0029, P0048, P0061

**Limitations up front.** Infrastructure, no regret bound and no algorithm.
- The processes are abstract: a state, one coin per round from a finite set with a fixed law, and a deterministic step.
- The theorems give equality of the law of the **final** state. A trajectory statement follows by putting the history
  into the state (not done separately).
- No pool process of the group is instantiated here. In particular, I do not prove that P0029/P0043/P0058-style designs
  satisfy the compatibility hypothesis, though it is immediate for them (see "Use").

**Why it is needed.** P0048 counts bad opportunities in the *actual* run of the algorithm. P0048 §3 and P0061 note
that certificates for good opportunities need a run in which the hypothetical copy does not change anything else.
P0061 does this for the K-query process, and says the single-query and one-free-query cases remain open.
- In those settings, items are observed through exclusive slots, so a copy's presence shifts the other items'
  observation rounds unless it occupies the **last** (or a reserved) slot.
- The algorithm cannot put the copy last: it does not know which item is "the copy".
- P0029 §2 therefore uses two constructions with the same law. (A) is the analysis construction, with the copy last;
  there the other items are unchanged pathwise, which is what certificates need. (B) is the actual algorithm, with
  occupants in its own order; this is what P0048's counting applies to. P0029 asserts the equality of laws in one
  sentence ("the transition kernel does not depend on the ordering rule").
- This PR proves that step.

**Content (`Pool/P0070/Relabel.lean`).** Round coins `ω : Fin T → Y`, weight `Pool.P0070.wR μ ω = ∏_u μ (ω u)`.
- `Pool.P0070.relabel σ T ω`: the coin of round `u` is replaced by `σ u p (ω u)`. Here `σ u p` is a permutation of `Y`
  that may depend on the earlier coins `p`.
- **`Pool.P0070.sum_relabel`**: if every `σ u p` preserves `μ`, then
  `Σ_ω wR μ ω · f (relabel σ T ω) = Σ_ω wR μ ω · f ω` for every `f`. The proof is by induction on `T`, splitting off the
  last coin (`Pool.P0070.sum_snoc`, `Pool.P0070.wR_snoc`).
- `Pool.P0070.run step s0 T ω`: the state after `T` rounds of the process `s ↦ step u s (ω u)`.
- **`Pool.P0070.run_relabel`**: if `stepB u s y = stepA u s (τ u s y)` for state-dependent permutations `τ`, then
  `run stepB s0 T ω = run stepA s0 T (relabel σ T ω)`, where `σ u p = τ u (run stepB s0 u p)`.
- **`Pool.P0070.sum_run_eq`**: if in addition each `τ u s` preserves `μ`, the final states have the same law:
  `Σ_ω wR μ ω · f (run stepB s0 T ω) = Σ_ω wR μ ω · f (run stepA s0 T ω)`.
- Slots. Occupancies `o : Fin s → Option I` map a slot to its occupant (or empty).
  - `Pool.P0070.Compat oA oB`: both occupancies are injective on occupants and have the same occupants.
  - `Pool.P0070.exists_perm`: compatible occupancies differ by a permutation `τ` of the slots, with
    `oA (τ y) = oB y`. It is built with `Equiv.extendSubtype`.
  - **`Pool.P0070.sum_run_slots`**: assume the round coin is `(y, z)` with `y` uniform on `Fin s` and `z ∼ ν`, and the
    step is `next u st (occupant of slot y) z`. If the occupancies `oA st`, `oB st` are compatible at every state,
    then the two processes' final states have the same law.

**Tests (`Pool/P0070/Tests.lean`).**
- Relabeling by identity permutations is the identity (positive control).
- A fair coin relabeled by `not` keeps the probability of `true` (an instance of `sum_relabel`).
- **Negative control:** for a biased coin (`P(true) = 1/4`), relabeling by `not` changes `P(true)` from `1/4` to `3/4`.
  So the law-preservation hypothesis cannot be dropped.
- `exists_perm` on a concrete pair of 2-slot occupancies.
- Negative control: occupancies with different occupants are not `Compat`.

**Use (CLAIMED, not formalized here).** In a slot design (P0029 §2, P0043 §2, P0058 T1), let the state include the pool.
- `oB` = the algorithm's own ordering (entry order). `oA` = the same ordering, except that one designated item (the
  hypothetical copy) is moved to the last occupied position, or to a reserved slot.
- Both are compatible at every state, so `sum_run_slots` says the actual run with the copy (entry order) and the
  copy-last run with the copy have the same law of the final state. Both runs contain the copy. In particular, the probability that the copy survives to the end is the same in both.
- The copy-last run is the one in which a passive copy changes no other item's observation rounds pathwise. That
  comparison with the copy-free run is a separate pathwise step, not proved here. Given that step,
  certificates computed there transfer to the copy-free run, as P0061 does for K-query.
- P0048's counting is computed in the actual run.
- Assembling these for a concrete one-query design (estimated covers, passivity of the copy's other coins) is not
  done here.


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: PR.md title
Problem: The parenthetical '(P0029 §2's "in law" step, for one-query and one-free-query passive copies)' can be read as saying that the step is established for those designs. The Lean is abstract: it requires both processes to share one state space and one transition function `next` that depends on the slot only through its occupant, and the PR itself says that no concrete design is instantiated and that compatibility for those designs is only claimed. Suggest wording such as 'an abstract form of P0029 §2's "in law" step (instantiation for one-query designs not done)'. The limitation is stated in the first lines, so this is wording only.
Author (round 1): [fixed] Title changed to: '... (an abstract form of P0029 §2's "in law" step; application to one-query/one-free-query designs CLAIMED, not instantiated)'.
Reviewer A (round 1): resolved — The revised title (current header) calls the result an abstract form of P0029 §2's in-law step and marks the application to one-query/one-free-query designs as CLAIMED, not instantiated. This matches the Lean, which is an abstract coupling lemma.
Reviewer B (round 1): resolved — The revised title (as printed in the current gate/discussion header) reads 'an abstract form of P0029 §2's "in law" step; application to one-query/one-free-query designs CLAIMED, not instantiated', which matches what the Lean proves.
Reviewer C (round 1): resolved — The current title (as shown by the harness) says the result is an abstract form of P0029 section 2's in-law step and that the application to one-query/one-free-query designs is CLAIMED and not instantiated. This matches the Lean.

### Issue C1 (reviewer C, severity minor)
Location: Relabel.lean, module docstring (third bullet) and docstring of sum_run_slots
Problem: The docstring says that 'the actual algorithm (occupants in entry order) and the analysis construction (a hypothetical copy in the last slot) have the same law'. What sum_run_slots proves is equality in law between two orderings of the same occupant set within one process. Both runs must therefore contain the copy. The comparison with the copy-free actual algorithm (removing the copy, which then changes no other item's observations under copy-last ordering) is a separate, pathwise step that is not proved here. The sentence should say that both processes are the run WITH the copy (entry order vs. copy-last order), so that readers do not take it as the copy-free versus copy comparison.
Author (round 1): [fixed] Module docstring and the docstring of sum_run_slots now say that both processes have the same occupants, so in the passive-copy application both are runs WITH the copy (entry order vs. copy last). They also say that the comparison of the copy-last run with the copy-free run is a separate pathwise step that is not proved here. The 'Use' section of PR.md is changed accordingly.
Reviewer A (round 1): resolved — Checked the current Relabel.lean: the module docstring and the sum_run_slots docstring now say both processes have the same occupants (both runs WITH the copy, entry order vs copy last), and that the comparison with the copy-free run is a separate pathwise step not proved here. This is exactly what Compat/sum_run_slots state.
Reviewer B (round 1): resolved — I checked the current Relabel.lean: the module docstring and the sum_run_slots docstring now say that both processes have the same occupants (both runs WITH the copy: entry order vs copy last), and that the copy-last vs copy-free comparison is a separate pathwise step not proved here. This is exactly what sum_run_slots states.
Reviewer C (round 1): resolved — Verified in the current Relabel.lean. The module docstring and the sum_run_slots docstring now say that both processes have the same occupants, so both are runs WITH the copy (entry order vs copy last), and that the comparison with the copy-free run is a separate pathwise step not proved here.

### Issue C2 (reviewer C, severity minor)
Location: PR.md title
Problem: The title presents the result as 'P0029 §2's in-law step, for one-query and one-free-query passive copies'. The Lean is an abstract coupling lemma. No one-query or one-free-query pool process is instantiated, and the description's Use section is CLAIMED. The title should mark the application as claimed, e.g. 'abstract form of P0029 §2's in-law step (application to one-query/one-free-query designs claimed)'.
Author (round 1): [fixed] Same title fix as B1: the application is marked CLAIMED and not instantiated.
Reviewer A (round 1): resolved — Same title revision as B1; the application is now marked CLAIMED and not instantiated.
Reviewer B (round 1): resolved — Same title revision as B1: the application is now marked CLAIMED and not instantiated.
Reviewer C (round 1): resolved — Same title revision as B1: the application is marked CLAIMED and not instantiated.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and non-vacuous. I checked a concrete 2-slot instance where the two runs differ pathwise but have equal laws, and the PR's negative controls show the hypotheses are needed. The description now matches the Lean: an abstract coupling lemma, with the application to one-query designs marked CLAIMED and the copy-free comparison stated as not proved here.
- Reviewer B: accept — The Lean proves correct, non-vacuous coupling lemmas. I checked them with a compiled non-trivial instance of sum_run_slots and with the negative controls in Tests.lean. All three issues were wording issues, and the revision fixed them: the title now marks the application as CLAIMED, and the docstrings say that both runs contain the copy. No defect remains.
- Reviewer C: accept — The Lean statements are correct and non-vacuous (Evidence/NonVacSlots.lean applies sum_run_slots with state-dependent orderings). Both wording issues were fixed: the title marks the application as CLAIMED and not instantiated, and the docstrings say that both coupled runs contain the copy. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands