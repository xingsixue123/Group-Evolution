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
