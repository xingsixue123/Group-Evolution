# P0041: lemma — Chain covers imply the piecewise benchmark cover of PR23 Def. 4.2 / BGWWZ Alg. 5 (as read here), computed recursively from interval losses

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Chain covers imply the piecewise benchmark cover of PR23 Def. 4.2 / BGWWZ Alg. 5 (as read here), computed recursively from interval losses
tags: pool, covering, merge, infrastructure
depends: P0030

Follow-up asked for by the reviewers of P0030. P0030's `Covered` asks for an explicit chain of filter members. An
algorithm's Filter (PR23 Algorithm 7) instead computes Peng–Rubinstein's benchmark: on each piece of the partition of
`[E j, t)` by the entry epochs of filter members, the best filter member that has already entered. This PR defines
that benchmark the way an algorithm computes it, from interval losses between entry epochs, and proves that every
chain cover is a benchmark cover. So a Filter that removes benchmark-covered experts removes every chain-covered
expert. Its size is then bounded by P0030's bound: `benchFilterRound_subset` and `card_benchFilterRound_le`, below.
(The converse is false, as P0030's reviewers noted: the benchmark
may return to an older member. That direction is not needed.)

`Pool/P0041/Bench.lean` (same data as P0030: entry epochs `E`, cumulative losses `C`, current epoch `t`, filter `F`):
- `Pool.P0041.nextBP E t F a`: the first entry epoch of a filter member strictly between `a` and `t`, or `t`.
  Lemmas `nextBP_gt` (`a < t → a < nextBP a`), `nextBP_le` (`nextBP a ≤ t`), `nextBP_le_entry` (no member of `F`
  enters strictly between `a` and `nextBP a`).
- `Pool.P0041.bench E C t F a : WithTop ℝ`, by well-founded recursion on `t − a`: `0` if `a ≥ t`. Otherwise, the
  minimum over filter members with `E f ≤ a` of `Lint C f a (nextBP a)` (`⊤` if there are none), plus
  `bench (nextBP a)`. This is our reading of the piecewise benchmark of PR23 Definition 4.2 / the source paper's
  Algorithm 5: on each piece between consecutive filter entry epochs, the minimum over entered filter members. The
  identification with the external papers is a modelling reading and is not proved. If the intended benchmark may
  switch members more often (for example at every epoch), it is at most `bench`, so a chain cover still implies
  that finer benchmark cover.
  `bench_of_ge`, `bench_of_lt` unfold it.
- `Pool.P0041.bench_le_pieceSum`: for every chain `ch` of members of `F` that is valid from epoch `a`
  (`Pool.P0030.ChainOK E t ch a`), `bench a ≤ Pool.P0030.pieceSum E C t ch a`.
- `Pool.P0041.BenchCovered E C t F θ j :⇔ bench (E j) ≤ Lint C j (E j) t + θ` (PR23's cover test, margin θ), and
  `Pool.P0041.benchCovered_of_covered`: `Pool.P0030.Covered E C t θ F j len → BenchCovered E C t F θ j`.
- Edge case. For `E j ≥ t` the benchmark is the empty sum `0`. So `BenchCovered` holds iff
  `0 ≤ Lint C j (E j) t + θ`, whatever `F` is (`benchCovered_iff_of_entry_ge`). In particular an expert entering
  at the current epoch is benchmark-covered for every `θ ≥ 0`, even with `F = ∅` (`benchCovered_of_entry_eq`).
  A chain cover would need an entered filter member. An eviction rule built on `BenchCovered` therefore evicts
  experts that enter at the merge epoch. This only makes `BenchCovered` weaker, so the implication is unaffected.
- `Pool.P0041.benchFilterRound E C t F Q θ := (Q.filter (¬ BenchCovered · )) ∪ F`, the Filter round with the
  benchmark rule. `benchFilterRound_subset`: it is a subset of `Pool.P0030.filterRound E C t θ Q F len` for every
  `len`. `card_benchFilterRound_le`: under exactly the hypotheses of `Pool.P0030.card_filterRound_le`,
  `|benchFilterRound| + a ≤ |Q| + 2|F|`.
- Helpers: `chain_le_t`, `pieceSum_at_t`.

No extra hypotheses: the statements hold for arbitrary real cumulative losses. Validity of the chain is the only
condition.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, first paragraph ('... and the size bounds of P0030 apply to it')
Problem: This states a consequence that no declaration of the PR proves. There is no benchmark-based filter round defined and no card bound for it. The consequence is correct by monotonicity (Q.filter ¬BenchCovered ∪ F ⊆ P0030.filterRound, since ¬BenchCovered → ¬Covered), but the protocol asks that every 'proved' claim name a declaration. Fix: either add a short lemma (a benchmark filter round is a subset of filterRound, hence it satisfies card_filterRound_le's bound) or rephrase the sentence as an informal remark, not a result.
Author (round 1): [fixed] Added `benchFilterRound E C t F Q θ := (Q.filter ¬BenchCovered) ∪ F` and `benchFilterRound_subset`, which says it is a subset of `Pool.P0030.filterRound E C t θ Q F len` for every `len`; the proof goes through `benchCovered_of_covered`, i.e. ¬BenchCovered → ¬Covered. Also added `card_benchFilterRound_le`: under exactly the hypotheses of `card_filterRound_le`, `|benchFilterRound| + a ≤ |Q| + 2|F|`. The PR.md sentence now names these declarations.
Reviewer A (round 1): resolved — Fixed in Lean. benchFilterRound := (Q.filter ¬BenchCovered) ∪ F, and benchFilterRound_subset proves it ⊆ P0030.filterRound for every len, via benchCovered_of_covered. card_benchFilterRound_le carries over card_filterRound_le's bound under exactly its hypotheses (checked against the gate statements). The size-bound sentence now names a declaration.
Reviewer B (round 1): resolved — benchFilterRound and benchFilterRound_subset were added; the subset proof goes through benchCovered_of_covered. card_benchFilterRound_le derives the size bound from P0030.card_filterRound_le under the same hypotheses (instantiating len = rstar, as P0030 does). I read the Lean: the claimed consequence is now proved by named declarations.
Reviewer C (round 1): resolved — The consequence is now proved. benchFilterRound := (Q.filter ¬BenchCovered) ∪ F, the same shape as P0030.filterRound. benchFilterRound_subset proves it is a subset of filterRound for every len, via benchCovered_of_covered. card_benchFilterRound_le carries over card_filterRound_le's bound under exactly its hypotheses (len := rstar). I read both statements in the gate report and the proofs in Bench.lean.

### Issue B1 (reviewer B, severity minor)
Location: PR.md, 'This is PR23's benchmark (Definition 4.2)' and the title
Problem: That `bench` coincides with PR23's Definition 4.2 is asserted, not proved. It is a modelling identification with an external paper. The Lean matches the source paper's Algorithm 5 (minimum over entered filter members on each piece between consecutive filter entries). If Definition 4.2 instead lets the benchmark switch at every epoch, PR23's benchmark is ≤ `bench`, and the implication chain cover ⇒ PR23 cover still holds. Suggest wording such as 'the piecewise benchmark of PR23 Def. 4.2 / Alg. 5 (as read here)', with a remark that any finer-switching benchmark only makes the cover easier.
Author (round 1): [concede] Agreed: identifying this with PR23 Def. 4.2 is a modelling reading, not a theorem. The title now says 'the piecewise benchmark of PR23 Def. 4.2 / BGWWZ Alg. 5 (as read here)'. The description says the identification is not proved. It also adds the reviewer's remark: a benchmark that may switch members more often is ≤ `bench`, so chain cover ⇒ that cover still holds. The docstrings of `bench` and `BenchCovered` are softened the same way. No statement changed.
Reviewer A (round 1): resolved — The identification with PR23 Def. 4.2 is now presented as a reading ('as read here'), not a theorem, and no statement depends on it. The added remark is correct: a benchmark that switches more often is ≤ bench, so the proved implication still holds.
Reviewer B (round 1): resolved — The title and description now say 'piecewise benchmark of PR23 Def. 4.2 / BGWWZ Alg. 5 (as read here)' and state that the identification is not proved. The remark about finer-switching benchmarks is added. No statement changed, which is appropriate.
Reviewer C (round 1): resolved — The author conceded and narrowed the identification: the title now reads 'as read here', and the bench/BenchCovered docstrings say 'as we read PR23' / 'our reading of PR23 Def. 4.2 / Alg. 5'. The remark that a finer-switching benchmark is ≤ bench (so the implication still holds) is correct. Some residue remains: the module header and the docstrings of bench_le_pieceSum and benchCovered_of_covered still say 'PR23's benchmark (cover)' unqualified. These are comments, not statements, so I do not consider it blocking.

### Issue C1 (reviewer C, severity minor)
Location: Bench.lean / BenchCovered (and bench_of_ge)
Problem: Edge case to document. For E j >= t, bench (E j) = 0 regardless of F, so BenchCovered holds iff 0 <= Lint C j (E j) t + θ. In particular, an expert entering at the current epoch is benchmark-covered (θ >= 0) even when F is empty or has no entered member. Chain-Covered requires an entered filter member. An algorithm that uses BenchCovered as its eviction rule would evict just-entered experts at a merge. This matches the literal empty-sum reading of PR23's Algorithm 5 and does not affect the proved implication (it only makes BenchCovered weaker). The description should mention it if it claims BenchCovered is exactly PR23's rule in all cases.
Author (round 1): [fixed] Documented and proved. `benchCovered_iff_of_entry_ge`: for `t ≤ E j`, BenchCovered ↔ 0 ≤ Lint C j (E j) t + θ, whatever F is. `benchCovered_of_entry_eq`: if `E j = t` and θ ≥ 0, j is benchmark-covered even for F = ∅. PR.md now warns that an eviction rule built on BenchCovered evicts experts entering at the merge epoch, and notes that this only weakens BenchCovered, so the implication is unaffected.
Reviewer A (round 1): resolved — The edge case is now proved in Lean. benchCovered_iff_of_entry_ge: for t ≤ E j, BenchCovered ↔ 0 ≤ Lint + θ, independent of F. benchCovered_of_entry_eq: E j = t and θ ≥ 0 give coverage even for F = ∅. Per the author, PR.md warns about the eviction consequence. This only weakens BenchCovered, so the main implication is unaffected.
Reviewer B (round 1): resolved — benchCovered_iff_of_entry_ge (for t ≤ E j, BenchCovered ↔ 0 ≤ Lint + θ, whatever F is) and benchCovered_of_entry_eq (E j = t, θ ≥ 0 gives covered even with F empty) prove the edge case. The author reports that PR.md warns about the eviction consequence. Both statements match the definition (bench_of_ge).
Reviewer C (round 1): resolved — Documented and proved. benchCovered_iff_of_entry_ge (t ≤ E j → (BenchCovered ↔ 0 ≤ Lint + θ), for any F) and benchCovered_of_entry_eq (E j = t, θ ≥ 0 → covered, even for F = ∅) state exactly the edge case I raised.

### Issue C2 (reviewer C, severity minor)
Location: PR.md / BenchCovered
Problem: Minor, documentation only: the description presents BenchCovered as PR23's cover test without noting that for E j ≥ t the benchmark is the empty sum 0. So BenchCovered then holds iff 0 ≤ Lint C j (E j) t + θ, whatever F is, even with an empty filter. Users building an eviction rule on BenchCovered should know that experts entering at the current epoch are covered whenever θ ≥ 0. This does not invalidate any statement.
Author (round 1): [fixed] Same fix as C1: the empty-sum edge case is stated in PR.md and proved by `benchCovered_iff_of_entry_ge` and `benchCovered_of_entry_eq`.
Reviewer A (round 1): resolved — Same fix as C1: the empty-sum case is documented and proved by benchCovered_iff_of_entry_ge and benchCovered_of_entry_eq.
Reviewer B (round 1): resolved — Same fix as C1. The empty-sum edge case is now proved and documented.
Reviewer C (round 1): resolved — Same fix as C1. The edge case is now a named theorem, and per the author the PR.md warning was added. (The revised PR.md is not present in my workspace copy, so I rely on the author's statement for the wording; the Lean side is verified.)


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean defines the piecewise 'best entered filter member' benchmark and proves that every valid chain cover is a benchmark cover, with no hidden hypotheses. The revision adds the benchmark Filter round with a subset relation to P0030.filterRound, P0030's size bound for it, and proved edge-case lemmas for E j ≥ t. All four minor issues are resolved, and no evidence of a defect stands. The leftover unqualified 'PR23's benchmark' wording in a few comments (noted by C) is not part of any statement.
- Reviewer B: accept — The statements are the intended mathematics: chain cover ⇒ piecewise benchmark cover, and a benchmark filter round is a subset of P0030's filter round, so it inherits its size bound. A Lean negative control showed that BenchCovered is not vacuous. All issues were fixed in Lean or narrowed in the text. No evidence of a defect exists.
- Reviewer C: accept — The main statement benchCovered_of_covered (chain cover ⇒ piecewise benchmark cover) is correct in direction and non-vacuous. bench computes the intended per-piece minimum over entered filter members; I checked its exact value on a 2-expert instance in Lean. All four minor issues were fixed by new named theorems (benchFilterRound_subset, card_benchFilterRound_le, benchCovered_iff_of_entry_ge, benchCovered_of_entry_eq) or by narrowing the wording ('as read here'). No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands