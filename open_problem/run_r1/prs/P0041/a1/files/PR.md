type: lemma
title: Chain covers imply Peng–Rubinstein's benchmark cover (Definition 4.2, benchmark computed recursively from pairwise interval losses)
tags: pool, covering, merge, infrastructure
depends: P0030

Follow-up asked for by the reviewers of P0030. P0030's `Covered` asks for an explicit chain of filter members. An
algorithm's Filter (PR23 Algorithm 7) instead computes Peng–Rubinstein's benchmark: on each piece of the partition of
`[E j, t)` by the entry epochs of filter members, the best filter member that has already entered. This PR defines
that benchmark the way an algorithm computes it, from interval losses between entry epochs, and proves that every
chain cover is a benchmark cover. So a Filter that removes benchmark-covered experts removes every chain-covered
expert, and the size bounds of P0030 apply to it. (The converse is false, as P0030's reviewers noted: the benchmark
may return to an older member. That direction is not needed.)

`Pool/P0041/Bench.lean` (same data as P0030: entry epochs `E`, cumulative losses `C`, current epoch `t`, filter `F`):
- `Pool.P0041.nextBP E t F a`: the first entry epoch of a filter member strictly between `a` and `t`, or `t`.
  Lemmas `nextBP_gt` (`a < t → a < nextBP a`), `nextBP_le` (`nextBP a ≤ t`), `nextBP_le_entry` (no member of `F`
  enters strictly between `a` and `nextBP a`).
- `Pool.P0041.bench E C t F a : WithTop ℝ`, by well-founded recursion on `t − a`: `0` if `a ≥ t`. Otherwise, the
  minimum over filter members with `E f ≤ a` of `Lint C f a (nextBP a)` (`⊤` if there are none), plus
  `bench (nextBP a)`. This is PR23's benchmark (Definition 4.2): minimum over entered filter members on each piece.
  `bench_of_ge`, `bench_of_lt` unfold it.
- `Pool.P0041.bench_le_pieceSum`: for every chain `ch` of members of `F` that is valid from epoch `a`
  (`Pool.P0030.ChainOK E t ch a`), `bench a ≤ Pool.P0030.pieceSum E C t ch a`.
- `Pool.P0041.BenchCovered E C t F θ j :⇔ bench (E j) ≤ Lint C j (E j) t + θ` (PR23's cover test, margin θ), and
  `Pool.P0041.benchCovered_of_covered`: `Pool.P0030.Covered E C t θ F j len → BenchCovered E C t F θ j`.
- Helpers: `chain_le_t`, `pieceSum_at_t`.

No extra hypotheses: the statements hold for arbitrary real cumulative losses. Validity of the chain is the only
condition.
