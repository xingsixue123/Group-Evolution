type: lemma
title: Scaling invariance of P0030 covers and of P0065's threaded pool process: scaling the cover data and the margin by the same σ > 0 changes no cover, merge or pool (Covered E (σC) t (σθ) = Covered E C t θ; tpools likewise), with a negative control that scaling the data alone does change covers
tags: pool, machine, one-free-query, upper-bound
depends: P0030, P0042, P0052, P0065

**Limitations up front.** Deterministic algebra only. No probability, no machine.

## What is proved (`Pool/P0125/Homog.lean`)
- `Pool.P0125.sc σ C := fun x u => σ * C x u`. The interval loss and the chain sum scale linearly:
  `Pool.P0125.Lint_sc`, `Pool.P0125.pieceSum_sc`.
- **`Pool.P0125.covered_sc`**: for `σ > 0`,
  `Covered E (sc σ C) t (σ * θ) F j len ↔ Covered E C t θ F j len`.
- `Pool.P0125.filterRound_sc`, `Pool.P0125.mstep_sc`, `Pool.P0125.iter_sc`, `Pool.P0125.mergeOne_sc` and
  `Pool.P0125.mergeUpTo_sc` lift `covered_sc` through P0030's filter round, P0042's iterated merge step and P0052's
  merges.
- **`Pool.P0125.tpools_sc`**: P0065's threaded pools for data `(sc σ C, σθ)` equal those for `(C, θ)`.

## Tests (`Pool/P0125/Tests.lean`)
- `covered_C2`: a concrete cover, in which copy `1` is covered by copy `0`, margin `1`, over one unit.
- **Negative control `not_covered_sc2`:** doubling the data but not the margin destroys that cover.
- Doubling both keeps it, by `covered_sc`.

## Why it matters
P0095's one-free-observation process merges on importance-weighted estimates `s · (observed bits)`. A finite-state
machine such as P0104 stores bit counts. By `tpools_sc`, the FO process with margin `θ` is the process on the raw
observed bits with margin `θ/s`. This is the identification needed to run the FO process inside P0104's
machine, a planned follow-up (CLAIMED, not done here).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
