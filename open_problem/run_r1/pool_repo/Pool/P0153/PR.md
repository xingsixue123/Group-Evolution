type: lemma
title: Record count for P0135's walk with (b′)-ends (the count P0137 leaves open), and a general per-record cost bound: Σ f(|I|) ≤ T·a₀ + Σ_{1≤j<R} B_{j−1}K_{j−1}a_j + K_{R−1}·c over counted records, whenever f(ℓ) ≤ ℓ·a_j for ℓ ≥ B_j and f ≤ c below the finest epoch; hence #records ≤ T/B₀ + Σ B_{j−1}K_{j−1}/B_j + K_{R−1} and affine costs α√|I|+β; abstract and combinatorial
tags: walk, upper-bound, boosting
depends: P0135, P0137

**Limitations first.**
- Abstract and combinatorial, on P0135's walk (`Pool.P0135.theWalkB` under `Pool.P0135.HypB`).
  - No concrete process is shown to satisfy `HypB`; P0131's mid-unit alignment is still unformalized.
  - No certificate or probability is included.
- As in P0137, the sums run over the **counted** records (`Pool.P0135.counted`: covered records and the finest bad
  records of the grid). Free bad records and (b′)-records are not counted.
- The tests show satisfiability, and that two terms of the bounds are needed (negative controls). They do not show
  that the bounds are tight.

**Why.** P0137 bounds Σ√|I| over the counted records, which is the cover-margin part θ(|I|) ∝ √|I| of the record
costs. Its PR states that additive per-record costs (the learner's k·R(η) per record, P0131 §3(c); in P0148's
certificates the terms m(α+Γ+W) + W + Ψ) need a record count instead, "not assembled here". This PR assembles that
count. The count and P0137's √-bound are both proved here as instances of one lemma (`card_countedB_le` and
`sum_sqrtB_le'`).

**Proved** (`Pool/P0153/CountB.lean`). Throughout, `K_j = Pool.P0137.KB T B t L j` = #bad level-j epochs +
#(b′)-records of thread ≤ j.
- `Pool.P0153.sum_costB_le`: general per-record cost bound. Take any `f : ℕ → ℝ`, `a : ℕ → ℝ` with `a j ≥ 0` for `j < R`, and
  `c ≥ 0`, such that `f ℓ ≤ ℓ·a j` whenever `j < R` and `B j ≤ ℓ`, and `f ℓ ≤ c` whenever `ℓ < B (R-1)`. Then
  `Σ_{counted x} f(len x) ≤ T·a 0 + Σ_{j ∈ [1,R)} B(j-1)·K_{j-1}·a j + K_{R-1}·c`.
  - The proof is P0137's, with `√` replaced by `f`. A record of length ≥ B 0 is charged to `a 0`. A record with
    `B j0 ≤ len < B(j0-1)` is charged to scale `j0`, using P0135's per-level length bound. A record shorter than
    `B(R-1)` is charged `c`, using `Pool.P0137.card_shortB_finest`.
- `Pool.P0153.sum_sqrtB_le'`: P0137's √-bound re-derived from `sum_costB_le` with `f = √`, `a j = 1/√(B j)`,
  `c = √(B(R-1))`.
- `Pool.P0153.card_countedB_le`: the number of counted records is at most
  `T/B 0 + Σ_{j ∈ [1,R)} B(j-1)·K_{j-1}/B j + K_{R-1}` (the case `f = 1`, `a j = 1/B j`, `c = 1`).
- `Pool.P0153.card_countedB_le_ratio`: if `B(j-1) ≤ r·B j` for 1 ≤ j < R, the count is at most
  `T/B 0 + r·Σ_{j ∈ [1,R)} K_{j-1} + K_{R-1}`.
- `Pool.P0153.sum_affineB_le`: for `α, β ≥ 0`, `Σ (α√len + β) ≤ α·(P0137's √-bound) + β·(the count)`.

**How it is used (CLAIMED).** In P0131's bookkeeping, a covered record of length ℓ costs θ(ℓ) + k·R(η) ≈
α√ℓ + β. `sum_affineB_le` therefore bounds the main walk's covered-record total by α·(√-sum) + β·(count).
- With geometric epochs (ratio r), the count is T/B₀ + r·Σ_j K_j + K_{R−1}. That is P0131 §2's (#records)·k/η-type
  term.
- Each (b′)-record of thread j* adds 1 to every K_j with j ≥ j*, so it adds at most r·(R − j*) + 1 records to the
  count. This is the "(rD+1)·k·R(η)" part of the bank M_{j*}.

**Tests** (`Pool/P0153/Tests.lean`).
- `card_J`, `card_ratio_J` (r = 2), `affine_J` and `sqrt_J'` instantiate the corollaries on P0135's satisfiable instance
  `hyp_J`.
- `walkJ` computes the walk on `hyp_J`: `[0,3)` is a (b′)-record, `[3,4)` a free covered record, and `[4,6)`, `[6,8)`
  are finest bad records.
- Negative controls:
  - `count_exceeds_first_term`: 3 records are counted, more than `T/B 0 = 2`, so the K-terms of the count cannot be
    dropped;
  - `short_term_needed`: the cost `f ℓ = 1[ℓ < 2]` satisfies `hbig` with `a = 0`, yet its sum (1) exceeds the bound
    without the `K_{R−1}·c` term (0).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
