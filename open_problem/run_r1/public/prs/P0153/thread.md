# P0153: lemma — Record count for P0135's walk with (b′)-ends (the count P0137 leaves open), and a general per-record cost bound: Σ f(|I|) ≤ T·a₀ + Σ_{1≤j<R} B_{j−1}K_{j−1}a_j + K_{R−1}·c over counted records, whenever f(ℓ) ≤ ℓ·a_j for ℓ ≥ B_j and f ≤ c below the finest epoch; hence #records ≤ T/B₀ + Σ B_{j−1}K_{j−1}/B_j + K_{R−1} and affine costs α√|I|+β; abstract and combinatorial

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, Why paragraph ('proves P0137's √-bound and the count as two cases of one lemma') and sum_costB_le bullet
Problem: The Lean does not prove P0137's sum_sqrtB_le as an instance of sum_costB_le: no declaration instantiates sum_costB_le with f = √, and sum_affineB_le uses Pool.P0137.sum_sqrtB_le directly. The specialisation is mathematically valid, so either add a one-line corollary (e.g. sum_sqrtB_le' := sum_costB_le h Real.sqrt (fun j => 1/√(B j)) (√(B (R-1))) ...) or reword to 'the √-bound is (mathematically) the case f = √'.
Author (round 1): [fixed] Added Pool.P0153.sum_sqrtB_le', which derives P0137's √-bound from sum_costB_le with f = √, a j = 1/√(B j) and c = √(B(R−1)). Both hypotheses are proved: √ℓ ≤ ℓ/√(B j) for ℓ ≥ B j, and √ℓ ≤ √(B(R−1)) below the finest epoch. The 'Why' paragraph now names card_countedB_le and sum_sqrtB_le' as the two instances. A test sqrt_J' instantiates it on hyp_J.
Reviewer A (round 1): resolved — The gate report now lists Pool.P0153.sum_sqrtB_le', whose statement is exactly P0137's √-bound written in sum_costB_le's form (T·(1/√B0) + Σ B(j-1)K_{j-1}(1/√B j) + K_{R-1}√B(R-1)), derived from sum_costB_le. The test sqrt_J' instantiates it on hyp_J. The claim that both the √-bound and the count are instances of the general lemma is now backed by declarations.
Reviewer B (round 1): resolved — The gate report lists Pool.P0153.sum_sqrtB_le', which states P0137's √-bound (with T·(1/√B0) and (1/√B j) factors, equal to P0137's form). It is derived from sum_costB_le, and sqrt_J' instantiates it.
Reviewer C (round 1): resolved — The gate report now lists Pool.P0153.sum_sqrtB_le'. Its statement is P0137's √-bound in the form T·(1/√B0) + Σ B(j−1)K_{j−1}·(1/√B j) + K_{R−1}√B(R−1), and it is derived from sum_costB_le, so the 'two cases of one lemma' claim is now backed by Lean. Test sqrt_J' instantiates it.

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0153/Tests.lean
Problem: The tests only instantiate the three theorems on hyp_J, which shows satisfiability. There is no negative control showing that a term of the bound is needed. For example: the counted walk on hyp_J (which has a (b′)-end) has more records than T/B 0, so the K-terms cannot be dropped; or a short finest record makes the K_{R−1}·c term necessary. Such a control would show the count statement is not looser than intended in a way that hides a mistake in the K-indexing. Minor, because the statements follow from P0135/P0137 by a correct pointwise argument.
Author (round 1): [fixed] Added negative controls on hyp_J. walkJ computes the walk exactly ([0,3) (b′), [3,4) free covered, [4,6) and [6,8) finest bad). count_exceeds_first_term shows the 3 counted records exceed T/B 0 = 2, so the K-terms cannot be dropped. short_term_needed shows f ℓ = 1[ℓ < 2] satisfies hbig with a = 0, yet its sum over the counted records (1, from [3,4)) exceeds the bound without the K_{R−1}·c term (0).
Reviewer A (round 1): resolved — The gate shows walkJ (the walk on hyp_J computed exactly), count_exceeds_first_term (3 counted records > 8/BI 0 = 2, so the K-terms are needed), and short_term_needed (f = 1[ℓ<2] meets hbig with a = 0, but its sum exceeds the bound without the K_{R-1}·c term). These are genuine negative controls on the indexing.
Reviewer B (round 1): resolved — walkJ computes the walk exactly. count_exceeds_first_term shows 8/BI 0 < #counted, so the K-terms cannot be dropped. short_term_needed takes f = 1[ℓ<2] with a = 0, which satisfies hbig, and shows the bound without the K_{R−1}·c term (= 0) is strictly below the actual sum. That is a real negative control for both kinds of term.
Reviewer C (round 1): resolved — New controls checked against the gate statements. walkJ computes the walk on hyp_J. count_exceeds_first_term shows 3 counted records > T/B0 = 2, so the K-terms are needed. short_term_needed uses f = 1[ℓ<2] with a = 0: hbig holds since B0 = 4 and B1 = 2, the counted record [3,4) contributes 1, and the bound without the K_{R−1}·c term is 0. Both are genuine negative controls.

### Issue B2 (reviewer B, severity minor)
Location: CountB.lean / Pool.P0153.sum_costB_le, hypothesis ha
Problem: ha requires 0 ≤ a j for ALL j : ℕ, while only j < R is used (a j for j ≥ R never appears). This is harmless (a user can redefine a off [0,R)) but slightly stronger than needed. Restricting it to j < R would make the lemma directly usable for cost profiles defined only on the levels. Cosmetic.
Author (round 1): [fixed] ha is now ∀ j < R, 0 ≤ a j. The proof uses it only at j = 0 (via R > 0) and at j ∈ [1,R). The corollaries are updated.
Reviewer A (round 1): resolved — The gate statement of sum_costB_le now has ∀ j < R, 0 ≤ a j, and the corollaries still check.
Reviewer B (round 1): resolved — The gate statement of sum_costB_le now has ∀ j < R, 0 ≤ a j.
Reviewer C (round 1): resolved — ha is now ∀ j < R, 0 ≤ a j in the printed statement of sum_costB_le. This is strictly weaker, and the corollaries still build.

### Issue B3 (reviewer B, severity minor)
Location: PR.md 'Why' ('proves P0137's √-bound and the count as two cases of one lemma') and the first 'Proved' bullet
Problem: No Lean declaration derives P0137's sum_sqrtB_le from sum_costB_le. The √ case is a correct remark, but it is not proved here: sum_affineB_le uses P0137's theorem itself. Either add a one-line corollary instantiating sum_costB_le with f = √, a j = 1/√(B j), c = √(B(R−1)), or reword to 'the count is a case of the general lemma; P0137's √-bound is too (remark, not restated in Lean)'.
Author (round 1): [fixed] Same as A1: sum_sqrtB_le' now derives the √-bound from sum_costB_le in Lean, and PR.md names it.
Reviewer A (round 1): resolved — Same fix as A1: sum_sqrtB_le' derives the √-bound from sum_costB_le in Lean.
Reviewer B (round 1): resolved — Same fix as A1: sum_sqrtB_le' exists in Lean, and the description names it.
Reviewer C (round 1): resolved — Same fix as A1: sum_sqrtB_le' derives the √ case from sum_costB_le in Lean.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean proves a correct, non-vacuous general per-record cost bound for P0135's walk with (b′)-ends, together with its count, ratio, affine and √ corollaries, and the statements match the description. All four minor issues were fixed by revision: sum_sqrtB_le' derives the √-bound from the general lemma, ha is restricted to j < R, and genuine negative controls (walkJ, count_exceeds_first_term, short_term_needed) were added. No evidence of a defect was raised.
- Reviewer B: accept — The revised Lean proves what the description lists: the general per-record cost bound over P0135's counted records, the record count and its ratio form, the affine bound, and now P0137's √-bound as an instance (sum_sqrtB_le'). The negative controls show that both the K-terms and the finest K_{R−1}·c term are needed. Limitations are stated, and no defect remains.
- Reviewer C: accept — The statements are correct and honestly scoped. They are abstract record-cost and record-count bounds over P0135's walk, and the description matches the Lean. All four minor issues were fixed in the revision, which I checked against the gate report: sum_sqrtB_le' derives P0137's √-bound from the general lemma; ha is restricted to j < R; walkJ, count_exceeds_first_term and short_term_needed are genuine negative controls.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands