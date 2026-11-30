# P0137: lemma — Cost assembly for P0135's walk with (b′)-ends (part 2 of 2): over the covered and finest-bad records, Σ√|I| ≤ T/√B₀ + Σ_{1≤j<R} B_{j−1}·K_{j−1}/√B_j + K_{R−1}·√B_{R−1}, with K_j = #bad level-j epochs + #(b′)-records of thread ≤ j; COUNTED records shorter than the finest epoch number ≤ K_{R−1} (free bad records of length 1 are not bounded by it). Free bad rounds and the (b′)-records themselves are NOT in the sum (paid separately); abstract and combinatorial, no process, certificate or probability

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Cost assembly for P0135's walk with (b′)-ends (part 2 of 2): over the covered and finest-bad records, Σ√|I| ≤ T/√B₀ + Σ_{1≤j<R} B_{j−1}·K_{j−1}/√B_j + K_{R−1}·√B_{R−1}, with K_j = #bad level-j epochs + #(b′)-records of thread ≤ j; COUNTED records shorter than the finest epoch number ≤ K_{R−1} (free bad records of length 1 are not bounded by it). Free bad rounds and the (b′)-records themselves are NOT in the sum (paid separately); abstract and combinatorial, no process, certificate or probability
tags: walk, upper-bound, probes, boosting
depends: P0135, P0057, P0131

**Limitations first.**
- Purely combinatorial, on P0135's abstract walk (`Pool.P0135.theWalkB` under `Pool.P0135.HypB`). No concrete process
  is shown to satisfy `HypB` (P0131's mid-unit alignment is still unformalized).
- **Not in the sum.** The sum runs over the **counted** records (`Pool.P0135.counted`: covered records and the finest
  bad records of the grid). Two kinds of records are paid separately, as in P0131 §3(c)–(d):
  - the free bad records (one round each; their number is bounded by P0048-type counts, not here);
  - the (b′)-records (cost ≤ −M on the good event by P0131 §3(d), CLAIMED).
- A `√|I|` per record is the shape of the cover cost θ(|I|) ∝ √|I|. Additive per-record costs (k·R(η)) need a
  record count instead. P0135's per-level length bound and `card_shortB_finest` give one per scale, but that count is
  not assembled here.

**Proved** (`Pool/P0137/CostB.lean`).
- `Pool.P0137.chainB_stop_gt` and `Pool.P0137.chainB_stop_unique`: in a `ChainB`, stops strictly increase, so at most one
  record ends at any round.
- **`Pool.P0137.card_shortB_finest`**: the **counted** records (covered, or finest-bad on the grid; NOT the free bad
  records of length 1) shorter than `B (R-1)` number at most
  `nBadB T B t (R-1) + L.countP (bevLe (R-1))`.
  - Grid counted records have length `≥ B (R-1)`.
  - A short counted record is a free covered one. It ends at a finest boundary, i.e. at the end of its own finest
    epoch.
  - That epoch starts bad or contains a (b′)-end (P0135's `RecOKB.short`).
  - At most one record ends there.
- **`Pool.P0137.sum_sqrtB_le`**: for `L = theWalkB R T B t g`, `Σ_{counted x ∈ L} √(len x)` is at most
  `T/√(B 0) + Σ_{j ∈ [1, R)} B (j-1)·KB … L (j-1)/√(B j) + KB … L (R-1)·√(B (R-1))`, where
  `Pool.P0137.KB T B t L j = nBadB T B t j + L.countP (bevLe j)`.
  The proof follows P0057's `sum_sqrt_le`:
  - records of length `≥ B (R-1)` are charged by their scale, using P0135's per-level length bound;
  - shorter ones are charged `√(B (R-1))` each, by `card_shortB_finest`.

**How it is used (CLAIMED, P0131).** Each (b′)-record of thread `j*` raises `K_j` by one for every `j ≥ j*`. That adds
at most `Σ_{j ≥ j*} B_{j−1}/√B_j + √B_{R−1}` to the √-sum, i.e. `O(√(r·B_{j*}))` with ratio `r` (geometric). Times the
`√(ℓog/x)` of θ, this is the θ-part of P0127's bank `M_{j*}`. The bad-epoch part is P0057/P0086's.

**Tests** (`Pool/P0137/Tests.lean`).
- `sqrt_J` and `card_J`: both theorems instantiated on P0135's satisfiable instance `hyp_J`. These are
  **instantiations only** (non-vacuity of the hypotheses). On this instance the bound holds with a large margin
  (LHS ≈ 3.8, RHS ≈ 15.3), and it would hold without the last term.
- **Not shown:** no test shows that the last term `K_{R−1}·√B_{R−1}`, or any `K`-term, is necessary.
  - The last term is the only place where two kinds of epoch enter: bad finest epochs, and finest epochs containing
    a (b′)-end of thread `R−1`. These carry the short free covered records (`card_shortB_finest`).
  - But a walk instance where dropping it fails needs many such records relative to `T/√B₀`, and the walk is
    noncomputable. I did not build one.
  - So the statement is an upper bound with no tightness claim.
- Negative control `not_chain_same_stop`: two records sharing a stop are not a chain. This controls only the helper
  `chainB_stop_unique` on which the finest count rests.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: Tests.lean
Problem: The tests instantiate sum_sqrtB_le and card_shortB_finest on one instance (satisfiability), and the only negative control concerns the helper chainB_stop_unique. There is no control showing that the finest term K_{R−1}·√B_{R−1} (or the K-terms generally) cannot be dropped, e.g. an instance with many free covered short records where T/√B0 + middle sum alone fails. Not a defect of the statements; a test-quality suggestion.
Author (round 1): [concede] Right: no test shows that a K-term, in particular the finest term K_{R-1}*sqrt(B(R-1)), cannot be dropped. A walk instance where it is needed requires many short free covered records relative to T/sqrt(B0); the walk is noncomputable, and I did not build one. Narrowed the description instead. Tests.lean's docstring and PR.md's Tests section now say that sqrt_J and card_J are instantiations only (non-vacuity), that the instance satisfies the bound with a large margin and would satisfy it without the last term, and that the statement is an upper bound with no tightness claim. PR.md also explains where the last term comes from: bad finest epochs, and finest epochs containing a (b')-end of thread R-1, which carry the short free covered records counted by card_shortB_finest.
Reviewer A (round 1): resolved — Test-quality suggestion. Tests.lean's docstring now says explicitly that sqrt_J/card_J are instantiations only, that the bound holds with a large margin and would hold without the last term, and that there is no tightness claim. The statement itself is a valid upper bound, so a necessity test is not required.
Reviewer B (round 1): resolved — Conceded and narrowed. Tests.lean's docstring (checked) now says the tests are instantiations only, that the bound holds with a large margin and would hold without the last term, and that no test shows a K-term is necessary. No tightness is claimed, so nothing overclaims.
Reviewer C (round 1): resolved — Test-quality suggestion; the author narrowed the description: Tests.lean's docstring (checked) now says the tests are instantiations only, hold with a large margin, and that no test shows a K-term is necessary. No tightness is claimed, so nothing is overclaimed.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean
Problem: (From step 1.) The tests only show that the hypotheses are satisfiable on P0135's instance, where both bounds hold with large slack. The only negative control is for the helper chainB_stop_unique. No test shows that the K-terms (in particular the finest term K_{R−1}·√B_{R−1}) cannot be dropped. This is a test-quality suggestion; the PR describes its tests accurately.
Author (round 1): [concede] Same as B1. PR.md and Tests.lean now state explicitly that the tests are instantiations only, that no test shows a K-term is necessary, and that the negative control concerns only the helper chainB_stop_unique.
Reviewer A (round 1): resolved — Same as B1: the limitation is now disclosed in Tests.lean (checked) and, per the author, in PR.md.
Reviewer B (round 1): resolved — Same as B1: the scope of the tests is now stated accurately in Tests.lean (checked) and, per the author, in PR.md.
Reviewer C (round 1): resolved — Same as B1: the scope of the tests is now stated accurately in Tests.lean; the statements themselves were never in question.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0137.Tests.sqrt_J
Problem: The only instance of sum_sqrtB_le (hyp_J) satisfies the bound with a large margin (LHS ~ 3.83 vs RHS ~ 15.3 by hand), and it holds even without the last term K_{R-1}*sqrt(B(R-1)). So the test shows the hypotheses are satisfiable but does not exercise the short-record term that card_shortB_finest is introduced for. An instance with several short free covered records (or a remark that the test is only an instantiation) would document the role of the last term.
Author (round 1): [concede] Agreed. The test now carries the remark the reviewer suggests: it is an instantiation only, the bound holds with a large margin (LHS ~ 3.8 vs RHS ~ 15.3), and it holds without the last term. The role of the last term (bad finest epochs and finest epochs with a thread-(R-1) (b')-end, which carry the short free covered records) is documented in PR.md. No tightness is claimed.
Reviewer A (round 1): resolved — The suggested remark is present in the revised Tests.lean docstring (instantiation only, large margin, holds without the last term).
Reviewer B (round 1): resolved — The requested remark (instantiation only, large margin, holds without the last term) is in Tests.lean's docstring, which I checked. The statements are upper bounds with no tightness claim, so this suffices.
Reviewer C (round 1): resolved — The requested remark is in Tests.lean's docstring (checked): instantiation only, large margin, holds without the last term, no K-term shown necessary.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0137.Tests.sqrt_J
Problem: (From step 1.) The only instance satisfies the bound loosely (LHS ~ 3.83 vs RHS ~ 15.3) and would hold without the K_{R-1}*sqrt(B(R-1)) term, so the short-record term is not exercised. The PR.md calls the tests instantiations on a satisfiable instance, which is accurate; an extra instance or comment would document the role of the last term.
Author (round 1): [concede] Same as C1: the remark is added in both Tests.lean and PR.md, and no tightness is claimed.
Reviewer A (round 1): resolved — Same as C1.
Reviewer B (round 1): resolved — Same fix as C1.
Reviewer C (round 1): resolved — Same as C1.

### Issue C3 (reviewer C, severity minor)
Location: PR.md title, clause 'records shorter than the finest epoch number ≤ K_{R−1}'
Problem: card_shortB_finest bounds only the COUNTED (covered or finest-grid-bad) records shorter than B(R-1); free bad records of length 1 < B(R-1) are not bounded by K_{R-1}. Say 'counted records shorter than the finest epoch'.
Author (round 1): [fixed] Title now says 'COUNTED records shorter than the finest epoch number <= K_{R-1} (free bad records of length 1 are not bounded by it)'. The Proved section's card_shortB_finest item likewise says 'the counted records (covered, or finest-bad on the grid; NOT the free bad records of length 1)'. The Lean statement already filters by `counted`.
Reviewer A (round 1): resolved — The current title (in the harness header) now reads 'COUNTED records shorter than the finest epoch number ≤ K_{R−1} (free bad records of length 1 are not bounded by it)', which matches card_shortB_finest's filter by `counted`.
Reviewer B (round 1): resolved — The revised title (as shown in this round) says 'COUNTED records shorter than the finest epoch number ≤ K_{R−1} (free bad records of length 1 are not bounded by it)'. That matches card_shortB_finest, whose statement filters by `counted`.
Reviewer C (round 1): resolved — The title (as shown in the discussion header) now says 'COUNTED records shorter than the finest epoch number ≤ K_{R−1} (free bad records of length 1 are not bounded by it)', matching card_shortB_finest's filter by `counted`.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean proves exactly the stated combinatorial cost assembly (sum_sqrtB_le) and the finest count of short counted records (card_shortB_finest) for P0135's walk under HypB. All issues were test-quality or wording points, and the revision fixed or disclosed them: tests are described as instantiations only, and the title now restricts the short count to counted records. No evidence of a defect was filed.
- Reviewer B: accept — The Lean proves exactly the revised title's statements: the √-cost assembly over counted records with K_j = bad level-j epochs + (b′)-records of thread ≤ j, and the finest short count for counted records. All issues were minor test or wording points. They are fixed by disclosing that the tests are instantiations only, and by narrowing the title to counted records. No evidence of a defect was raised.
- Reviewer C: accept — The Lean (unchanged) correctly proves the stated combinatorial cost assembly for P0135's walk: sum_sqrtB_le over counted records with K_j = bad level-j epochs + (b')-records of thread <= j, and card_shortB_finest for counted short records. I re-derived both. All issues were minor test-coverage or wording points, resolved by the revised Tests.lean docstring (checked) and the corrected title. No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands