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
