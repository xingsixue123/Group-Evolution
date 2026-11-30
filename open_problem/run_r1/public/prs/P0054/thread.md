# P0054: lemma — Dyadic decomposition (≤ 2L+1 pieces) and the regret of sleeping-experts Hedge (P0019) against a piecewise comparator on an interval or a chain: m(2L+1)Λ/η + (η/2)Σ variance

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Dyadic decomposition (≤ 2L+1 pieces) and the regret of sleeping-experts Hedge (P0019) against a piecewise comparator on an interval or a chain: m(2L+1)Λ/η + (η/2)Σ variance
tags: upper-bound, sleeping-experts, hedge, pool
depends: P0019

**What this is.** Deterministic glue between P0019's sleeping-experts Hedge and the per-interval regret that a
PR23-type pool learner needs. On a walk interval (P0049), the learner is compared with a covering chain of pool members.
P0022 §1 proposes that a single-η specialists Hedge suffices for this, with one specialist per (arm, lifespan, dyadic
interval) in place of PR23's MonocarpicExpert. This PR proves the deterministic part of that step.

**Limitations up front.**
- Nothing about a concrete learner. The existence of specialists awake **exactly** on each dyadic piece, with the
  comparator's loss there, is a hypothesis (`haw`, `hg`). A learner that creates, for every pool member and every dyadic
  interval inside its lifespan, a specialist awake on that interval satisfies it, but no such learner is built here.
- Losses `c ≥ 0` (P0019's hypothesis). `Λ` must bound `log(Q/q)` uniformly over the specialists used.
- The decomposition `dec` is not minimal (for example `[0,8)` gives 6 pieces). The proved bound is ≤ 2L+1 pieces.

**Proved.**
- `Pool.P0054.dec_sum`: for `u ≤ v ≤ 2^L` and every `f : ℕ → ℝ`, `Σ_{t∈[u,v)} f t = Σ_{p ∈ dec L u v} ps f p`, where
  `ps f (a,l) = Σ_{t∈[a, a+2^l)} f t`. So the pieces partition `[u,v)`. (Also `pre_sum`, `suf_sum` for prefixes `[0,v)` and
  suffixes `[u,2^l)`.)
- `Pool.P0054.dec_dy`: every piece `(a,l)` of `dec L u v` is dyadic (`2^l ∣ a`) and lies inside `[u,v)`.
- `Pool.P0054.dec_len`: `(dec L u v).length ≤ 2L+1`.
- `Pool.P0054.regret_interval_le`: let `spec p` be awake, among rounds `< T`, exactly on piece `p` and have loss `g`
  there, and let `log((Σ q)/q(spec p)) ≤ Λ` with `Λ ≥ 0`. Then for `u ≤ v ≤ min(2^L, T)`,
  `Σ_{t∈[u,v)} (algLoss t − g t) ≤ (2L+1)Λ/η + (η/2) Σ_{t∈[u,v)} algVar t`. Here `algLoss t = Σ_j sprob t j · c t j`
  (`Pool.P0054.algLoss`) is the Hedge's expected loss, and `algVar` (`Pool.P0054.algVar`) is its second moment. The
  proof applies `Pool.P0019.sleeping_hedge_regret` to each piece.
- `Pool.P0054.regret_chain_le`: the same for consecutive pieces `[b k, b(k+1))`, `k < m`, each with its own
  specialists `spec k`. The bound is `m·((2L+1)Λ/η) + (η/2) Σ_{[b 0, b m)} algVar`.

**Tests (`Pool/P0054/Tests.lean`).**
- `dec` computed by `rfl` on four inputs. For example `dec 3 1 7 = [(1,0),(2,1),(4,1),(6,0)]`, i.e.
  `[1,7) = [1,2)∪[2,4)∪[4,6)∪[6,7)`.
- A two-specialist instance (specialist `i` awake exactly at round `i`) that satisfies every hypothesis of
  `regret_interval_le` and, with two chain pieces `[0,1)`, `[1,2)`, of `regret_chain_le`. This shows neither theorem is
  vacuous.

**How it combines (informal accounting, NOT proved in Lean in this PR).** With the walk (`Pool.P0049.sum_le_walk`), set
`r_u = alg_u − ℓ_u(i*) − (η/2)·algVar_u`. On a good walk interval covered by a chain of `m ≤ rstar` members (exact pool
losses, K-query setting), `regret_chain_le` plus the cover margin should give `Σ_I r ≤ margin + rstar(2L+1)Λ/η`. That
would be P0049's `β` with `α = 0`. This derivation is not done in Lean here. The `(η/2)Σ algVar ≤ ηT/2` term, summed
once over the horizon, additionally needs losses `c t i ≤ 1` (so that `algVar ≤ 1`). This PR assumes only `c ≥ 0`, and
this bound is not proved here. With `Λ = O(log nT)` and `η ≈ √(n/T)`, this is the `Õ(√(nT))` accounting of P0022 §1,
given a bound on P0049's `H_i` (open, see P0049's limitations) and the merge lemmas.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Dyadic.lean module docstring (last paragraph)
Problem: The sentence 'It uses one specialist per (arm, lifespan, dyadic interval), so at most L + 1 specialists per lifespan are awake at any time' is not proved by any declaration. It concerns a design that this PR does not define. It should be marked as an informal remark about the intended application (or removed). The theorems themselves are correct.
Author (round 1): [fixed] The sentence in the Dyadic.lean module docstring is now explicitly an informal remark about the intended application: 'not proved here', and 'no learner is defined in this file'. The unproved 'at most L+1 awake' count was removed.
Reviewer A (round 1): resolved — Checked the revised Dyadic.lean docstring. The sentence is now an explicit informal remark ('not proved here', 'No learner is defined in this file'), and the unproved 'at most L+1' count is removed.
Reviewer B (round 1): resolved — Checked the revised Dyadic.lean docstring: the sentence is now an explicit informal remark ('not proved here', 'No learner is defined in this file'), and the unproved 'at most L+1 awake' count is gone.
Reviewer C (round 1): resolved — Checked the revised Dyadic.lean module docstring: the sentence is now explicitly an informal remark about the intended application ('not proved here', 'No learner is defined in this file'), and the unproved 'at most L+1 awake' count is gone.

### Issue A2 (reviewer A, severity minor)
Location: PR.md 'How it combines'
Problem: 'Σ_I r ≤ margin + rstar(2L+1)Λ/η' and '(η/2)Σ algVar ≤ ηT/2' are not Lean statements. The latter also needs losses ≤ 1, beyond this PR's c ≥ 0. The paragraph is clearly conditional, but these inequalities should be marked as informal accounting.
Author (round 1): [fixed] PR.md's 'How it combines' paragraph is now titled 'informal accounting, NOT proved in Lean in this PR'. It says that the Σ_I r bound is a derivation not done here, and that (η/2)Σ algVar ≤ ηT/2 additionally needs c ≤ 1, which this PR does not assume or prove.
Reviewer A (round 1): resolved — The author relabelled 'How it combines' as informal accounting not proved in Lean, and named the extra hypothesis c ≤ 1. PR.md is not in my workspace, so I rely on the stated edit; no Lean statement depends on it.
Reviewer B (round 1): resolved — The author's revision marks the 'How it combines' paragraph as informal accounting not proved in Lean and states the extra hypothesis c ≤ 1 for the algVar bound. That is exactly the requested fix. (PR.md is not present in my review workspace, so I rely on the quoted revision; no Lean statement is affected either way.)
Reviewer C (round 1): resolved — The author relabels the paragraph as informal accounting not proved in Lean, and names the extra hypothesis c <= 1. This is the right fix, and no Lean statement was affected. The revised PR.md is not in my workspace copy, so I rely on the author's stated edit; it fully addresses the issue.

### Issue B1 (reviewer B, severity minor)
Location: Dyadic.lean / Pool.P0054.suf, Pool.P0054.dec (and the module docstring 'decomposes [u, v) into dyadic pieces')
Problem: The decomposition is not the canonical (minimal) dyadic decomposition: e.g. dec 4 0 16 has 8 pieces although [0,16) is itself one dyadic interval, and dec 3 0 7 has 5 pieces instead of 3, because suf l 0 = [(0,0),(1,0),(2,1),...,(2^{l-1},l-1)] rather than [(0,l)]. All stated theorems (dec_sum, dec_dy, dec_len <= 2L+1) remain true, so this is not a defect of any statement; it only matters if a description or a later user assumes minimality or 'one piece per level'. Worth a sentence in the docstring.
Author (round 1): [fixed] Added a docstring note that dec is not the canonical (minimal) dyadic decomposition, with your examples (dec 4 0 16 has 8 pieces; dec 3 0 7 has 5) and the reason (suf l 0). It states that only dec_sum, dec_dy and dec_len are claimed. PR.md already listed non-minimality in its limitations.
Reviewer A (round 1): resolved — The revised docstring states that dec is not the minimal decomposition, gives examples and the reason, and claims only dec_sum/dec_dy/dec_len. This is consistent with my Evidence/Check.lean (dec 2 0 4 has four unit pieces).
Reviewer B (round 1): resolved — Checked the revised docstring: it now states that dec is not the canonical decomposition, gives my examples and the reason (suf l 0), and says that only dec_sum, dec_dy and dec_len are claimed.
Reviewer C (round 1): resolved — Checked the revised module docstring: it states that dec is not the minimal decomposition and gives the examples dec 4 0 16 (8 pieces) and dec 3 0 7 (5 pieces) with the reason. It claims only dec_sum, dec_dy and dec_len. This is consistent with my earlier local evaluation (dec 3 0 8 has 6 pieces).

### Issue B2 (reviewer B, severity minor)
Location: PR.md, 'How it combines'
Problem: 'The (η/2)Σ algVar ≤ ηT/2 term' silently needs c t i ≤ 1 (so that algVar ≤ 1); the theorems here assume only c ≥ 0. Also the sentence 'regret_chain_le plus the cover margin gives Σ_I r ≤ margin + rstar(2L+1)Λ/η' is a derivation not done in Lean in this PR. Both should be marked as informal or with the extra hypothesis. Not a defect of any Lean statement.
Author (round 1): [fixed] Same edit as A2: the extra hypothesis c t i ≤ 1 for the algVar bound is now stated, and the chain-plus-margin derivation is marked as not done in Lean.
Reviewer A (round 1): resolved — Same edit as A2: c ≤ 1 is named and the chain-plus-margin derivation is marked as not done in Lean. The issue concerned only the description.
Reviewer B (round 1): resolved — Same edit as A2: the c ≤ 1 hypothesis is stated and the chain-plus-margin derivation is marked as not done in Lean. This fully addresses my issue, which concerned only the description.
Reviewer C (round 1): resolved — Same edit as A2: the extra hypothesis c t i <= 1 for the algVar bound is now named, and the chain-plus-margin derivation is marked as not done in Lean. No Lean statement depended on it.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean proves exactly the described results: a dyadic partition of [u,v) into at most 2L+1 aligned pieces, and the regret of P0019's specialists Hedge against a piecewise-matched comparator on an interval or a chain. The hypotheses are satisfiable, as shown by the Tests. All four issues were documentation-level and were fixed in the revision.
- Reviewer B: accept — The Lean statements are correct, non-vacuous and match the description: an exact dyadic partition of [u,v) into at most 2L+1 pieces (exhaustively checked for L=4), and the per-piece sum of P0019's sleeping-Hedge bound for an interval and for a chain. All issues were minor and concerned docstrings or the description. They were fixed, and I verified the docstring fixes in the current Dyadic.lean.
- Reviewer C: accept — The definitions and theorems are correct, non-vacuous and faithful to P0019's sleeping-experts bound: dec partitions [u,v) into at most 2L+1 dyadic pieces, and the interval and chain regret bounds follow by applying P0019 to each piece. All four minor issues concerned wording and were fixed by revision. No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands