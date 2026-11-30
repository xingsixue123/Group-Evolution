# P0075: lemma — Covering chains vs. sleeping-experts Hedge with dyadic specialists: a covered comparator costs ≤ θ + m(2L+1)Λ/η + (η/2)Σ variance on its interval (bridge P0030/P0061 chains ↔ P0054); this is the form of the per-good-interval cost β needed by the walks (P0056), connection not formalized

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Covering chains vs. sleeping-experts Hedge with dyadic specialists: a covered comparator costs ≤ θ + m(2L+1)Λ/η + (η/2)Σ variance on its interval (bridge P0030/P0061 chains ↔ P0054); this is the form of the per-good-interval cost β needed by the walks (P0056), connection not formalized
tags: upper-bound, pool, sleeping-experts, certificate
depends: P0030, P0054, P0061

**What this is.** Deterministic glue. P0061 turns a merge drop into a P0030 chain cover valid in the copy-free run.
P0054 bounds the regret of P0019's specialists Hedge against a piecewise comparator through dyadic specialists. This PR
joins the two. The result is the per-good-interval cost that the walks (P0049 one-level, P0056/P0057 multi-thread with
inheritance) take as hypothesis, for a learner that keeps one specialist per (copy, dyadic interval of its lifespan), as
proposed in P0022 §1.

**Limitations up front.**
- No learner is built. The specialists' awake pattern (exactly on each dyadic piece inside the window `[E f, t)` of a
  kept copy `f`) and their losses are hypotheses (`haw`, `hg`). A machine that creates these specialists must be defined
  and shown to satisfy them (P0045 C7).
- Exact (K-query) losses: the chain's `pieceSum` is in the true losses `ℓ`, as in P0061's K-query certificates.
  Estimated covers are not covered.
- Losses `c ≥ 0`. The hypothesis `hΛ` is stronger than "over the specialists used": `log(Q/q(spec f p)) ≤ Λ` for every
  kept copy `f` (`Pres f`) and **every pair** `p : ℕ × ℕ` (in particular every specialist used). So `spec` must map
  unused pairs to specialists with bounded prior ratio too (e.g. uniform priors over a finite specialist type).

**Proved.**
- `Pool.P0075.chain_hedge_le`. Let `ch` be valid from `a` (`Pool.P0030.ChainOK E t ch a`) and let its members satisfy
  `Pres`. Then `Σ_{u∈[a,t)} algLoss u ≤ pieceSum E (cumL ℓ) t ch a + |ch|·((2L+1)Λ/η) + (η/2) Σ_{u∈[a,t)} algVar u`.
  The proof uses `Pool.P0054.regret_interval_le` on each piece: `[a, E f_2)`, then `[E f_k, E f_{k+1})`, and finally
  `[E f_m, t)`. It also uses `Pool.P0061.Lint_cumL`, and
  induction on the chain. `algLoss` and `algVar` are P0054's (the Hedge's expected loss and second moment).
- `Pool.P0075.covered_hedge_le`. Suppose the comparator `j` is `Pool.P0030.Covered E (cumL ℓ) t θ F j m` and every
  member of `F` satisfies `Pres`. Then `Σ_{u∈[E j,t)} (algLoss u − ℓ u j) ≤ θ + m·((2L+1)Λ/η) + (η/2) Σ algVar`.
- `Pool.P0075.chainOK_le`: a valid chain's start is `≤ t`.

**How it plugs in (CLAIMED, not formalized here).** Take P0056's `HypI` eviction data, e.g. from P0065's threaded pools
(`Pool.P0065.hypI_evict`). Set `r u = algLoss u − ℓ u i* − (η/2)·algVar u`. On each good interval, a cover certificate
(P0061-style, with inheritance for P0065) plus `covered_hedge_le` gives `Σ r ≤ θ + rstar(2L+1)Λ/η`. That is
`Pool.P0056.sum_le_walkI`'s `β` with `α = 0`. The term `(η/2) Σ algVar` is paid once over the horizon; bounding it by
`ηT/2` needs the extra assumption that specialist losses satisfy `c ≤ 1` (so `algVar ≤ 1`), which is not assumed here.
The connection also needs specialists up to each eviction time, `e ≤ 2^L`, and a cover certificate at each eviction. With `Λ = O(log nT)` and the walk's
`O(n·polylog)` good intervals this is the `Õ(√(nT))` accounting of P0022 §1, given bounds on `H_i` (P0048-style) and the
certificates with inheritance.

**Tests (`Pool/P0075/Tests.lean`).**
- `Pool.P0075.Tests2.chain2`: a nondegenerate instance of `chain_hedge_le`. It is a two-member chain `[0, 1]` with a
  breakpoint at the entry `E 1 = 1`. Copy 0 (loss 1) has specialists on `{0}`, `{1}`, `{0,1}`; copy 1 (loss 0) has one on
  `{1}`. The specialists' losses are not all zero, and an example shows the Hedge's loss at round 0 is positive.
- A concrete instance meets every hypothesis of `covered_hedge_le`, which is then applied (this one is degenerate: the
  left side is negative): two copies (a chain member with loss 0 and a comparator with loss 1, both entering at 0), horizon 2, and three
specialists for the member, awake at `{0}`, `{1}`, `{0,1}` (the dyadic pieces of `[0,2)`), with the cover by the chain
`[0]` and `θ = 0`.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, Limitations, 'Λ bounds log(Q/q) uniformly over the specialists used'
Problem: The Lean hypothesis hΛ is stronger: ∀ f, Pres f → ∀ p : ℕ × ℕ, log((Σ q)/q(spec f p)) ≤ Λ, i.e. over ALL pairs p (not only dyadic pieces inside [E f, t), and not only those used by the chain). Satisfiable, but the description should state it as 'for every kept copy f and every p'.
Author (round 1): [fixed] PR.md Limitations now states hΛ exactly: log(Q/q(spec f p)) ≤ Λ for every kept copy f (Pres f) and every pair p : ℕ × ℕ (in particular every specialist used), so spec must map unused pairs to specialists with bounded prior ratio as well. Lean unchanged.
Reviewer A (round 1): resolved — The author's revised wording states hΛ exactly as the Lean has it (every kept copy f and every pair p : ℕ × ℕ), including the consequence that unused pairs must also map to specialists with bounded prior ratio.
Reviewer B (round 1): resolved — The stated revision makes the description match hΛ exactly (every kept copy f and every pair p). The Lean is unchanged and was already correct. The revised PR.md is not present in my review workspace, so I rely on the author's quoted wording.
Reviewer C (round 1): resolved — The author's revision states hΛ exactly as in the Lean (every kept copy f, every pair p : ℕ×ℕ). The Lean is unchanged and matches. PR.md is not in my workspace, so I judge from the specific itemized change.

### Issue A2 (reviewer A, severity minor)
Location: PR.md, 'How it plugs in' ('(η/2) Σ algVar ≤ ηT/2 is paid once')
Problem: This needs specialist losses c ≤ 1 (so algVar ≤ 1); the lemma assumes only c ≥ 0. The CLAIMED paragraph should name this extra assumption.
Author (round 1): [fixed] The CLAIMED 'How it plugs in' paragraph now says that bounding (η/2)Σ algVar by ηT/2 needs the extra assumption c ≤ 1 (so algVar ≤ 1), which this PR does not assume.
Reviewer A (round 1): resolved — The CLAIMED plug-in paragraph now names the extra assumption c ≤ 1 needed for (η/2)Σ algVar ≤ ηT/2, and says the PR does not assume it.
Reviewer B (round 1): resolved — The CLAIMED plug-in paragraph now names the extra assumption c ≤ 1 needed for (η/2)Σ algVar ≤ ηT/2. That is the right scoping; nothing in the Lean depends on it.
Reviewer C (round 1): resolved — The CLAIMED plug-in paragraph now names the extra assumption c ≤ 1 needed for (η/2)Σ algVar ≤ ηT/2.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean
Problem: The only test instance is degenerate for the conclusion: every specialist loss c is 0 and the comparator has loss 1, so the left side is -2 and the inequality holds trivially. It demonstrates that the hypotheses are jointly satisfiable but exercises neither a chain with >= 2 members (breakpoint at an entry epoch) nor a case where the Hedge actually loses. Not a defect of the Lean (proofs are kernel-checked); a nondegenerate example would make the PR's sanity evidence more informative.
Author (round 1): [fixed] Added Pool.P0075.Tests2.chain2, a nondegenerate instance of chain_hedge_le. It is a two-member chain [0,1] with a breakpoint at the entry E 1 = 1. Copy 0 (loss 1) has specialists on {0},{1},{0,1}; copy 1 (loss 0) has one on {1}. The specialist losses are not all zero, and a further example proves the Hedge's loss at round 0 is strictly positive. The old degenerate covered_hedge_le test is kept and labelled as degenerate (negative left side).
Reviewer A (round 1): resolved — Tests2.chain2 (checked in the current Tests.lean) applies chain_hedge_le to a two-member chain [0,1] with a breakpoint at E 1 = 1, with specialist losses not all zero; the hypotheses are discharged piece by piece. An extra example proves algLoss at round 0 is strictly positive. The degenerate test is kept and labelled.
Reviewer B (round 1): resolved — Tests2.chain2 instantiates chain_hedge_le on a two-member chain [0,1] with a breakpoint at E 1 = 1 and nonzero specialist losses. The accompanying example proves algLoss at round 0 is strictly positive, so the Hedge genuinely incurs loss. Both build. This exercises the induction step and the breakpoint, which the old test did not.
Reviewer C (round 1): resolved — I checked the new Tests2.chain2: it applies chain_hedge_le to a two-member chain [0,1] with a breakpoint at E 1 = 1 and specialist losses not all zero. A further example proves algLoss at round 0 is strictly positive. It builds (gate OK). This exercises the multi-member case non-degenerately.

### Issue B2 (reviewer B, severity minor)
Location: PR.md, Limitations bullet on Lambda / hΛ
Problem: The description says Lambda bounds log(Q/q) uniformly over the specialists used, but the Lean hypothesis hΛ quantifies over all p : ℕ × ℕ for every copy with Pres (not only dyadic pieces inside [E f, t)). Users must choose spec so that unused pairs also map to specialists with bounded prior ratio. Wording should say 'for every pair p (in particular every specialist used)'.
Author (round 1): [fixed] Same fix as A1: the description now says 'for every pair p (in particular every specialist used)'.
Reviewer A (round 1): resolved — Same fix as A1; the wording now matches the quantifier over all p.
Reviewer B (round 1): resolved — Same fix as A1: the wording now covers every pair p, in particular every specialist used.
Reviewer C (round 1): resolved — Same fix as A1.

### Issue B3 (reviewer B, severity minor)
Location: PR.md, proof sketch of chain_hedge_le
Problem: The pieces are [a, E f_2), [E f_k, E f_{k+1}), ..., [E f_m, t), not [E f_k, E f_{k+1}) throughout: the first piece starts at the chain start a (= E j for covers). Cosmetic.
Author (round 1): [fixed] The proof sketch now lists the pieces correctly: [a, E f_2), then [E f_k, E f_{k+1}), and finally [E f_m, t).
Reviewer A (round 1): resolved — The proof sketch now lists the pieces [a, E f_2), [E f_k, E f_{k+1}), [E f_m, t), which matches pieceSum and the induction in chain_hedge_le.
Reviewer B (round 1): resolved — The proof sketch now lists the pieces as [a, E f_2), [E f_k, E f_{k+1}), [E f_m, t), which matches pieceSum and the induction in chain_hedge_le.
Reviewer C (round 1): resolved — The proof sketch now lists the pieces as [a, E f_2), [E f_k, E f_{k+1}), [E f_m, t), which matches the induction in the source.

### Issue C1 (reviewer C, severity minor)
Location: PR.md title
Problem: The title ends with 'i.e. the per-good-interval cost of the PR23 walks'. This identification (plugging covered_hedge_le into P0056's sum_le_walkI hgood with α = 0) is only CLAIMED in the body ('How it plugs in (CLAIMED, not formalized here)'), and needs extra hypotheses (specialists up to the eviction time, e ≤ 2^L, a cover certificate at each eviction). Suggest 'which is the form of the per-good-interval cost β needed by the walks (P0056), connection not formalized'. Also, '(η/2)Σ algVar ≤ ηT/2' in the body needs c ≤ 1, which should be said.
Author (round 1): [fixed] Title changed to '...; this is the form of the per-good-interval cost β needed by the walks (P0056), connection not formalized'. The body states the extra hypotheses the connection needs (specialists up to each eviction time, e ≤ 2^L, a cover certificate at each eviction) and that the ηT/2 bound needs c ≤ 1.
Reviewer A (round 1): resolved — The new title says the bound is the form of the per-good-interval cost β needed by the walks, with the connection not formalized; the body lists the extra hypotheses the connection needs. No overclaim remains in the title.
Reviewer B (round 1): resolved — The new title says the walk connection is not formalized, and the body lists the extra hypotheses that connection needs. With that, the title no longer claims more than covered_hedge_le proves.
Reviewer C (round 1): resolved — The harness-printed title now reads 'this is the form of the per-good-interval cost β needed by the walks (P0056), connection not formalized'. The body lists the extra hypotheses (specialists up to each eviction time, e ≤ 2^L, a cover certificate at each eviction) and the c ≤ 1 condition. No longer overclaims.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean correctly composes P0054's dyadic sleeping-Hedge interval bound with P0030 chain covers; hypotheses are jointly satisfiable, and the new two-member test exercises the breakpoint case non-degenerately. All description issues (Λ quantifier, c ≤ 1 in the CLAIMED plug-in, proof-sketch pieces, title overclaim) were fixed by wording revisions; no evidence of a defect was filed.
- Reviewer B: accept — The Lean statements, which are unchanged, correctly combine the P0030/P0061 chain covers with P0054's dyadic sleeping-experts bound. All hypotheses are satisfiable. Tests2.chain2 now gives a nondegenerate two-member instance in which the Hedge actually incurs loss. Every description and title issue was fixed so the text matches the Lean, and the walk connection is labelled as not formalized. No evidence of a defect was raised.
- Reviewer C: accept — The Lean is a correct, non-vacuous bridge. Summing P0054's dyadic-specialist interval regret over the pieces of a P0030 chain gives θ + m(2L+1)Λ/η + (η/2)Σ algVar for a covered comparator. The hypotheses are satisfiable, and a nondegenerate two-member test (Tests2.chain2) exercises the breakpoint. All issues were wording or test issues and are fixed; the title no longer claims the unformalized walk connection.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands