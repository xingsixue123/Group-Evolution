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
