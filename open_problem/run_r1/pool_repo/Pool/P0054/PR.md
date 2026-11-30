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
