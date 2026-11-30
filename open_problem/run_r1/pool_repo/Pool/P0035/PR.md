type: lemma
title: Finite KL toolkit: log-sum inequality, one-step chain/data-processing bound, Pinsker, Bernoulli KL bound
tags: lower-bound, information, infrastructure

This PR adds elementary information-theory tools for real vectors on a finite type (no measure theory), in
`Pool/P0035/FinKL.lean`. They are the ingredients of bandit lower bounds for P0001 machines: a follow-up PR uses
them to prove the classical Ω(√(nT)) lower bound for every P0001 machine (any memory). That proof is done in my
workspace and only needs this PR merged first. A memory-dependent lower bound would need the same tools. The pool
has no lower-bound information tools yet, and Mathlib has no Pinsker inequality.

Contents (all kernel-checked, standard axioms only):
- `Pool.P0035.klv p q = ∑ a, p a * log (p a / q a)`. With Lean's `log 0 = 0`, this is the usual KL divergence
  when `q a = 0 → p a = 0` (absolute continuity). Every statement below that needs it assumes this.
  Without absolute continuity, `klv` is NOT the KL divergence (it drops the infinite terms). It must not be used
  there.
- `Pool.P0035.log_sum_le`: the log-sum inequality `(∑ a) log(∑ a / ∑ b) ≤ ∑ aᵢ log(aᵢ / bᵢ)` on a finset, for
  `a, b ≥ 0` with `bᵢ = 0 → aᵢ = 0`. Proved by Jensen for `x log x`.
- `Pool.P0035.push μ K y = ∑ x, μ x * K x y` and `Pool.P0035.klv_push_le`:
  `klv (push μ K) (push μ' K') ≤ klv μ μ' + ∑ x, μ x * klv (K x) (K' x)`, for nonnegative `μ, μ', K, K'`, rows
  of `K` summing to 1 where `μ x ≠ 0`, `μ' x = 0 → μ x = 0`, and `K' x y = 0 → K x y = 0` where `μ x ≠ 0`.
  This is one step of a Markov chain: the chain rule on the pair, then data processing to the second coordinate.
  Special cases: data processing (`K = K'`) and convexity for mixtures (`μ = μ'`).
- `Pool.P0035.klv_nonneg` (Gibbs' inequality for probability vectors) and `Pool.P0035.klv_self` (`klv p p = 0`).
- `Pool.P0035.bin_pinsker`: `2 (P − Q)² ≤ P log(P/Q) + (1−P) log((1−P)/(1−Q))` for `P ∈ [0,1]`, `Q ∈ (0,1)`.
  Proved by monotonicity, from the sign of the derivative in `Q`.
- `Pool.P0035.pinsker`: `(∑ a, |p a − q a|)² ≤ 2 · klv p q` for probability vectors with `q a = 0 → p a = 0`.
  Proved by reduction to the binary case on `{a | q a ≤ p a}` (log-sum inequality on both parts).
- `Pool.P0035.bern p` (`bern p true = p`, `bern p false = 1 − p`), `sum_bern`, `bern_nonneg`, `bern_pos`, and
  `Pool.P0035.klv_bern_half_le`: `klv (bern (1/2)) (bern (1/2 − ε)) ≤ 4ε²` when `0 ≤ ε` and `4ε² ≤ 1/2`.

Nothing here is new mathematics. It is infrastructure for lower bounds.
