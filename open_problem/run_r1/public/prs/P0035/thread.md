# P0035: lemma — Finite KL toolkit: log-sum inequality, one-step chain/data-processing bound, Pinsker, Bernoulli KL bound

Status: merged; review panels: 1; revisions: 1

## Description (PR.md)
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


## Issues and discussion
(no issues)

## Panel 1 (first): final votes
- Reviewer A: accept — All three reviews independently checked the klv convention, Pinsker's constant, non-vacuity (instances compiled by A, B and C), the generality of klv_push_le, and the description against the Lean. My step-1 instances in Scratch/RevA.lean compile. The one thing nobody stated separately is that the 'special cases' of klv_push_le (data processing K = K', mixtures μ = μ') are described in PR.md as consequences, not as separate declarations. They follow by direct instantiation (I compiled the K = K' case), so this is not an overclaim. No defect found.
- Reviewer B: accept — All three reviewers independently checked the junk value of klv without absolute continuity, the Pinsker constants, non-vacuity with compiled Bernoulli instances, the generality of klv_push_le, and the description against the gate statements; my own compiled checks agree. Re-checking what nobody attacked explicitly (hidden attributes, local instances or set_options in the source), I found none. The 14 gate-listed declarations are the whole content, and the description states the klv limitation and claims nothing beyond the Lean.
- Reviewer C: accept — All three reviews independently covered the definition's convention off absolute continuity (junk value excluded by hypotheses everywhere it matters), the Pinsker constants, the generality of klv_push_le, degenerate cases of log_sum_le, the Bernoulli bound, non-vacuity via compiled instances, and the description-vs-Lean match. The only thing not attacked, the auxiliary def push, is a plain finite sum with no hidden convention. My own non-vacuity instances compiled (Scratch/RevP35.lean). No defect found.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands