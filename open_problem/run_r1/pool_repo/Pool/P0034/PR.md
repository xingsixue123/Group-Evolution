type: lemma
title: Independent Bernoulli coins on a finite type: product measure, union bound, miss probability (1−p)^|S|, Chernoff bound for the sampled set
tags: probability, infrastructure, pool

A small, self-contained finite probability toolkit for random subsets. Peng–Rubinstein-style pool algorithms need
it to sample experts into the pool and to draw filter sets. The next PR uses it to prove that a Bernoulli filter set
satisfies the goodness properties of P0030 (under review) with high probability.

Model (`Pool/P0034/Coins.lean`): `ι` a finite type with decidable equality, coin vectors `ω : ι → Bool`,
`Pool.P0034.wt p ω = ∏_x (if ω x then p else 1 − p)`, `Pool.P0034.ind A ω` the real indicator of an event, and
`Pool.P0034.prob p A = Σ_ω wt p ω · ind A ω`.

- `Pool.P0034.sum_prod_bool`: `Σ_ω ∏_x f x (ω x) = ∏_x (f x true + f x false)`. `Pool.P0034.sum_wt`: total mass `1`.
- `Pool.P0034.prob_nonneg`, `Pool.P0034.prob_mono` (monotone in the event), `Pool.P0034.prob_compl`
  (`P(¬A) = 1 − P(A)`), `Pool.P0034.prob_or_le`, `Pool.P0034.prob_exists_le` (union bound over a `Finset`-indexed
  family). All of these need `0 ≤ p ≤ 1` where it matters.
- `Pool.P0034.prob_all_false`: `P(∀ x ∈ S, ω x = false) = (1 − p)^{|S|}` exactly, for every finite set `S`.
- `Pool.P0034.Fof Q ω = {x ∈ Q : ω x}` and `Pool.P0034.prob_card_ge` (Chernoff): for `0 ≤ p ≤ 1`, `κ ≥ 0`, real `c`,
  `P(c ≤ |Fof Q ω|) ≤ exp(p·|Q|·(e^κ − 1) − κ·c)`.

Known, elementary facts. Limitations: one coin per element with a common `p`, and real weights.

Not proved here: this PR is a standalone finite model. No declaration links `Pool.P0034.prob` / `Pool.P0034.wt`
to a Mathlib `PMF` (e.g. a product of `PMF.bernoulli` draws), nor to the per-round randomness of P0001
machines. Using these bounds for sampling steps inside a machine's analysis (random entry, random filter sets)
needs a later bridge lemma showing that the machine's draw has law `wt p`. Also, coins that must be used in
later rounds have to be stored in the machine state, which counts toward memory.
