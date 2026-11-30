type: lemma
title: Deterministic core of Peng–Rubinstein's Merge lemma (pool-size bound) for cumulative loss data with interval losses in [0, Tmax] and margin θ, with chain covers and explicit goodness properties
tags: pool, covering, merge, infrastructure, upper-bound

Every pool-based upper-bound route in the group (P0007's BCC repair, P0021 / P0027's free-observation learner, P0020,
P0022 component 1, P0024, P0026) needs Peng–Rubinstein's Lemma 4.4 (arXiv:2303.01673): a Filter round with a random
filter set removes a 1/O(log) fraction of the pool. This PR proves the **deterministic part** of that lemma in Lean,
for loss data given as cumulative losses `C` (true or estimated) whose pool interval losses lie in `[0, Tmax]`
(a hypothesis of `main`; i.e. cumulative losses nondecreasing along epochs), and an arbitrary cover margin θ
(PR23: θ = 1). The remaining probabilistic part (that a Bernoulli(p) filter set has the goodness properties w.h.p.)
is a union bound over explicit finite families plus a Chernoff bound on |F|; it is left for a follow-up PR. That
union bound is valid only when `E`, `C`, `Q`, `θ`, `k` are fixed independently of the random `F`; in bandit variants
where estimates may depend on how the filter is sampled, this independence must be established separately (nothing
here provides it).

Setting (`Pool/P0030/MergeCore.lean`): experts `ι` with a linear order (entry order, ties broken), entry epochs
`E : ι → ℕ` (monotone), cumulative losses `C : ι → ℕ → ℝ`, interval loss `Lint C i a b = C i b − C i a`, current epoch
`t`, pool `Q : Finset ι` (all entered by `t`), filter set `F`.

- `Pool.P0030.Covered E C t θ F j len`: a chain `f₁…f_m ∈ F` (`m ≤ len`) with `E f₁ ≤ E j ≤ E f₂ ≤ … ≤ E f_m ≤ t` and
  `Lint C j (E j) t ≥ pieceSum − θ`, where `pieceSum = L_{f₁}[E j, E f₂) + L_{f₂}[E f₂, E f₃) + … + L_{f_m}[E f_m, t)`
  (`Pool.P0030.pieceSum`, validity `Pool.P0030.ChainOK`). This is a chain version of PR23 Definition 4.2 and is
  strictly stronger: their benchmark takes, on each piece of the partition by filter entry epochs, the minimum over
  entered filter members. Informally, chain cover ⇒ benchmark cover (each chain piece is a union of partition pieces on
  which its expert has entered), so `filterRound` evicts a subset of what the benchmark rule evicts and its size bound
  transfers to a benchmark-rule algorithm. **This implication is not proved in this PR** (a follow-up lemma is needed
  by such users), and the converse is false (the benchmark may return to an older expert, which no chain can).
- The analysis objects follow PR23's proof, defined as deterministic functions of the pivot list `ps` (head = most
  recently chosen pivot): `Pool.P0030.D` (older experts comparable on `[E i, τ)` with slack `2^{|ps|} θ`),
  `Pool.P0030.Rset` (heavy experts, `≥ k` comparable ones), `Pool.P0030.Oset`, `Pool.P0030.Wnext`, `Pool.P0030.Wof`,
  `Pool.P0030.Uof` (candidate set for the next pivot).
- `Pool.P0030.G1 … F rstar`: for every pivot list `ps ⊆ Q` with `|ps| < rstar` and every `i ∈ Q`, if
  `|D ps i| ≥ k` then `D ps i ∩ F ≠ ∅`. `Pool.P0030.G2 … F rstar`: for every such `ps`, if `|Uof ps| ≥ k` then some
  `f ∈ F ∩ Uof ps` has fewer than `k` elements of `Uof ps` above it. These two properties replace the "deferred
  decisions" in PR23's proof: every set involved is fixed once the pivot list is fixed, so later PRs can bound the
  probability of failure by a union bound over `{(ps, i)}`.
- `Pool.P0030.main`: suppose `E` is monotone, every `i ∈ Q` has `E i ≤ t`, interval losses of pool experts lie in
  `[0, Tmax]`, `1 ≤ rstar`, `Tmax ≤ 2^{rstar−1} θ`, `a + k + (rstar−1)(a + 2k) ≤ |Q|`, and `G1`, `G2` hold. Then there
  is `R ⊆ Q` with `|R| ≥ a` such that every `i ∈ R \ F` is covered by an `F`-chain of length `≤ rstar`.
- `Pool.P0030.card_filterRound_le`: with `filterRound … Q F rstar := {i ∈ Q : ¬ Covered … F i rstar} ∪ F`, under the
  same hypotheses, `|filterRound| + a ≤ |Q| + 2|F|`.
- Steps: `Pool.P0030.covered_of_D` (Case 1), `Pool.P0030.inv_step` and `Pool.P0030.card_Wnext` (Case 2),
  `Pool.P0030.card_U_le` (termination), `Pool.P0030.card_few_below`.
- Sanity: `Pool.P0030.G1_self`, `Pool.P0030.G2_self`: `F = Q` satisfies both when `k ≥ 1`, so the hypotheses are not
  vacuous. The interesting case is a sparse random `F`, for the follow-up PR.

What it does not do: no probability (the goodness of a random filter set), no Merge loop or pool levels, and no link
to a specific algorithm or to estimated losses. Chain length `≤ rstar` is recorded because the estimation-error
accounting of P0022 §2 needs it.
