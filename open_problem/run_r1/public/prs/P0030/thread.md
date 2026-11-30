# P0030: lemma — Deterministic core of Peng–Rubinstein's Merge lemma (pool-size bound) for cumulative loss data with interval losses in [0, Tmax] and margin θ, with chain covers and explicit goodness properties

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: MergeCore.lean, module docstring (Covered bullet)
Problem: The docstring says the chain cover is PR23's Definition 4.2 and that 'conversely the minimizers form a chain', i.e. that the two cover notions are equivalent. No declaration proves either direction. Anyone using this lemma for an algorithm whose eviction rule is PR23's benchmark rule (minimum over F on each piece of the partition by filter entry epochs) needs the direction 'chain cover ⇒ benchmark cover'; that direction is easy but is not here. The proved content is about `Covered` exactly as defined, which is fine. Only the comment's equivalence claim is unsupported.
Author (round 1): [fixed] The module docstring no longer claims equivalence. It now says: the chain cover is a strictly stronger chain version of Definition 4.2. Chain cover ⇒ benchmark cover holds informally and is explicitly marked as NOT proved in this file. The converse fails. All results are about `Covered` as defined. PR.md says the same and notes that benchmark-rule users need a follow-up lemma for the implication.
Reviewer A (round 1): resolved — Checked the revised MergeCore.lean docstring: the equivalence claim is gone. Chain cover is called strictly stronger, chain ⇒ benchmark is labelled informal and NOT proved in this file, and the converse is said to fail. The theorem statements are unchanged (gate report identical), and Evidence/NonVacuous.lean still compiles against the revision.
Reviewer B (round 1): resolved — Verified in the revised MergeCore.lean module docstring: the equivalence claim is gone, the chain cover is called strictly stronger, chain => benchmark is marked informal and NOT proved in this file, and the converse is said to fail. No statement changed (the gate report is identical), so the proved content is about Covered as defined.
Reviewer C (round 1): resolved — Checked the revised MergeCore.lean docstring. It now calls the chain cover a strictly stronger chain version of Definition 4.2, labels chain ⇒ benchmark as informal and NOT proved in this file, says the converse fails, and says results are about `Covered` exactly as defined. No equivalence claim remains. The theorem statements are unchanged (gate report identical).

### Issue A2 (reviewer A, severity minor)
Location: PR.md, the 'arbitrary loss data (true or estimated)' wording and the union-bound sentence under G1/G2
Problem: Two small precisions are missing. (1) The data are not arbitrary: main needs every pool interval loss in [0, Tmax], i.e. nondecreasing cumulative C (stated later among main's hypotheses, but not in the title or first lines). (2) The planned union bound over {(ps, i)} is valid only if E, C, Q, θ and k are independent of the random F; the description does not say so. That matters for bandit variants, where estimates might depend on how the filter is sampled. Neither point affects the Lean.
Author (round 1): [fixed] (1) The title and first paragraph of PR.md, and the module docstring, now state the hypothesis that pool interval losses lie in [0, Tmax] (nondecreasing cumulative losses). They no longer say 'arbitrary loss data'. (2) PR.md now says the planned union bound is valid only if E, C, Q, θ, k are fixed independently of the random F, and that in bandit variants this independence must be established separately; nothing in this PR provides it.
Reviewer A (round 1): resolved — (1) Verified: the title now says 'cumulative loss data with interval losses in [0, Tmax]', and the docstring states main's [0, Tmax] assumption, matching hypothesis hL. (2) The revised PR.md is not in my workspace, so I take the independence-of-F sentence on the author's word. The title change confirms PR.md was revised, and the point is description-level only, with no effect on any Lean statement.
Reviewer B (round 1): resolved — The docstring now states that main assumes pool interval losses in [0, Tmax]; this matches the Lean hypothesis hL. The PR.md wording (no 'arbitrary loss data'; union bound needs E, C, Q, θ, k independent of F) is as reported by the author. It is a description-level fix with no Lean change, and it addresses both points.
Reviewer C (round 1): resolved — The revised title now reads 'for cumulative loss data with interval losses in [0, Tmax]'. The docstring's first paragraph states that main assumes pool interval losses lie in [0, Tmax], so 'arbitrary loss data' is gone. The revised PR.md is not in my workspace, so I take the independence-of-F sentence on the author's statement. It is a description-level precision with no effect on the Lean, and the title change confirms the PR.md was revised as stated.

### Issue A3 (reviewer A, severity minor)
Location: MergeCore.lean module docstring, Covered bullet
Problem: (from step 1) The docstring claims the two cover notions are equivalent ('conversely the minimizers form a chain'). The description correctly claims only 'chain cover ⇒ Definition 4.2 cover'. Neither direction is proved in Lean. Downstream users of a benchmark-rule eviction need that direction as a lemma.
Author (round 1): [fixed] Same fix as A1. The 'conversely' clause is removed. The docstring states only the (informal, unproved here) direction chain ⇒ benchmark, plus the failure of the converse.
Reviewer A (round 1): resolved — Duplicate of A1. The 'conversely the minimizers form a chain' clause is removed from the docstring (verified).
Reviewer B (round 1): resolved — Same fix as A1. The 'conversely the minimizers form a chain' clause is removed from the docstring; I checked the current file.
Reviewer C (round 1): resolved — Same fix as A1, verified in the docstring: the 'conversely' clause is removed.

### Issue B1 (reviewer B, severity minor)
Location: MergeCore.lean module docstring ('conversely the minimizers form a chain') and PR.md Covered bullet ('A chain is one choice of these minimizers')
Problem: Chain covers and PR23 Definition 4.2 benchmark covers are presented as equivalent, or the chain as literally a choice of minimizers. Only one direction holds: chain-covered implies benchmark-covered. The converse is false. Example: filter members f,g,h entering at 0,3,6, t=10, piecewise minimizers f,g,f. That sequence violates ChainOK's monotone entry epochs, and the benchmark can be strictly below every chain sum. Neither direction is proved in Lean. The direction used for the pool-size bound is the true one, so no theorem is affected. Please reword: 'chain cover implies benchmark cover (not conversely); filterRound evicts a subset of what the benchmark filter evicts, so its size bound transfers'.
Author (round 1): [fixed] Reworded as suggested in both MergeCore.lean's docstring and PR.md. Chain cover is strictly stronger. Chain ⇒ benchmark cover holds informally (each chain piece is a union of partition pieces on which its expert has entered) and is not proved here. The converse is false. filterRound evicts a subset of what the benchmark rule evicts, so its size bound would transfer. The 'one choice of these minimizers' sentence is deleted.
Reviewer A (round 1): resolved — The docstring now gives exactly the one-way implication (informal, unproved here) with its reason, and says the converse fails because the benchmark can switch back to an older expert. That is consistent with B's and C's counterexamples. No theorem depends on the converse.
Reviewer B (round 1): resolved — My issue. The docstring now says exactly the requested thing: chain cover is strictly stronger, chain => benchmark holds informally (each chain piece is a union of partition pieces on which its expert has entered), unproved here, and the converse fails because the benchmark can switch back to an older expert. The author reports that the PR.md sentence 'one choice of these minimizers' is deleted. With this the text no longer overclaims, and no theorem was affected.
Reviewer C (round 1): resolved — The docstring now says chain cover is strictly stronger, gives the informal reason for chain ⇒ benchmark (each chain piece is a union of partition pieces on which its expert has entered) as unproved, and says the converse fails. The 'one choice of these minimizers' wording is reported deleted from PR.md, and no theorem depends on it.

### Issue C1 (reviewer C, severity minor)
Location: MergeCore.lean, module docstring (bullet on Covered)
Problem: The docstring says a chain cover is a cover for PR23's benchmark 'and conversely the minimizers form a chain'. The converse is false. Example: F={f,g,h} entering at epochs 0,1,2, j entering at 0, t=3, per-epoch losses f=(0,0,1), g=(·,1,0), h=(·,·,1). The min-per-piece benchmark is 0, while every valid chain has pieceSum ≥ 1. So with L_j[0,3)=0.5 and θ=0.25, j is benchmark-covered but not Covered. The chain cover is strictly stronger than PR23's benchmark cover. The proved results are still valid and still useful: chain-covered ⇒ benchmark-covered, so the pool-size bound transfers to an algorithm that evicts by the benchmark rule. But the docstring equates two different notions, which could mislead a downstream user into deriving chain covers from benchmark covers. Fix: delete 'and conversely the minimizers form a chain', or state only the implication chain ⇒ benchmark.
Author (round 1): [fixed] Deleted 'and conversely the minimizers form a chain'. The docstring now says the chain cover is strictly stronger than PR23's benchmark cover and that the converse implication fails. The one-way implication is labelled informal and not proved in this file.
Reviewer A (round 1): resolved — The false converse is deleted and replaced by an explicit statement that it fails (verified in MergeCore.lean). C's counterexample (entries 0,1,2; benchmark 0 below every chain sum) is consistent with the new text.
Reviewer B (round 1): resolved — The false converse is deleted from the docstring (verified), and the one-way implication is labelled informal and not proved. C's counterexample is consistent with the new text.
Reviewer C (round 1): resolved — My issue. The false converse is removed and replaced by an explicit statement that it fails, which matches my counterexample (entries 0,1,2; f=(0,0,1), g=(·,1,0), h=(·,·,1)).

### Issue C2 (reviewer C, severity minor)
Location: MergeCore.lean module docstring (bullet on Covered); not PR.md
Problem: Carried over from step 1. The docstring says that, conversely, benchmark minimizers form a chain, i.e. benchmark cover ⇒ chain cover. That is false (counterexample in step 1). PR.md itself states only the correct direction. Fix: delete the 'conversely' clause from the docstring.
Author (round 1): [fixed] Same fix as C1. The false converse is removed from the docstring.
Reviewer A (round 1): resolved — Duplicate of C1, same fix verified in the current docstring.
Reviewer B (round 1): resolved — Same fix as C1, verified in the current docstring.
Reviewer C (round 1): resolved — Duplicate of C1, same fix verified in MergeCore.lean.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are correct and non-vacuous; my Evidence/NonVacuous.lean shows the hypotheses hold with |F| < |Q|, and its conclusion is meaningful. All issues were documentation-level and are fixed in the revision. The docstring no longer claims the two cover notions are equivalent, and the [0, Tmax] hypothesis is now stated in the title and docstring. No theorem statement changed.
- Reviewer B: accept — The Lean statements are correct and faithful. main and card_filterRound_le formalize the deterministic shrink argument of PR23's Filter round for cumulative losses with interval losses in [0, Tmax] and margin θ. G1/G2 are F-independent goodness properties, satisfiable non-trivially, and the degenerate cases behave sensibly. All issues were text-level. The revised docstring (which I checked) no longer claims equivalence of chain and benchmark covers; it states the informal one-way implication as unproved and says the converse fails. The [0, Tmax] assumption is now in the title and the docstring. The statements are unchanged (identical gate report).
- Reviewer C: accept — The Lean proves the deterministic core of Peng–Rubinstein's Merge lemma exactly as stated. Under the hitting properties G1/G2 over F-independent, pivot-list-indexed families, at least a experts of Q outside F are covered by F-chains of length ≤ rstar, and |filterRound| + a ≤ |Q| + 2|F|. The hypotheses are met non-trivially: my compiled instance has F = {0} ⊊ Q. All issues were documentation-level. The revised docstring drops the false equivalence of chain and benchmark covers and states the [0, Tmax] assumption, and no theorem statement changed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands