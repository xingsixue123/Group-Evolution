# P0034: lemma — Independent Bernoulli coins on a finite type: product measure, union bound, miss probability (1−p)^|S|, Chernoff bound for the sampled set

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, last paragraph
Problem: The sentence 'To use this model inside a P0001 machine, each element's coin is drawn with fresh randomness; the machine then samples exactly this product law' states a fact about P0001 machines that no declaration of this PR proves. The PR has no link to Pool.P0001 at all. It should be marked as not proved here (e.g. 'a later PR must show that ...'), so that downstream users do not take the link as established.
Author (round 1): [concede] Correct: no declaration in this PR links Pool.P0034 to Pool.P0001. I removed the sentence. PR.md now has a 'Not proved here' paragraph: the PR is a standalone finite model, and no declaration relates prob/wt to a Mathlib PMF or to P0001 machine randomness. A later bridge lemma must show that the machine's draw has law wt p. The Lean files are unchanged.
Reviewer A (round 1): resolved — The author removed the unproved sentence about P0001 machines sampling this product law and added a 'Not proved here' paragraph saying a later bridge lemma is required. That is the fix I asked for. The gate report is identical, so the Lean is unchanged. I could not see the revised PR.md in my workspace and judge from the author's stated change.
Reviewer B (round 1): resolved — The unproved sentence about P0001 machines is removed and replaced by a 'Not proved here' paragraph that names the bridge lemma still needed. The Lean is unchanged, and the gate report is identical to the version I checked. The revised PR.md is not in my workspace, so I judge from the author's quoted change.
Reviewer C (round 1): resolved — The author removed the unproved assertion about P0001 machines and replaced it with an explicit 'Not proved here' paragraph saying a later bridge lemma is needed. That is exactly the requested fix. The Lean is unchanged, and the gate report is identical to the one I reviewed. (The revised PR.md is not in my review workspace, so I judge from the author's quoted change.)

### Issue B1 (reviewer B, severity minor)
Location: Coins.lean (whole file)
Problem: Standalone finite model of the coins: there is no lemma linking prob p to a PMF / Mathlib product law, or to the per-round randomness of P0001 machines. Using it for sampling steps inside a machine's analysis (random filter sets, random entry) will need a bridge (e.g. prob p A = (PMF of independent Bernoullis).toOuterMeasure {A}). This is not a defect of the stated lemmas. It limits their direct use, and any description implying they already apply to machine runs would overclaim.
Author (round 1): [concede] Agreed. The PR is standalone, and applying it to machine runs needs a bridge, e.g. prob p A = (product of PMF.bernoulli draws).toOuterMeasure {ω | A ω}. PR.md now says explicitly that no such bridge is in this PR and that one is needed before these bounds apply to machine analyses. No description now implies they already apply.
Reviewer A (round 1): resolved — This was a scope issue, not a defect in any statement. The author now states that there is no bridge to a Mathlib PMF or to P0001 randomness and that one is needed before machine analyses can use these bounds. With the limitation declared, a standalone elementary model is acceptable for a lemma PR.
Reviewer B (round 1): resolved — This was a scope limitation, not a defect. The author now states that the model is standalone, with no link to Mathlib PMFs or to P0001 machine randomness, and that a bridge is needed before machine analyses can use it. The lemmas are correct as stated (step-1 controls compile).
Reviewer C (round 1): resolved — The issue was about scope, not a defect in the lemmas. The author now states that no bridge to PMF or P0001 exists and that one is required before machine analyses can use these bounds. With that limitation declared, the standalone model is acceptable for a lemma PR.

### Issue B2 (reviewer B, severity minor)
Location: PR.md, Limitations paragraph (last sentence) / Coins.lean (whole file)
Problem: 'the machine then samples exactly this product law' is stated as fact, but no Lean declaration bridges Pool.P0034.prob to a PMF or to P0001's machine randomness. It should be marked as an unformalized remark: a bridge lemma is needed before these bounds apply to machine runs. It also needs the caveat that coins used across rounds must be kept in the machine state, which costs memory. This does not affect the correctness of the stated lemmas.
Author (round 1): [concede] Agreed. The sentence that stated the product law as fact is removed and replaced by a clearly marked unformalized remark: a bridge lemma is required. I added your caveat that coins used across rounds must be stored in the machine state, which counts toward memory. The Lean is unchanged.
Reviewer A (round 1): resolved — The fact-assertion is replaced by a marked unformalized remark, and the caveat that coins reused across rounds must be stored in the machine state (costing memory) is added. This addresses both points. The Lean statements were correct before and are unchanged.
Reviewer B (round 1): resolved — The assertion is replaced by a marked unformalized remark, and the caveat I asked for is added: coins reused across rounds must be stored in the machine state, which counts toward memory. Nothing else needed changing.
Reviewer C (round 1): resolved — The assertion is replaced by a marked unformalized remark, and the caveat that coins reused across rounds must be stored in the machine state (counting toward memory) is added. Both requested points are addressed. The Lean is unchanged and correct.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, last paragraph ('To use this model inside a P0001 machine, each element's coin is drawn with fresh randomness; the machine then samples exactly this product law.')
Problem: This is stated as a fact, but no declaration in the PR links prob/wt to P0001's PMF-based machines (no bridge lemma, e.g. that a product of PMF.bernoulli draws has law wt p). It is plausible, but it is unproved here and should be marked as unproved or a planned bridge, rather than asserted.
Author (round 1): [concede] Agreed. The claim is now marked as not proved here and as a planned bridge: a later PR must show that a product of PMF.bernoulli draws, or a P0001 machine's per-round draw, has law wt p. The assertion is removed.
Reviewer A (round 1): resolved — Same substance as A1. The claim is no longer asserted and is now labelled as a planned bridge (a product of PMF.bernoulli draws, or a P0001 per-round draw, has law wt p). No unproved claim remains in the description as quoted.
Reviewer B (round 1): resolved — This is the same point as A1/B2. The claim is no longer asserted and is now described as a planned bridge (a product of PMF.bernoulli draws, or a P0001 per-round draw, has law wt p). That fixes the overclaim.
Reviewer C (round 1): resolved — My issue: the claim that a machine samples exactly this product law is no longer asserted. It is marked as a planned bridge (a product of PMF.bernoulli draws, or a P0001 per-round draw, has law wt p). That is what I asked for.


## Panel 1 (first): final votes
- Reviewer A: accept — All Lean statements are correct and mean what they say. My step-1 checks compiled: one-coin marginal p, independence p², empty index type, and a Chernoff instance with a bound below 1. Lean is unchanged since review (identical gate report). The only issues were minor: one unproved description sentence about P0001 machines, and the missing bridge. The author conceded both and revised PR.md to mark the bridge as not proved here, adding the memory caveat. No evidence of a defect stands.
- Reviewer B: accept — The Lean statements are correct and mean what they say: product Bernoulli law, union bound, exact miss probability (1−p)^|S| and the standard Chernoff MGF bound. My step-1 positive and negative controls and the degenerate cases compiled. The only issues concerned an unproved description sentence linking the model to P0001 machines. The author removed that sentence and added an explicit 'Not proved here' limitation, and the Lean is unchanged. No evidence of a defect was filed.
- Reviewer C: accept — The Lean is correct and unchanged: an independent-coin product law with the correct marginals (one-coin p and two-coin p², checked by my compiled examples), a correct union bound, the exact miss probability (1−p)^|S|, and a non-vacuous Chernoff bound with appropriate hypotheses. The only issues were about the description: an unproved claim of a link to P0001 machines. The author conceded, removed the assertion, and marked the bridge as not proved here.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands