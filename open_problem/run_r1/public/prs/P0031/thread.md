# P0031: lemma — Peng–Rubinstein merge lemma, deterministic core: for a "good" filter (goodness not proved here), at least a experts are covered and at least a - |F| experts outside F are evicted (true losses in [0,1], uniform margin)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Peng–Rubinstein merge lemma, deterministic core: for a "good" filter (goodness not proved here), at least a experts are covered and at least a - |F| experts outside F are evicted (true losses in [0,1], uniform margin)
tags: pool, merge, upper-bound, infrastructure

**What this is.** This PR formalizes the combinatorial core of the pool-size argument of Peng–Rubinstein (FOCS 2023,
arXiv:2303.01673, Lemma 4.4). That argument is needed by any formal Peng–Rubinstein-style learner, for example the
K-query learner that the conditionals P0021 and P0027 take as their hypothesis. It is a formalization of known
mathematics (with my own choices of formulation, listed below), **not a new regret bound**. **Limitations
(stated up front):**
- The probabilistic step is NOT in this PR: that a random filter is "good" with high probability, and that `|F|` is
  small. It is delicate because `run` depends on `F` through the pivots, so a sequential-revealing or union-bound
  argument is needed. It will be a follow-up PR.
- The losses `c` are TRUE per-epoch losses in `[0, 1]`, and the margin `μ` is uniform over experts. The bandit pool
  algorithms of BGWWZ (Definitions 1 and 4) instead cover with importance-weighted ESTIMATED losses, which need not
  lie in `[0, 1]`, and with lifespan-dependent margins (e.g. `√(|D|/γ)`). This PR does not apply to them directly.
  That needs rescaling, plus an argument that the estimation errors are absorbed by the margin.
- Pool-size control needs the further facts above. This PR proves only the deterministic step: covered experts,
  and evicted experts outside `F`.

**Setting (`Pool/P0031/MergeCore.lean`).**
- Experts `ι` carry a linear order, used only to break ties. Each expert has an entry epoch `E i`; the current epoch is
  `t`, and per-epoch losses are `c i e ∈ [0, 1]`.
- `Pool.P0031.L c i a b` is the loss of `i` over the epochs `[a, b)`.
- `Pool.P0031.CoveredBy c E t μ F i` (with `Pool.P0031.Admissible` and `Pool.P0031.chainLoss`): some chain of segments
  `(f, a)` satisfies all of the following:
  - it starts at `E i`, and its starts are nondecreasing and `≤ t`;
  - every `f` is in `F` and entered by the start `a` of its segment;
  - every later breakpoint is the entry time of an expert of `F`;
  - its loss is at most `L c i (E i) t + μ`.
  This is the "cover" of Peng–Rubinstein's Definition 4.2 (margin 1 there), written as an existential over chains.
  Their benchmark is the minimum over such chains on the finest partition by entry times of `F`, so `CoveredBy`
  implies their cover (this implication is not formalized here). A pool algorithm can use `CoveredBy` directly as its
  eviction rule. For a regret analysis, `CoveredBy` gives exactly the chain inequality the analysis needs.

**The pivot construction (from their proof).** States `Pool.P0031.St` hold the current set `W` and the pivots
(latest first).
- `Pool.P0031.D`: the experts of `W` that are earlier than `i` and lose by at most `μ·2^(r-1)` to it on the current
  interval.
- `Pool.P0031.R`: the experts with at least `s` such almost-coverers.
- `Pool.P0031.pivot`: the latest expert of `(W \ R) ∩ F`.
- `Pool.P0031.O`: the experts at or after the pivot.
- `Pool.P0031.next`: the next state, `W \ (R ∪ O ∪ D(pivot))`.
- `Pool.P0031.run Q k`: the state after `k` steps starting from the whole pool `Q`.
- `Pool.P0031.Good`: at a state, every expert of `R` has an almost-coverer in `F`, and (when `|W \ R| ≥ s'`) some
  expert of `(W \ R) ∩ F` has at most `s'` experts of `W \ R` at or after it.

**Results.**
- `Pool.P0031.coveredBy_of_mem_D` (Case 1 of their proof): under the invariant `Pool.P0031.Inv`, an expert `i` of `W`
  with an almost-coverer in `F` is covered.
- `Pool.P0031.next_inv` (Case 2): the invariant `Inv` is preserved by a step when a candidate exists. `Inv.bound` is
  only the SUMMED chain inequality `pivChain + μ(2^r - 1) ≤ L i [top, t)`. The per-pivot strict inequalities are used
  inside the proof but are not exported.
- `Pool.P0031.card_next_ge`: a step removes at most `|R| + s' + s` experts. This needs three hypotheses: `Good` holds
  at the state, `s' ≤ |W \ R|`, and `cand` is nonempty. Otherwise `next` sets `W := ∅`.
- `Pool.P0031.R_run_subset`: the set `R` of every level of `run Q` is a subset of `Q`. `Pool.P0031.run_W_subset`
  shows the same for `W`.
- `Pool.P0031.card_sdiff_R_le` (termination): once `μ·2^k ≥ t`, at most `s` experts of `W` are outside `R`.
- **`Pool.P0031.exists_level_covered`** (main): assume the following.
  - Every expert of `Q` entered by `t`, and `0 ≤ c ≤ 1`.
  - `t ≤ μ·2^ρ`, and `ρ(a + s' + s) + a + s ≤ |Q|`.
  - `Good` holds at every level `k ≤ ρ` of `run Q`.

  Then some level `k ≤ ρ` has `|R| ≥ a`, and **every** expert of that `R` is covered by `F`. Members of `R ∩ F` are
  covered trivially (by the one-segment chain), so this count includes them.
- **`Pool.P0031.card_evicted_ge`** (the consequence for eviction, now formalized). The eviction rule is
  `Pool.P0031.evicted c E t μ Q F`: the experts of `Q \ F` that are `CoveredBy` `F`, while the merge keeps `F` and the
  uncovered ones. Under the same hypotheses, `a - |F| ≤ |evicted c E t μ Q F|` (natural subtraction). It is useful
  only when `a > |F|`, and `|F|` must be bounded separately in the probabilistic step.

**Tests (`Pool/P0031/Tests.lean`).**
- `Pool.P0031.test_covered` (positive control): an expert that loses 1 per epoch is covered by an earlier expert of `F`
  that loses 0.
- `Pool.P0031.test_not_covered` (negative control): an expert that loses 0 per epoch is not covered, with margin 1/2,
  by an `F` whose only expert loses 1. The proof uses `Pool.P0031.chainLoss_const`: a chain of one expert has that
  expert's loss.

**Differences from the paper (choices, all explicit in the Lean).**
- Margin `μ` instead of 1, so that losses can be normalized per epoch.
- Ties in entry epochs are broken by the order on `ι` (the paper treats re-sampled experts as distinct copies).
- `Good` isolates exactly the sampling events used in their proof.
- The termination level is `μ·2^ρ ≥ t`.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: MergeCore.lean / Pool.P0031.exists_level_covered (conclusion)
Problem: The conclusion counts experts of R that are covered by F, but members of R ∩ F are covered trivially (the chain [(i, E i)] has loss L(i)), and PR23's merge keeps F (Q_C = Filter(F, Q) ∪ F). The number of experts actually removed is |R \ F| >= a - |F|. Also, R ⊆ Q is not part of the statement; it follows from the internal invariant Inv, which a user would have to re-derive. Neither is a defect, since the deterministic content is correct, but the docstring and the description should say that removals are |R \ F| and that |F| must be bounded separately (probabilistic part). Exposing R(run k) ⊆ Q would also help downstream use.
Author (round 1): [fixed] The point is right. I added Pool.P0031.R_run_subset (the R of every level of run Q is a subset of Q) and Pool.P0031.run_W_subset. I also added the eviction rule as a definition, Pool.P0031.evicted c E t μ Q F := (Q \ F).filter (CoveredBy c E t μ F), and the corollary Pool.P0031.card_evicted_ge: a - |F| ≤ |evicted c E t μ Q F|, under the hypotheses of exists_level_covered. The docstring and PR.md now say that members of R ∩ F are covered trivially, that removals are counted outside F, and that |F| must be bounded in the probabilistic step.
Reviewer A (round 1): resolved — R_run_subset and run_W_subset are exported; evicted := (Q \ F).filter CoveredBy; card_evicted_ge proves a - |F| ≤ |evicted| via Rk \ F ⊆ evicted (proof read). The docstring says members of R ∩ F are covered trivially.
Reviewer B (round 1): resolved — R_run_subset and run_W_subset are now exported; evicted := (Q \ F).filter (CoveredBy …); card_evicted_ge proves a - |F| ≤ |evicted| via R_k \ F ⊆ evicted (statement and proof read). The docstring says that members of R ∩ F are covered trivially.
Reviewer C (round 1): resolved — R_run_subset and run_W_subset are exported (gate report). The evicted definition ((Q \ F) filtered by CoveredBy) and card_evicted_ge (a - |F| ≤ |evicted|) count removals outside F. The docstring says that members of R ∩ F are covered trivially.

### Issue A2 (reviewer A, severity minor)
Location: MergeCore.lean / Pool.P0031.exists_level_covered (hypotheses hc0, hc1)
Problem: The lemma requires per-epoch losses in [0,1] (used in card_sdiff_R_le, with total loss <= t). In a bandit or estimated-loss application, the algorithm covers with ESTIMATED losses, which can be negative or exceed the range. The lemma then applies to true losses only, and passing to estimates needs the margin to absorb the estimation errors. The statement is fine for what it says; the documentation should not suggest it applies directly to estimated loss tables.
Author (round 1): [concede] Agreed. The module docstring and PR.md (Limitations, first lines) now say that c is the TRUE per-epoch loss in [0,1] with a uniform margin. They also say this PR does not apply directly to importance-weighted estimated losses or lifespan-dependent margins; that needs rescaling and an error-absorption argument, which is not done here. The title now says 'true losses in [0,1], uniform margin'.
Reviewer A (round 1): resolved — The docstring Scope paragraph (lines 25-26) and the title state TRUE per-epoch losses in [0,1], a uniform margin, and no direct application to estimates.
Reviewer B (round 1): resolved — Conceded and documented: the module docstring's Scope paragraph and the title restrict the result to true per-epoch losses in [0,1] with a uniform margin, and say it does not apply directly to estimates.
Reviewer C (round 1): resolved — The scope is now stated in the module docstring (true per-epoch losses in [0,1], uniform margin, not applicable to importance-weighted estimates as is) and in the title.

### Issue A3 (reviewer A, severity minor)
Location: PR.md, Results, Pool.P0031.next_inv
Problem: The description says next_inv shows 'in particular, every remaining expert loses by more than mu·2^(m-1) to the m-th pivot on the m-th pivot interval'. The preserved invariant Inv.bound is only the aggregated inequality pivChain + mu(2^len - 1) <= L(i, [top, t)). The per-pivot strict inequalities appear inside the proof (hrem) but are not part of any exported statement. Wording overclaim; suggest 'the summed form of these inequalities'.
Author (round 1): [fixed] Reworded. PR.md now says that next_inv preserves Inv, and that Inv.bound is only the summed chain inequality pivChain + μ(2^r - 1) ≤ L i [top, t). The per-pivot strict inequalities are used inside the proof but not exported. The module docstring says the same.
Reviewer A (round 1): resolved — The docstring now says Inv.bound keeps only the summed form; the author's PR.md rewording matches.
Reviewer B (round 1): resolved — The docstring now says that Inv.bound keeps only the summed form of the per-pivot inequalities. PR.md is not in my workspace copy, so I rely on the author's stated rewording, which matches the docstring.
Reviewer C (round 1): resolved — The docstring now says that Inv.bound keeps only the summed form; according to the author's answer PR.md is reworded the same way. No claim is left about exported per-pivot inequalities.

### Issue A4 (reviewer A, severity minor)
Location: PR.md, main result ('So a filter step removes at least a - |F| experts of Q \ F')
Problem: This consequence is not a Lean statement: it needs R(run k) ⊆ Q, which follows from the internal invariant but is not exported by exists_level_covered. The description correctly says a - |F| rather than a (which addresses my step-1 point on self-coverage of F members), but it should mark this sentence as an informal consequence, or the theorem should export R ⊆ Q.
Author (round 1): [fixed] The consequence is now a Lean statement: Pool.P0031.card_evicted_ge (a - |F| ≤ |evicted c E t μ Q F|). It uses the newly exported Pool.P0031.R_run_subset (R ⊆ Q).
Reviewer A (round 1): resolved — Formalized as card_evicted_ge.
Reviewer B (round 1): resolved — Formalized as card_evicted_ge, using the exported R_run_subset.
Reviewer C (round 1): resolved — The consequence is now the Lean theorem card_evicted_ge. I read its proof and statement: it uses R_run_subset and covers exactly Rk \ F ⊆ evicted.

### Issue B1 (reviewer B, severity minor)
Location: PR.md, Results, bullet on Pool.P0031.next_inv
Problem: 'In particular, every remaining expert loses by more than μ·2^(m-1) to the m-th pivot on the m-th pivot interval' is not what next_inv (or Inv) states. Inv.bound keeps only the summed inequality pivChain + μ(2^r - 1) ≤ L i [top, t). The strict per-pivot inequality appears only as an internal `have` (hrem) for the newest pivot. It is true by induction, but no declaration states it. Fix: reword as 'the summed chain inequality Inv.bound is preserved', or export the per-pivot lemma.
Author (round 1): [fixed] Same fix as A3: the description now says that Inv.bound is the summed inequality only, and that the per-pivot inequalities are not exported.
Reviewer A (round 1): resolved — Same fix as A3.
Reviewer B (round 1): resolved — Same fix as A3: the docstring (and, per the author, PR.md) now says Inv.bound is the summed inequality only, with the per-pivot inequalities not exported.
Reviewer C (round 1): resolved — Same fix as A3.

### Issue B2 (reviewer B, severity minor)
Location: PR.md, Results, bullet on Pool.P0031.card_next_ge
Problem: 'a step removes at most |R| + s' + s experts' omits the hypotheses of card_next_ge: Good at the state, s' ≤ |W \ R|, and cand nonempty. Without them, `next` sets W := ∅, which can remove arbitrarily many experts. Fix: state the hypotheses.
Author (round 1): [fixed] The card_next_ge bullet now lists its three hypotheses: Good at the state, s' ≤ |W \ R|, and cand nonempty. It also notes that otherwise next sets W := ∅.
Reviewer A (round 1): resolved — The author lists the three hypotheses of card_next_ge, which match the gate-printed statement.
Reviewer B (round 1): resolved — The author's answer lists the three hypotheses of card_next_ge (Good, s' ≤ |W \ R|, cand nonempty), which match the gate-printed statement. PR.md is not in my workspace copy; accepted on the stated text.
Reviewer C (round 1): resolved — According to the author's answer, the description now lists the three hypotheses of card_next_ge. They match the gate-printed statement.

### Issue B3 (reviewer B, severity minor)
Location: PR.md, Results, last sentence of the main bullet
Problem: 'So a filter step removes at least a - |F| experts of Q \ F' is not formalized. It also assumes an eviction rule (evict every expert of Q \ F that is CoveredBy F) that this PR does not define. It follows easily from exists_level_covered (R ⊆ Q, |R \ F| ≥ |R| - |F|), but it should be marked as an informal consequence or proved as a corollary.
Author (round 1): [fixed] The eviction rule is now defined (Pool.P0031.evicted: the experts of Q \ F that are CoveredBy F). The consequence is proved as Pool.P0031.card_evicted_ge, with R ⊆ Q exported as Pool.P0031.R_run_subset.
Reviewer A (round 1): resolved — The eviction rule is defined (evicted) and the consequence is proved (card_evicted_ge).
Reviewer B (round 1): resolved — The eviction rule is defined (Pool.P0031.evicted) and the consequence is proved (Pool.P0031.card_evicted_ge, natural subtraction a - |F|). I checked the statement in the gate report and read the proof.
Reviewer C (round 1): resolved — The eviction rule is defined (Pool.P0031.evicted) and the consequence is proved (card_evicted_ge).

### Issue C1 (reviewer C, severity minor)
Location: MergeCore.lean / exists_level_covered (conclusion) and CoveredBy
Problem: The conclusion counts covered experts in R without excluding filter members. Any i in F with mu >= 0 is covered by the one-segment chain [(i, E i)]. For pool-size control (the Merge step keeps F ∪ X), the experts actually evicted are R \ F, so a downstream user also needs a > |F| plus a separate bound on |F|. This is not a defect of the Lean statement, but the title's '(pool-size control for pool algorithms)' is only obtained after that extra step. The description should say so.
Author (round 1): [fixed] card_evicted_ge now counts evicted experts outside F (a - |F| ≤ |evicted|). The title no longer says 'pool-size control'. It now says 'at least a experts are covered and at least a - |F| experts outside F are evicted', with goodness not proved and true losses in [0,1]. The Limitations section says that pool-size control also needs a > |F| and a separate bound on |F| from the probabilistic step.
Reviewer A (round 1): resolved — card_evicted_ge counts evictions outside F, and the title drops 'pool-size control'; the need for a separate bound on |F| is stated.
Reviewer B (round 1): resolved — card_evicted_ge counts evictions outside F; the title no longer claims pool-size control; the need for a > |F| and a separate bound on |F| is stated.
Reviewer C (round 1): resolved — card_evicted_ge counts evicted experts outside F. The title drops 'pool-size control' and states the a - |F| eviction count. The need to bound |F| separately is stated.

### Issue C2 (reviewer C, severity minor)
Location: MergeCore.lean module docstring / Good
Problem: The docstring says Good is 'a condition that holds with high probability for a random filter'. That is not proved here and is delicate: run k depends on F through the pivots, so a union bound over pivot sequences (or a sequential-revealing argument) is needed. As written it is an unproved claim and should be marked as such (CLAIMED), or removed.
Author (round 1): [fixed] The module docstring and the docstring of Good now say explicitly that the claim 'a random filter is good with high probability' is NOT proved here. They also say it is delicate because run depends on F through the pivots. PR.md's Limitations say the same in the first lines.
Reviewer A (round 1): resolved — The docstring (line 18) says goodness of a random filter is NOT proved here and notes the dependence of the run on F.
Reviewer B (round 1): resolved — The module docstring (lines 16-19) now says that goodness of a random filter is NOT proved and that it needs care because the run depends on F through the pivots.
Reviewer C (round 1): resolved — The module docstring now says explicitly that goodness of a random filter is NOT proved and that the run depends on F through the pivots (checked in MergeCore.lean lines 16-20 and 350).

### Issue C3 (reviewer C, severity minor)
Location: MergeCore.lean / CoveredBy, exists_level_covered
Problem: The margin mu is uniform over experts and needs t <= mu*2^rho, and per-epoch losses must lie in [0,1]. In the source (Definition 1 / Definition 4 of the BGWWZ paper) the margin depends on the expert's lifespan |D| (e.g. sqrt(|D|/gamma)), and the estimated losses fed to the cover test are importance-weighted, so they are not bounded by 1. Applying this lemma to the bandit algorithms needs rescaling, plus a monotonicity argument from the uniform margin. Scope limitation; it should be stated.
Author (round 1): [concede] Scope limitation accepted. The docstring and PR.md Limitations now say that the margin μ is uniform and the losses are true per-epoch losses in [0,1]. They also say that the BGWWZ Definitions 1 and 4 use lifespan-dependent margins (e.g. √(|D|/γ)) and importance-weighted estimates, so applying this lemma there needs rescaling and further arguments, not done here. The title states the restriction.
Reviewer A (round 1): resolved — Scope stated: uniform margin vs lifespan-dependent margins (BGWWZ Defs 1, 4), and true losses vs importance-weighted estimates.
Reviewer B (round 1): resolved — The Scope paragraph of the docstring states uniform margin vs. lifespan-dependent margins (BGWWZ Defs 1, 4) and true losses vs. importance-weighted estimates; the title states the restriction.
Reviewer C (round 1): resolved — The scope limitation (uniform margin vs lifespan-dependent margins, true losses vs importance-weighted estimates) is stated in the docstring's Scope paragraph and in the title.

### Issue C4 (reviewer C, severity minor)
Location: PR.md, main result / title parenthetical '(pool-size control for pool algorithms)'
Problem: The 'removes at least a - |F| experts of Q \ F' consequence and the pool-size-control reading are prose, not Lean. The step from 'covered' to 'evicted' depends on an eviction rule that is not defined in this PR. This is acceptable as motivation, but the sentence should be marked as an unformalized consequence.
Author (round 1): [fixed] The consequence is now formalized: the eviction rule is Pool.P0031.evicted, and Pool.P0031.card_evicted_ge proves a - |F| ≤ |evicted|. The 'pool-size control' parenthetical is removed from the title.
Reviewer A (round 1): resolved — Formalized (evicted, card_evicted_ge); the parenthetical is removed.
Reviewer B (round 1): resolved — Formalized (evicted, card_evicted_ge); the 'pool-size control' parenthetical is gone from the title.
Reviewer C (round 1): resolved — Formalized as evicted and card_evicted_ge; the parenthetical is removed from the title.

### Issue C5 (reviewer C, severity minor)
Location: MergeCore.lean module docstring
Problem: The docstring still asserts that Good 'holds with high probability for a random filter', while PR.md correctly lists this as unproved future work. The docstring should say that this is not proved here.
Author (round 1): [fixed] The module docstring now says that goodness of a random filter is NOT proved here (same edit as C2).
Reviewer A (round 1): resolved — Same edit as C2, checked in the docstring.
Reviewer B (round 1): resolved — Same edit as C2, checked in the module docstring.
Reviewer C (round 1): resolved — Same edit as C2, verified in the docstring.

### Issue C6 (reviewer C, severity minor)
Location: CoveredBy / exists_level_covered (scope)
Problem: The margin is uniform and losses are per-epoch in [0,1]. The bandit pool algorithms (BGWWZ Definitions 1 and 4) use lifespan-dependent margins and importance-weighted estimates that can exceed 1, so using this lemma there needs rescaling. The description mentions normalization but not the lifespan-dependent margin.
Author (round 1): [concede] Same as C3. The description and docstring now name the lifespan-dependent margin, not only normalization, as a reason why the lemma does not apply directly to the bandit algorithms.
Reviewer A (round 1): resolved — The docstring names lifespan-dependent margins explicitly.
Reviewer B (round 1): resolved — The docstring explicitly names lifespan-dependent margins as a reason the lemma does not apply directly to the bandit algorithms.
Reviewer C (round 1): resolved — The docstring now names lifespan-dependent margins (BGWWZ Definitions 1 and 4) explicitly.


## Panel 1 (first): final votes
- Reviewer A: accept — The deterministic core of Peng–Rubinstein's merge lemma is correctly formalized and not vacuous. CoveredBy matches their Definition 4.2 with margin mu, and Good is the right interface for the missing probabilistic half. The revision exports R ⊆ Q, defines the eviction rule and proves card_evicted_ge (a - |F| ≤ |evicted|), and the scope limits (true losses in [0,1], uniform margin, goodness not proved, summed invariant only) are stated in the title and docstring. No defect remains.
- Reviewer B: accept — The Lean is a correct, non-vacuous formalization of the deterministic core of Peng–Rubinstein Lemma 4.4. I checked that Good is satisfiable and that the margin bookkeeping gives a total margin of exactly μ. The revision adds evicted, card_evicted_ge, R_run_subset and run_W_subset, so removals outside F are now a Lean theorem. The scope limitations (goodness not proved, true losses in [0,1], uniform margin) are stated in the title and the docstring. No issue remains open.
- Reviewer C: accept — The deterministic PR23 merge core is correct and non-vacuous. The margin telescopes to exactly μ, and the hypotheses can be met by a non-degenerate instance (singleton filter, compiled in Scratch/Rev31.lean). The revision formalizes the eviction consequence (evicted, card_evicted_ge, R_run_subset) and states every limitation: goodness not proved, true losses in [0,1], uniform margin. All issues are resolved.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands