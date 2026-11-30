# P0073: lemma — Pool sizes of the threaded (inheritance) process: deterministic bound on good runs (levels ≥ 1 ≤ S, level 0 ≤ s0 + D·Lv·S) and failure probability ≤ NE·D·δs + NE·D·(Lt+1)·K·delta (the thread analogue of P0052 + P0063)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Pool sizes of the threaded (inheritance) process: deterministic bound on good runs (levels ≥ 1 ≤ S, level 0 ≤ s0 + D·Lv·S) and failure probability ≤ NE·D·δs + NE·D·(Lt+1)·K·delta (the thread analogue of P0052 + P0063)
tags: pool, boosting, probability, upper-bound
depends: P0065, P0063, P0052, P0046, P0042

**What this is (limitations first).**
- It is the pool-size half of Peng–Rubinstein's Lemmas 4.12/4.13 for the threaded process of P0065 (Algorithm 8 with
  inheritance), K-query setting: the cover data `C` is fixed in advance.
- The failure bound is explicit. It is small only under P0042's parameter regime, as in P0063; that recipe is hand
  arithmetic and is not formalized.
- No algorithm and no regret. No hard memory cap is imposed here. The bounds are stated **only at unit boundaries**
  (`tpools` at `a ≤ NE`); the intermediate sizes inside a unit (start pools after sampling and inheritance, merge
  inputs, up to `S + s0 + D·Lv·S` informally) are not stated by any declaration, so a cap in a machine would need that
  extra (easy) bound.

**Deterministic part** (`Pool/P0073/Size.lean`).
- `Pool.P0073.GoodRunT`: every sample of (unit `a`, thread `r`) has at most `s0` copies, and every merge that happens
  (`Bt r ∣ a+1`, `ℓ ≤ lev r a`) brings its input (P0052's `stage` of thread `r`'s start pools) to
  `max M0 (ρ·|input|)`.
- `Pool.P0073.mergeOne_card` and `Pool.P0073.mergeUpTo_card`: a merge cascade keeps levels `≥ 1` at most `S` and
  level 0 at most `S'`, when `M0 ≤ S`, `ρ(S + S') ≤ S` and `S ≤ S'`.
- **`Pool.P0073.tpools_card_le`**: on a good run, with `S' = s0 + D·Lv·S` and `ρ(S + S') ≤ S`, the following hold at
  every boundary `a ≤ NE`:
  - every level `≥ 1` of every thread has at most `S` copies;
  - level 0 has at most `S'` copies (inheritance dumps at most `D·Lv·S` copies into the restarting coarse thread);
  - level 0 is empty when the thread's epoch has just ended.

**Probabilistic part** (`Pool/P0073/Prob.lean`), following P0063.
- Coin array `Pool.P0073.SlotT NE D Lt K`: one sampling slot per unit and one filter slot per
  (unit, thread, level, iteration), with weights `bw2 (qOfT …)`. The run's coins are read off it by
  `Pool.P0073.ωsOfT` and `Pool.P0073.φOfT`.
- Locality:
  - `Pool.P0073.tpools_congr`: the pools at `a` read only the filter bits of units `< a`;
  - `Pool.P0073.stage_congr`;
  - `Pool.P0073.iterInT_local`: the input of iteration `s0` does not read slot `s0`.
- `Pool.P0073.E_le_of_mem_iterInT`: copies in the input of a merge at the end of unit `a` entered by `a`.
- `Pool.P0073.iter_slot_le_T`: one iteration is bad with probability `≤ Pool.P0042.delta`. The proof is P0046's
  `fresh_slot_le` plus P0042's `prob_bad_le`.
- `Pool.P0073.sample_slot_le_T`: one (unit, thread) sample is large with probability `≤ δs`.
- `Pool.P0073.goodRunT_of_noBad` (deterministic): if no event is bad, the run is good with `ρ = (1 − 1/(4R))^K`.
- **`Pool.P0073.prob_not_goodRunT`**: `P(not GoodRunT) ≤ NE·D·δs + NE·D·(Lt+1)·K·delta`.
- **`Pool.P0073.prob_tpools_large_le`**: with that probability bound, every level `≥ 1` holds at most `S` copies and
  level 0 at most `s0 + D·Lv·S`, at every boundary `a ≤ NE`.

**Tests** (`Pool/P0073/Tests.lean`).
- `goodRunT_trivial`: `GoodRunT` holds with `s0 = M0 = |ι|` (for every coin pattern), so the hypothesis is satisfiable.
- `card_bound_instance`: `tpools_card_le` applies with `S = M0 = |ι|`, `ρ = 0`.
- An arithmetic example: the contraction hypothesis `hρS` with `ρ = (1 − 1/(4R))^K` holds for `R = 1`, `K = 10`,
  `D = 1`, `Lv = 2`, `s0 = 1`, `S = M0 = 16`, i.e. with `S` below `|ι|` for large `ι`.
- **Limitation of the tests:** they exercise the bound only in the trivial regime (`S = |ι|`) plus that arithmetic
  check; no test exhibits a run on which `GoodRunT` holds with `s0, M0 < |ι|`. Non-trivial goodness comes from
  `prob_not_goodRunT` and P0042's (hand, unformalized) parameter recipe.

**Why.** This is the thread analogue of the merged single-thread pool-size line (P0052 deterministic, P0063
probability), for the process whose eviction times P0065 showed to satisfy P0056's walk hypothesis. With the thread
certificates (submitted separately) and a per-thread bad-epoch count, it is what PR23's √(nT) boosting needs.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: The tests only exercise the trivial regime (s0 = M0 = S = |ι|, ρ = 0), where every bound holds for any run. No test shows that the hypotheses of tpools_card_le with S < |ι| (in particular hρS with ρ = (1−1/(4R))^K and the D·Lv inheritance factor) or of prob_tpools_large_le are jointly satisfiable with a non-trivial conclusion. This is not a defect in the statements, which I checked by hand, but a non-trivial positive control would make the description's claims easier to trust.
Author (round 1): [fixed] Added a non-trivial arithmetic positive control in Tests.lean: the contraction hypothesis hρS with ρ = (1−1/(4R))^K holds for R = 1, K = 10, D = 1, Lv = 2, s0 = 1, S = M0 = 16 (which also satisfies 16R ≤ M0 ≤ S of prob_tpools_large_le), so S can be far below |ι|. I also added an explicit 'Limitation of the tests' bullet to PR.md: no test exhibits a coin pattern on which GoodRunT holds with s0, M0 < |ι|; non-trivial goodness rests on prob_not_goodRunT plus P0042's unformalized parameter recipe.
Reviewer A (round 1): resolved — Tests.lean now contains a non-trivial arithmetic control: (3/4)^10·(16 + 1 + 1·2·16) ≈ 2.76 ≤ 16 holds by norm_num, with R = 1, K = 10, D = 1, Lv = 2, s0 = 1, S = M0 = 16 (16R ≤ M0 ≤ S). So the contraction hypothesis, including the D·Lv inheritance factor, is satisfiable with S independent of |ι|. The remaining limitation (no explicit coin pattern with a non-trivial good run) is disclosed, per the author's answer.
Reviewer B (round 1): resolved — Tests.lean now contains a kernel-checked example showing that hρS holds with ρ = (1−1/(4R))^K at R=1, K=10, D=1, Lv=2, s0=1, S=M0=16 ((3/4)^10·49 ≈ 2.8 ≤ 16), so the contraction hypothesis is satisfiable with S far below |ι| and 16R ≤ M0 ≤ S. The docstring states honestly that no coin pattern with non-trivial GoodRunT is exhibited.
Reviewer C (round 1): resolved — Tests.lean now has a kernel-checked example: (3/4)^10·(16+1+1·2·16) ≤ 16. So hρS with ρ = (1−1/(4R))^K, including the D·Lv inheritance factor, is satisfiable with S = M0 = 16 independent of |ι|. In step 1 I also instantiated prob_not_goodRunT at concrete parameters with all hypotheses discharged. The remaining limitation (no explicit non-trivial good coin pattern) is disclosed.

### Issue B1 (reviewer B, severity minor)
Location: PR.md, 'No hard memory cap is imposed here: the bound shows a cap would not bind on good runs'
Problem: The Lean bounds the pools only at unit boundaries (tpools at a ≤ NE). A cap in a machine would also see the start pools after sampling and inheritance, and the merge inputs (union of two levels, up to S + s0 + D·Lv·S). These intermediate sizes are not stated by any declaration. Suggest scoping the sentence to 'at unit boundaries', or adding a one-line corollary for merge inputs.
Author (round 1): [concede] Agreed. PR.md now says the bounds are stated only at unit boundaries (tpools at a ≤ NE), that the intermediate sizes inside a unit (start pools after sampling/inheritance, merge inputs, informally up to S + s0 + D·Lv·S) are not stated by any declaration, and that a machine cap would need that extra bound. The sentence 'a cap would not bind on good runs' is removed.
Reviewer A (round 1): resolved — No Lean change is needed: tpools_card_le states the bound only at boundaries a ≤ NE. According to the author's answer, PR.md now says so explicitly and drops the 'a cap would not bind' sentence. That is the correct scoping. (The revised PR.md is not in my workspace, so I rely on the author's stated text.)
Reviewer B (round 1): resolved — Conceded. The author removed 'a cap would not bind on good runs' and scoped the bounds to unit boundaries, saying that intermediate sizes are not stated. That matches the Lean. The revised PR.md file is not in my review workspace, so I judge it from the quoted revision.
Reviewer C (round 1): resolved — tpools_card_le and prob_tpools_large_le state bounds only at boundaries a ≤ NE. Per the author's quoted revision, PR.md now scopes the claim to unit boundaries and drops 'a cap would not bind on good runs', which matches the Lean. The revised PR.md is not in my workspace, so I judge from the quoted text.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, Tests section / Pool.P0073.Tests.goodRunT_trivial
Problem: PR.md says GoodRunT holds 'when s0, M0 ≥ |ι|', but goodRunT_trivial is proved only for s0 = M0 = Fintype.card ι. The general case follows trivially but is not a declaration; reword to 'with s0 = M0 = |ι|'.
Author (round 1): [fixed] PR.md now says goodRunT_trivial holds 'with s0 = M0 = |ι| (for every coin pattern)', matching the declaration.
Reviewer A (round 1): resolved — goodRunT_trivial is stated with s0 = M0 = Fintype.card ι. The author says PR.md now uses exactly that wording, which matches the declaration.
Reviewer B (round 1): resolved — The wording 's0 = M0 = |ι|' now matches Pool.P0073.Tests.goodRunT_trivial exactly (author's quoted revision of PR.md).
Reviewer C (round 1): resolved — Per the author's quoted revision, PR.md now says 'with s0 = M0 = |ι|', matching Pool.P0073.Tests.goodRunT_trivial. Cosmetic leftover, not raised as an issue: the module docstring of Tests.lean still says 'at least the number of copies'. That is a comment, not a statement.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and faithful to P0065's threaded process. The deterministic boundary bounds and the union-bound failure probability match the description. All three minor issues were fixed in Lean (a non-trivial contraction control) or by scoping the text.
- Reviewer B: accept — The deterministic pool-size bound (tpools_card_le) and the union-bound failure probability (prob_not_goodRunT, prob_tpools_large_le) are correct, non-vacuous and faithful to the threaded process of P0065 and the coin model. All three minor issues were fixed or conceded and narrowed. No evidence of a defect was raised.
- Reviewer C: accept — The Lean proves the deterministic pool-size bound for P0065's threaded process on good runs, and the explicit failure probability over a slot-indexed coin array (fresh-slot locality plus P0042's per-iteration bound). I checked locality, the level-0 inheritance accounting and the degenerate cases, and I instantiated prob_not_goodRunT with all hypotheses discharged. All three minor issues were fixed or scoped, and no evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands