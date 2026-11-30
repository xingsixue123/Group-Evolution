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
