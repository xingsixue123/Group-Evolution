type: lemma
title: Threaded pools with adapted removals between merges (P0136's step S2, part 1): P0065's process with a trim step in every unit keeps P0073's pool sizes on good runs, and fails to be good with probability ≤ NE·D·δs + NE·D·(Lt+1)·K·delta (P0073/P0109's bound) for cover data AND removals that depend on the coins but not on a merge iteration's own filter bits
tags: pool, eviction, capacity, upper-bound
depends: P0030, P0042, P0046, P0052, P0063, P0065, P0073, P0083, P0109

**Limitations up front.**
- **Abstract skeleton only.** The removals are an arbitrary `keep : ℕ → ι → Bool` (or, in the probability bound, a
  coin-dependent `kω ω`). No eviction rule is defined here; in particular P0136's rule (b″) is not formalized.
  The FO process with removals (P0095's process plus this trim step), its identification with `tpoolsR` and its
  member bound are drafted as the follow-up (part 2). The bad-point count with removals (P0119's analogue) is not
  done.
- Only the pool-size side of P0136's step S2 is addressed. Nothing here concerns concentration, certificates or the
  walk.
- The probability bound is over P0073's coin array (sampling and filter coins); any other randomness (slots, a
  reference learner's coins) is fixed. For a removal rule that reads such data, they enter `kω` as fixed functions.

## What is proved (`Pool/P0155/RemPools.lean`)

**The process.**
- `Pool.P0155.trim kp P`: keep only the copies with `kp c = true`.
- **`Pool.P0155.tpoolsR keep ωs φ`**: P0065's `tpools` where every unit's start pools (after inheritance and
  sampling) are trimmed by `keep a` before the merges at the end of unit `a`. Threads whose epoch does not end keep
  the trimmed pools.
- `Pool.P0155.tpoolsR_true`: without removals it is P0065's `tpools`.
- `Pool.P0155.tpoolsR_ok`: P0065's location invariant `BdOK` (via `start_ok_trim`).
- `Pool.P0155.tpoolsR_congr` (filter bits and removals of units `< a`), `Pool.P0155.tpoolsR_congrC` (cover data up
  to time `a`).

**Pool sizes on good runs.**
- `Pool.P0155.GoodRunR`: P0073's `GoodRunT`, with the trimmed start pools as merge inputs.
- **`Pool.P0155.tpoolsR_card_le`**: with `S' = s0 + D·Lv·S`, `M0 ≤ S`, `ρ(S + S') ≤ S`, on a good run every level
  `≥ 1` has at most `S` copies and level 0 at most `S'`, at every boundary `a ≤ NE`. The proof is P0073's
  `tpools_card_le`, with the trimmed pools bounded by the untrimmed start pools (`card_filter_le`).

**Probability of a bad run, with adapted data and adapted removals.**
- `Pool.P0155.mergeInR`, `Pool.P0155.iterInR`: the (trimmed) input of a merge, and of its iteration `k`.
- `Pool.P0155.iterInR_local`: for fixed data, the input of iteration `s0` does not read slot `s0` (P0073's
  `iterInT_local`).
- `Pool.P0155.iterInR_congr`: it reads the cover data only up to time `a + 1` and the removals only of units `≤ a`.
- `Pool.P0155.E_le_of_mem_iterInR`, `Pool.P0155.goodRunR_of_noBad` (P0073's deterministic step).
- **`Pool.P0155.iter_slot_le_R`**: one merge iteration is bad with probability `≤ delta`, if the cover data `Cω ω`
  and the removals `kω ω` satisfy:
  - `hCloc`: changing only the iteration's own filter bits does not change the data up to time `a + 1`;
  - `hKloc`: it does not change the removals of units `≤ a`.

  The proof is P0109's `iter_slot_le_FO` (P0046's `fresh_slot` with a coin-dependent integrand, P0109's `abad_le`).
- **`Pool.P0155.prob_not_goodRunR`**: `Σ_ω bw2(qOfT ps p) ω · 1[¬ GoodRunR (Cω ω) (kω ω) …] ≤
  NE·D·δs + NE·D·(Lt+1)·K·delta`, under P0073's hypotheses. It is the union bound over `badEvR` (large samples via
  P0073's `sample_slot_le_T`, bad iterations via `iter_slot_le_R`).

## Tests (`Pool/P0155/Tests.lean`)
- Positive control: without removals, `tpoolsR` is `tpools` and `GoodRunR` is `GoodRunT` (an `iff`).
- Removals act: with `keep ≡ false` every pool is empty at every boundary.
- `prob_not_goodRunR` with fixed data and fixed removals: the locality hypotheses are discharged by `rfl`, and the
  result is P0073's bound for the trimmed process.

## Why it matters

P0136's Design Z evicts members at every round by rule (b″) (its slot estimate exceeds a reference learner's by a
margin). This happens between merges, so P0073/P0109's pool-size bounds, which are about P0065's process, do not
apply as stated. P0136 §4 (L1) claims that they still hold because the merge lemma holds for any input pool given
fresh filter coins. This PR proves that claim for the threaded pools, for any removal rule whose decisions up to
unit `a` do not read the filter bits of merges at the end of unit `a`. Part 2 (drafted) instantiates it with P0095's
FO process plus a removal rule that reads the estimates up to the current time. It also gives P0109's member bound
`D·((s0 + D·Lv·S) + (Lv−1)·S) + D·s0` for that process.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
