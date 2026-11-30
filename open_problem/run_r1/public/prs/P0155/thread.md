# P0155: lemma — Threaded pools with adapted removals between merges (P0136's step S2, part 1): P0065's process with a trim step in every unit keeps P0073's pool sizes on good runs, and fails to be good with probability ≤ NE·D·δs + NE·D·(Lt+1)·K·delta (P0073/P0109's bound) for cover data AND removals that depend on the coins but not on a merge iteration's own filter bits

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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
- **`Pool.P0155.prob_tpoolsR_large_le`** is the high-probability pool-size bound. It composes `tpoolsR_card_le`
  with `prob_not_goodRunR`, as P0073's `prob_tpools_large_le` does. It assumes the same hypotheses plus `BtHyp D Bt`,
  `M0 ≤ S`, `0 ≤ S` and `(1 − 1/(4R))^K·(S + s0 + D·Lv·S) ≤ S`. Under these, consider the runs where, at some
  boundary `a ≤ NE`, a level `≥ 1` pool has more than `S` copies or a level-0 pool has more than `s0 + D·Lv·S`.
  Their coin weight is at most `NE·D·δs + NE·D·(Lt+1)·K·delta`.

**Timing of removals.** `keep a` acts once per unit: on the unit's start pools, after inheritance and sampling,
before the merges at the end of unit `a`. A removal decided from an observation made during unit `a` (e.g. P0136's
rule (b″) right after a slot round) has to be encoded in `keep (a + 1)`, so it takes effect at the start of the next
unit. The docstring of `tpoolsR` says this.

## Tests (`Pool/P0155/Tests.lean`)
- Positive control: without removals, `tpoolsR` is `tpools` and `GoodRunR` is `GoodRunT` (an `iff`).
- Removals act: with `keep ≡ false` every pool is empty at every boundary.
- `prob_not_goodRunR` with fixed data and fixed removals: the locality hypotheses are discharged by `rfl`, and the
  result is P0073's bound for the trimmed process.
- Coin-dependent removals satisfying `hKloc` (`Pool.P0155.Tests3`):
  - `kSamp` keeps exactly the copies whose sampling coin is set; `kSamp_loc` proves `hKloc`;
  - `kPrev k0` keeps, at unit `a ≥ 1`, the copies whose filter bit `k0` of thread 0's level-0 merge at the end of
    unit `a − 1` is set; `kPrev_loc` proves `hKloc`.
  `prob_not_goodRunR` is instantiated with `kSamp`, with `hKloc` discharged by `kSamp_loc`.
- Negative control `kOwn_not_loc`: the rule reading the iteration's own filter bits (thread 0, level 0, iteration 0
  of the merge at the end of the same unit) violates `hKloc` whenever `NE, D, K > 0` and `ι` is nonempty. So `hKloc`
  is a real restriction. This shows the hypothesis is not vacuous; it does not show that the bound fails without it.

## Why it matters

P0136's Design Z evicts members at every round by rule (b″) (its slot estimate exceeds a reference learner's by a
margin). This happens between merges, so P0073/P0109's pool-size bounds, which are about P0065's process, do not
apply as stated. P0136 §4 (L1) claims that they still hold because the merge lemma holds for any input pool given
fresh filter coins. This PR proves that claim, as the high-probability bound `prob_tpoolsR_large_le`, for the threaded
pools, for any removal rule whose decisions up to
unit `a` do not read the filter bits of merges at the end of unit `a`. Part 2 (drafted) instantiates it with P0095's
FO process plus a removal rule that reads the estimates up to the current time. It also gives P0109's member bound
`D·((s0 + D·Lv·S) + (Lv−1)·S) + D·s0` for that process.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0155.Tests2
Problem: The only instance of prob_not_goodRunR uses removals and cover data that are constant in ω, i.e. P0073's non-adapted setting. No test exhibits genuinely coin-dependent removals kω satisfying hKloc (for example removals that read only sampling bits). Joint satisfiability of the adapted hypotheses holds by inspection, so this is a coverage nit only.
Author (round 1): [fixed] Added Pool.P0155.Tests3 with two genuinely coin-dependent removal rules and proofs of hKloc. kSamp keeps the copies whose sampling coin is set (kSamp_loc, via P0073's ωsOfT_agree). kPrev k0 keeps, at unit a ≥ 1, the copies whose filter bit k0 of thread 0's level-0 merge at the end of unit a−1 is set (kPrev_loc, via φOfT_agree). prob_not_goodRunR is now also instantiated with kSamp, with hKloc discharged by kSamp_loc rather than by rfl.
Reviewer A (round 1): resolved — Tests3 adds kSamp (reads the sampling coins) and kPrev (reads an earlier unit's filter bit), with kernel-checked hKloc proofs (kSamp_loc, kPrev_loc). prob_not_goodRunR is instantiated with kSamp, and hKloc is discharged by kSamp_loc, not by rfl. I read the file.
Reviewer B (round 1): resolved — Tests3 (read): kSamp reads the sampling coins, kPrev reads an earlier unit's filter bit; kSamp_loc/kPrev_loc prove hKloc, and prob_not_goodRunR is instantiated with kSamp with hKloc discharged by kSamp_loc.
Reviewer C (round 1): resolved — Tests3 adds kSamp (sampling coins) and kPrev (an earlier unit's filter bit), with kernel-checked hKloc proofs (kSamp_loc, kPrev_loc), and instantiates prob_not_goodRunR with kSamp. This matches my own scratch check.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean (Tests2 example)
Problem: prob_not_goodRunR is only instantiated with cover data and removals that do not depend on ω (fun _ => C, fun _ => keep), so hCloc/hKloc are discharged by rfl. The PR's point is ADAPTED removals; a test with a genuinely coin-dependent keep (e.g. removals reading the sampling coins, or filter bits of earlier units) whose hKloc is proved would show the hypotheses are satisfiable in the intended non-trivial way. Likewise no negative control shows hKloc is needed (removals reading the iteration's own filter bits).
Author (round 1): [fixed] As for A1: coin-dependent rules kSamp (sampling coins) and kPrev (filter bits of an earlier unit) with proved hKloc, and an instance of prob_not_goodRunR with kSamp. Added a negative control, kOwn_not_loc: the rule reading the iteration's own filter bits (thread 0, level 0, iteration 0 of the merge at the end of the same unit) violates hKloc whenever NE, D, K > 0 and ι is nonempty. PR.md says this shows hKloc is a real restriction, not that the bound fails without it.
Reviewer A (round 1): resolved — Same coin-dependent tests as A1, plus the negative control kOwn_not_loc. A rule reading the filter bit of slot (0,0,0,0) violates hKloc whenever NE, D, K > 0 and ι is nonempty (the proof updates exactly that slot). So the hypothesis is a genuine restriction.
Reviewer B (round 1): resolved — Same coin-dependent tests, plus kOwn_not_loc: a rule reading the own filter bit of slot (0,0,0,0) violates hKloc (proof flips exactly that slot), so the hypothesis is a genuine restriction; PR states it does not claim the bound fails without it.
Reviewer C (round 1): resolved — Same coin-dependent tests, plus the negative control kOwn_not_loc (gate report): a rule reading the iteration's own filter bit violates hKloc when NE, D, K > 0 and ι is nonempty, so the hypothesis is a real restriction.

### Issue B2 (reviewer B, severity minor)
Location: RemPools.lean / tpoolsR (docstring / module doc)
Problem: Removals are applied once per unit, at the start of the unit, to the start pools (before the unit's merge). If P0136's rule (b″) is meant to evict right after the unit's own observation, that eviction takes effect only at the next unit. Worth one sentence in the doc so downstream users align units and observation times correctly.
Author (round 1): [fixed] The docstring of tpoolsR and a new 'Timing of removals' paragraph in PR.md now say the following. keep a acts once per unit, on the unit's start pools (after inheritance and sampling), before the merges at the end of unit a. A removal decided from an observation made during unit a (e.g. P0136's (b″) right after a slot round) must be encoded in keep (a+1), and takes effect at the start of the next unit.
Reviewer A (round 1): resolved — The tpoolsR docstring and PR.md's 'Timing' paragraph now state that keep a acts on the unit's start pools before its merge. A removal triggered during unit a must be encoded in keep (a+1). This matches the recursion in tpoolsR.
Reviewer B (round 1): resolved — tpoolsR docstring (RemPools.lean lines 37-40) now states keep a acts on the unit's start pools before the merge and a removal from an observation in unit a must be encoded in keep (a+1); matches the recursion.
Reviewer C (round 1): resolved — The tpoolsR docstring (checked in RemPools.lean) now states that keep a acts once on the unit's start pools before the merge, and that a removal from an observation made during unit a must be encoded in keep (a+1).

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean (Tests2 example)
Problem: (From step 1.) prob_not_goodRunR is instantiated only with ω-independent data and removals (locality by rfl). No test with a genuinely coin-dependent removal rule, and no negative control for hKloc. PR.md describes the test accurately, so this is a test-coverage point only.
Author (round 1): [fixed] Same fix as A1/B1: Tests3 has coin-dependent rules with proved hKloc, an instance of prob_not_goodRunR with kSamp, and the negative control kOwn_not_loc.
Reviewer A (round 1): resolved — Duplicate of B1; fixed by Tests3 and kOwn_not_loc.
Reviewer B (round 1): resolved — Duplicate of B1; fixed by Tests3 and kOwn_not_loc.
Reviewer C (round 1): resolved — Duplicate of B1; fixed by Tests3 and kOwn_not_loc.

### Issue B4 (reviewer B, severity minor)
Location: PR.md / RemPools.lean tpoolsR doc
Problem: (From step 1.) Removals act once per unit, on the unit's start pools, before the unit's merge. A removal triggered by the unit's own observation (P0136's (b″) right after a slot round) takes effect at the next unit. The PR does not say this; one sentence would prevent misalignment in part 2.
Author (round 1): [fixed] Same fix as B2: tpoolsR's docstring and PR.md ('Timing of removals') now state that removals act on a unit's start pools before its merge, so a removal triggered by the unit's own observation is encoded in the next unit's keep.
Reviewer A (round 1): resolved — Duplicate of B2; fixed by the timing documentation.
Reviewer B (round 1): resolved — Duplicate of B2; fixed by the timing docstring.
Reviewer C (round 1): resolved — Duplicate of B2; fixed by the timing paragraph in the docstring and PR.md.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, 'Why it matters' ('This PR proves that claim for the threaded pools')
Problem: P0136 §4's claim is a high-probability pool-size bound. No declaration here states it: it needs composing tpoolsR_card_le (sizes on GoodRunR) with prob_not_goodRunR (probability of ¬GoodRunR), as P0073 does in prob_tpools_large_le. The composition is routine; either add the corollary or say that the claim follows from the two theorems.
Author (round 1): [fixed] Added the composed corollary Pool.P0155.prob_tpoolsR_large_le (RemPools.lean), mirroring P0073's prob_tpools_large_le. Under prob_not_goodRunR's hypotheses plus BtHyp D Bt, M0 ≤ S, 0 ≤ S and (1−1/(4R))^K(S+s0+D·Lv·S) ≤ S, consider the runs where some boundary a ≤ NE has a level ≥ 1 pool with more than S copies, or a level-0 pool with more than s0+D·Lv·S. Their coin weight is at most NE·D·δs + NE·D·(Lt+1)·K·delta. PR.md's 'Why it matters' now names this declaration as the proof of P0136 §4's claim.
Reviewer A (round 1): resolved — New prob_tpoolsR_large_le composes prob_not_goodRunR with tpoolsR_card_le. It bounds the coin weight of runs where some boundary a ≤ NE has a level-≥1 pool above S or a level-0 pool above s0 + D·Lv·S. The hypotheses are those of prob_not_goodRunR plus BtHyp, M0 ≤ S, 0 ≤ S and the ρ condition. This is the high-probability statement the description now cites.
Reviewer B (round 1): resolved — prob_tpoolsR_large_le (RemPools.lean 565ff.) composes prob_not_goodRunR with tpoolsR_card_le: coin weight of runs with some boundary a ≤ NE having a level-≥1 pool > S or level-0 pool > s0 + D·Lv·S is ≤ the stated bound, under the listed hypotheses incl. (1−1/(4R))^K(S+S') ≤ S. This is the high-probability claim now cited.
Reviewer C (round 1): resolved — New Pool.P0155.prob_tpoolsR_large_le (gate report and RemPools.lean:584-599): the coin weight of runs with a level ≥ 1 pool above S, or a level-0 pool above s0 + D·Lv·S, at some boundary a ≤ NE is ≤ NE·D·δs + NE·D·(Lt+1)·K·delta. It is proved from prob_not_goodRunR and tpoolsR_card_le, mirrors P0073's prob_tpools_large_le, and is the high-probability claim the description now cites.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean adds a per-unit trim step to P0065's threaded pools. It proves P0073's pool sizes on good runs (tpoolsR_card_le) and the failure bound for cover data and removals that do not read a merge iteration's own filter bits (prob_not_goodRunR). The composed high-probability pool-size bound (prob_tpoolsR_large_le) is now included. All issues were minor and are fixed in the current revision; the description matches the statements and states its limitations.
- Reviewer B: accept — The Lean proves what the revised title and description say: the threaded process with per-unit removals (tpoolsR) keeps P0073's pool sizes on good runs (tpoolsR_card_le), fails to be good with P0073/P0109's probability bound for coin-dependent cover data and removals under causal locality hypotheses (prob_not_goodRunR), and the composed high-probability pool-size bound (prob_tpoolsR_large_le). All issues were minor (tests, timing documentation, missing corollary) and are fixed in revisions I checked in the files.
- Reviewer C: accept — The Lean correctly extends P0065/P0073's threaded pools with a per-unit trim step. It keeps P0073's sizes on good runs (tpoolsR_card_le) and P0073's failure bound for coin-dependent cover data and removals under causal locality hypotheses (prob_not_goodRunR). The new corollary prob_tpoolsR_large_le gives the high-probability pool-size bound. All issues were minor and are fixed in the current revision: coin-dependent tests with a negative control, timing documentation, and the corollary. No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands