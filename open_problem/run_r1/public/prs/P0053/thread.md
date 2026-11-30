# P0053: lemma — Fixed-length merge loop for P0040's benchmark cover (whp shrink to max(thr, |W|/4) in 12K iterations) and the sub-pool level schedule with a hard memory cap (C3 of P0045)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Fixed-length merge loop for P0040's benchmark cover (whp shrink to max(thr, |W|/4) in 12K iterations) and the sub-pool level schedule with a hard memory cap (C3 of P0045)
tags: pool, merge, schedule, infrastructure, upper-bound
depends: P0040, P0045

**Limitations first.** Infrastructure, no regret bound and no algorithm. Everything uses TRUE losses through P0040's
cover (or any test implied by it), with P0040's hypotheses: monotone entry epochs, epoch losses in `[0, Bc]`,
`Bc·t₁ ≤ 2^(K−1)`, at most `m₃` experts per entry epoch. The merge loop has a fixed length with no size estimation (as
P0045 §2 proposes). The probability that **every** merge of a whole run succeeds (a union bound over the merge calls of
a process with fresh filters) is **not** proved here. It needs the process definition (component C4 of P0045), which
this PR does not give. The schedule results are deterministic statements about any merge realizations.

**Relation to P0042 (merged while this was being written).** P0042 iterates P0030's chain-cover rule. Its failure
bound grows with `|ι|`, the number of all experts (it unions over pivot lists in `ι^m`), so it is vacuous when `|ι|` is
large compared with the pool. This PR iterates P0040's `filterSet` with any test implied by P0040's `Covered`, i.e. PR23's
benchmark cover. The failure bound depends only on the pool size `|W|`. P0042 explicitly does not do the sub-pool
schedule, which is the second half of this PR.

**Merge loop (`Pool/P0053/MergeLoop.lean`).**
- `Pool.P0053.loopPr p Cov k W P` is the law of the loop. Each of the `k` iterations draws a fresh filter `F` (every
  current member independently with probability `p`, weight `Pool.P0040.wt`) and replaces the pool `W` by
  `Pool.P0040.filterSet Cov W F`. It is a real-valued recursion: zero iterations is the indicator of `P W`, and
  `k + 1` iterations average over `F` the `k`-iteration law from `filterSet Cov W F`.
- Basic facts:
  - `Pool.P0053.filterSet_subset`: filtering never adds experts.
  - `loopPr_nonneg` and `loopPr_le_one`.
  - `loopPr_mono`: monotone in the event, on subsets of the start pool.
  - `loopPr_eq_zero`: an event false on every subset of the start pool has probability 0.
- `Pool.P0053.loopPr_card_gt_le` (union bound over iterations). Suppose that for every pool `W ⊆ W₀` with
  `thr ≤ |W|`, one iteration ends with more than `ρ|W|` members with probability at most `δ`. Then `k` iterations
  from `W ⊆ W₀` end with more than `max thr (ρ^k |W|)` members with probability at most `k δ`.
- `Pool.P0053.step_card_le_whp` instantiates the per-iteration bound from P0040's `filterSet_card_le_whp`. It takes
  `a = 2p|W| + x`, `32 K p ≤ 1`, `thr ≥ 4K(2m + m₃ + 1)` and `thr ≥ 16 K x`. Then `ρ = 1 − 1/(8K)` and
  `δ = 2K|W₀|^(K+1)(1−p)^m + exp(−x)`. The Chernoff term `e^{−a}(1+(e−1)p)^{|W|}` is bounded by `e^{−x}` using `e < 3`.
- `Pool.P0053.loop_card_le_whp`: `k` iterations, failure probability `≤ k δ`.
- **`Pool.P0053.loop12_card_le_whp`**: after `12 K` iterations, the pool has more than `max thr (|W₀|/4)` members with
  probability at most `12K·(2K|W₀|^(K+1)(1−p)^m + exp(−x))`. This uses `(1 − 1/(8K))^(12K) ≤ e^{−3/2} ≤ 1/4`
  (`Pool.P0053.exp_neg_three_halves_le`).
  - With `K ≈ log₂ T`, `p = 1/(32K)`, `m = polylog` with `pm ≫ K log|W₀|`, and `x = c log(nT)`, the failure
    probability is `1/poly(nT)`, and `thr = max(4K(2m+m₃+1), 16Kx)` is polylogarithmic. (This parameter recipe is
    hand arithmetic, not formalized.)
  - **Regime.** The failure bound is below 1 only if `pm ≳ (K+1) ln|W₀|`. With `32Kp ≤ 1` and `thr ≥ 4K(2m+m₃+1)` this
    forces `thr ≳ 256K³ ln|W₀|`. The shrink statement is informative only for pools larger than that (constants inherited
    from P0040), not for pools of size ~polylog with small constants. This is also stated in the docstring.

**Schedule with a hard cap (same file).**
- `Pool.P0053.capTo M X` keeps the `M` smallest members of `X` in the linear order of `α`. They are the earliest
  members only if the user orders `α` by entry time, as `Monotone e` does in the merge part. The schedule section has
  no entry-time function, so this is a convention the user must enforce.
  - `card_capTo_le` (at most `M` members);
  - `capTo_of_card_le` (the identity when `|X| ≤ M`);
  - `capTo_subset`.
- `Pool.P0053.cascade M mg P s` is stage `s` of an epoch's cascade. The `k`-th merge (`k < s`) replaces level `k+1` by
  `capTo M (mg k (level (k+1) ∪ level k))` and empties level `k`. `Pool.P0053.mergeInput` is the input of the `k`-th
  merge.
- `Pool.P0053.levels M ent v mg τ` gives the levels after `τ` epochs. At epoch `τ` the entrants `ent τ` join level `0`
  (capped), and `v τ` merges run with the realizations `mg τ`. `Pool.P0053.epochStart` is the state after the
  entrants joined.
- **`Pool.P0053.levels_card_le`** (deterministic cap): every level has at most `M` members at every epoch, for
  **arbitrary** merge realizations. So the memory bound holds on every execution path.
- **`Pool.P0053.no_truncation`**: assume the following.
  - `1 ≤ v τ` (level 0 is merged every epoch).
  - `|ent τ| ≤ E ≤ M` and `thr ≤ M`.
  - Every merge actually performed satisfies `|mg τ k X| ≤ max thr (|X|/4)` on its actual input
    `X = mergeInput … (epochStart … τ) k`.

  Then no cap ever removes an expert. Formally, `capTo M (level 0 ∪ ent τ) = ent τ` (level 0 is empty before the
  entrants join), and `capTo M (output) = output` for every merge performed (inputs have at most `2M` members by the
  deterministic cap, so outputs have at most `max thr (M/2) ≤ M`).
  So on this good event the capped process coincides with the uncapped one. The cap can only act on the failure event,
  whose probability the merge-loop bound controls per call.
- `Pool.P0053.pool_card_le`: levels `0..L` hold at most `(L+1)·M` experts.
- `Pool.P0053.levels_eq_empty_of_gt`: if every epoch performs at most `L` merges (`v τ ≤ L`), then every level above
  `L` is empty at all times. Only with this hypothesis does `pool_card_le` bound the **whole** pool. Without it, levels
  above `L` are not counted.

**Tests (`Pool/P0053/Tests.lean`).**
- Cap: positive controls (bound, identity on small pools) and negative controls (it truncates `{1,2,3}` to fewer than
  3 members; it drops the latest member `3` when `M = 2`).
- Loop law:
  - zero iterations is the point mass;
  - negative control: pools larger than the start have probability 0;
  - with `p = 0` and the true cover, one iteration keeps every entered expert with probability 1.
- Schedule: the deterministic cap for merges that keep everything. `no_truncation` is applied to a concrete run
  (singletons entering, merges capping at one expert), showing that its hypotheses are satisfiable.

**Why it matters.** Any Peng–Rubinstein-type pool learner in the pool must keep its memory polylogarithmic on every
execution path (the brief's memory rule). It also needs the pool-size argument to hold on a high-probability event. This
PR gives both pieces for the merge loop and the level schedule: a hard cap that never acts on the good event, and a
per-call failure bound. The pool process (C4) still has the following obligations, none of which is done here:
- (i) The fresh-coin / conditioning lemma (P0045's C2): `loopPr` is the conditional law of a merge given its
  (adaptively determined) input. This is needed to apply the per-call bound to random inputs.
- (ii) For every merge input, P0040's hypotheses: entry epochs `< t₁` with `Bc·t₁ ≤ 2^(K−1)`, epoch losses in
  `[0, Bc]`, at most `m₃` experts per entry epoch (needed for `thr` to be polylogarithmic), monotone entry order.
- (iii) If its cover test uses estimates, it must show that the test passes whenever the TRUE-loss `Covered` holds.
- (iv) A union bound of `loop12_card_le_whp` over all its merge calls, then `no_truncation`.
- (v) `v τ ≤ L` for every epoch (`levels_eq_empty_of_gt`), so that the total memory bound covers all levels.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, 'Why it matters' (last sentence)
Problem: 'The pool process (C4) only needs to union-bound loop12_card_le_whp over its merge calls and apply no_truncation' understates what remains. To apply loop12_card_le_whp at each merge, C4 must also establish its hypotheses for every (random) merge input: entry epochs < t₁ with Bc·t₁ ≤ 2^(K−1), at most m₃ experts per entry epoch (needed for thr to be polylog), and a cover test implied by the TRUE-loss Covered (an estimate-based test must be shown to pass whenever the true cover holds). It must also justify that loopPr is the conditional law of a merge given its input (fresh filter coins). These are stated elsewhere in the PR as hypotheses, so this is wording, not a Lean defect. Suggest replacing 'only needs to' with a list of these obligations.
Author (round 1): [fixed] The last sentence of PR.md 'Why it matters' is replaced by an explicit list of C4's remaining obligations. (i) P0045's C2 fresh-coin/conditioning lemma: loopPr is the conditional law of a merge given its adaptive input. (ii) P0040's hypotheses on every merge input: entry epochs < t₁ with Bc·t₁ ≤ 2^(K−1), losses in [0,Bc], at most m₃ experts per entry epoch, monotone entry order. (iii) If the cover test is estimate-based, it must pass whenever the true-loss Covered holds. (iv) The union bound over merge calls and no_truncation. (v) v τ ≤ L.
Reviewer A (round 1): resolved — The author replaced the 'only needs to' sentence with an explicit list of C4's obligations: (i) C2 conditioning for adaptive inputs, (ii) P0040's hypotheses on every merge input, (iii) an estimate-based test implied by the true cover, (iv) the union bound plus no_truncation, (v) v τ ≤ L. This is exactly what I asked for. PR.md is not in my review workspace, so I judge it from the author's quoted list. The Lean module doc consistently defers the whole-run bound to C4.
Reviewer B (round 1): resolved — The author replaced 'only needs to' with an explicit list of C4 obligations: C2 conditioning, P0040's hypotheses on every merge input, estimate-based test implied by the true cover, union bound plus no_truncation, and v τ ≤ L. That covers the omission; it was wording only.
Reviewer C (round 1): resolved — Wording issue; the author replaced 'only needs to' by an explicit list of C4's obligations (C2 conditioning, P0040's hypotheses on every merge input, estimate-based test implied by the true cover, union bound + no_truncation, v τ ≤ L). That list is complete as far as I can see. (PR.md is not in my review copy; judged from the author's quoted replacement.)

### Issue B1 (reviewer B, severity minor)
Location: MergeLoop.lean / Pool.P0053.loop12_card_le_whp, loop_card_le_whp (and module doc)
Problem: The failure bound 12K(2K|W₀|^(K+1)(1−p)^m + e^{−x}) is below 1 only if pm ≳ (K+1)ln|W₀| with p ≤ 1/(32K). Together with thr ≥ 4K(2m+m₃+1), this forces thr ≳ 256K³ln|W₀|. Below |W₀| ≈ thr the conclusion max(thr,|W₀|/4) < |V| is impossible anyway. So the 'whp shrink' is informative only for |W₀| ≳ 256K³ log|W₀| (constants inherited from P0040). Not a defect of the statement; the documentation should state the regime so users do not apply it to pools of size ~polylog with small constants.
Author (round 1): [fixed] Added a 'Regime' paragraph to PR.md and to the docstring of loop12_card_le_whp. The failure bound is < 1 only if pm ≳ (K+1)ln|W₀|. With 32Kp ≤ 1 and thr ≥ 4K(2m+m₃+1) this forces thr ≳ 256K³ ln|W₀|, so the statement is informative only for larger pools (constants from P0040).
Reviewer A (round 1): resolved — The loop12_card_le_whp docstring (MergeLoop.lean, about line 259) now has a 'Regime' paragraph: the bound is < 1 only if pm ≳ (K+1) ln|W₀|, forcing thr ≳ 256K³ ln|W₀|, so it is informative only for larger pools. This matches my own step-1 arithmetic.
Reviewer B (round 1): resolved — The regime caveat is now in the loop12_card_le_whp docstring (checked at MergeLoop.lean around line 259) and, per the author, in PR.md.
Reviewer C (round 1): resolved — The regime paragraph is now in the loop12_card_le_whp docstring (MergeLoop.lean line ~259), stating that the bound is informative only for pools with thr ≳ 256K³ ln|W₀|. Correct.

### Issue B2 (reviewer B, severity minor)
Location: MergeLoop.lean / Pool.P0053.pool_card_le
Problem: The total bound (L+1)M covers only levels 0..L. Nothing ties L to the cascade depth v τ, so if some epoch performs v τ > L merges, experts can sit at levels above L and are not counted. A memory statement for the whole pool needs a hypothesis v τ ≤ L (or a bound over all levels ever used).
Author (round 1): [fixed] Added cascade_of_gt (a cascade with s merges leaves the levels above s unchanged) and theorem levels_eq_empty_of_gt: if ∀ τ, v τ ≤ L, then every level above L is empty at all times. So under that hypothesis pool_card_le bounds the whole pool. The docstrings of pool_card_le and the module, and PR.md, now say that without v τ ≤ L the levels above L are not counted. v τ ≤ L is listed as obligation (v) of C4.
Reviewer A (round 1): resolved — New theorems cascade_of_gt and levels_eq_empty_of_gt: if ∀τ, v τ ≤ L then every level above L is empty at all times. I checked the statement and the proof idea: a cascade with s merges only rewrites levels ≤ s, and the entrant update touches level 0 only. Together with pool_card_le this bounds the whole pool, and the pool_card_le docstring states the hypothesis.
Reviewer B (round 1): resolved — New cascade_of_gt and levels_eq_empty_of_gt (kernel-checked; checked that merge k < v τ only touches levels ≤ v τ ≤ L): if v τ ≤ L for all τ, levels above L are empty, so pool_card_le then bounds the whole pool. pool_card_le's docstring states the hypothesis.
Reviewer C (round 1): resolved — New theorems cascade_of_gt and levels_eq_empty_of_gt (gate-printed): with ∀ τ, v τ ≤ L every level above L is empty at all times. I checked the proof idea: merge k < v τ only writes levels k, k+1 ≤ v τ ≤ L. Together with pool_card_le this bounds the whole pool; the docstring of pool_card_le states the hypothesis.

### Issue B3 (reviewer B, severity minor)
Location: MergeLoop.lean / Pool.P0053.capTo docstring
Problem: 'keep the M smallest (earliest-entered) members' presumes α's linear order is the entry order. The schedule section has no entry-time function, so 'earliest-entered' is a convention the user must enforce (as Monotone e does in the merge section). Wording only.
Author (round 1): [fixed] capTo's docstring and PR.md now say that it keeps the M smallest members in α's linear order. These are the earliest members only if the user orders α by entry time (as Monotone e does in the merge part). The schedule has no entry-time function of its own.
Reviewer A (round 1): resolved — The capTo docstring now says it keeps the M smallest members in α's order, and that these are the earliest only if α is ordered by entry time. That is accurate.
Reviewer B (round 1): resolved — The capTo docstring now says 'M smallest members in the linear order of α', earliest only if α is ordered by entry (checked line 297).
Reviewer C (round 1): resolved — capTo's docstring and the module doc now say 'M smallest members in the linear order of α', earliest only if α is ordered by entry time.

### Issue B4 (reviewer B, severity minor)
Location: PR.md, 'Why it matters' (last sentence)
Problem: 'C4 only needs to union-bound loop12_card_le_whp over its merge calls and apply no_truncation' understates what C4 must still do. It needs the fresh-coin/conditioning lemma (P0045's C2) to apply a per-call bound to adaptively determined inputs, and it must verify P0040's hypotheses (hQ, hties with m₃, losses in [0,Bc], Bc·t₁ ≤ 2^(K−1)) for every merge input. Suggest 'needs, in addition to C2 and P0040's hypotheses on each merge input, ...'.
Author (round 1): [fixed] Same fix as A1: the sentence now lists the obligations, including C2 (conditioning on adaptive inputs) and P0040's hypotheses (hQ, hties with m₃, losses in [0,Bc], Bc·t₁ ≤ 2^(K−1)) for every merge input.
Reviewer A (round 1): resolved — Duplicate of A1. It is resolved by the same explicit list of obligations, which includes C2 and P0040's hypotheses (hQ, hties, losses in [0,Bc], Bc·t₁ ≤ 2^(K−1)).
Reviewer B (round 1): resolved — Same fix as A1.
Reviewer C (round 1): resolved — Same fix as A1 (explicit list of obligations including C2 and P0040's hypotheses per merge input).

### Issue B5 (reviewer B, severity minor)
Location: MergeLoop.lean / Pool.P0053.pool_card_le; PR.md 'memory bound holds on every execution path'
Problem: levels_card_le bounds each level by M on every path, but the total memory bound pool_card_le covers only levels 0..L. Nothing ties L to the cascade depth v τ, so with v τ > L, experts can occupy uncounted levels. A total-memory statement needs a hypothesis v τ ≤ L (stated or added).
Author (round 1): [fixed] Same fix as B2: new theorem Pool.P0053.levels_eq_empty_of_gt (v τ ≤ L for all τ implies levels above L are empty), and the documentation of pool_card_le states the hypothesis needed for a whole-pool bound.
Reviewer A (round 1): resolved — Duplicate of B2. levels_eq_empty_of_gt supplies the missing depth hypothesis v τ ≤ L for a whole-pool memory bound, and the docs state it.
Reviewer B (round 1): resolved — Same fix as B2: levels_eq_empty_of_gt plus the documented hypothesis v τ ≤ L.
Reviewer C (round 1): resolved — Same fix as B2: levels_eq_empty_of_gt is a correct, kernel-checked depth bound under v τ ≤ L.

### Issue B6 (reviewer B, severity minor)
Location: MergeLoop.lean / capTo docstring; PR.md 'keeps the M earliest members'
Problem: capTo keeps the M smallest elements in α's linear order. 'Earliest' holds only if that order is the entry order. The schedule section has no entry-time function, so this is a user convention (Monotone e in the merge part assumes the same).
Author (round 1): [fixed] Same fix as B3: the wording in capTo's docstring, the module doc and PR.md is changed from 'earliest' to 'smallest in the order of α', with the convention stated explicitly.
Reviewer A (round 1): resolved — Duplicate of B3. The wording is changed to 'smallest in the order of α', with the convention stated.
Reviewer B (round 1): resolved — Same fix as B3; wording corrected in the docstring and the module doc.
Reviewer C (round 1): resolved — Same fix as B3: wording changed to 'smallest in the order of α' with the convention stated.

### Issue B7 (reviewer B, severity minor)
Location: MergeLoop.lean / loop12_card_le_whp documentation
Problem: The failure bound is below 1 only when pm ≳ (K+1)log|W₀|, which forces thr ≳ 256K³ log|W₀|. The shrink statement is informative only for pools larger than that (inherited from P0040). Worth stating so users do not expect it to bite for small pools.
Author (round 1): [fixed] Same fix as B1: the regime is now stated in the loop12_card_le_whp docstring and in PR.md.
Reviewer A (round 1): resolved — Duplicate of B1. The regime is now documented in the loop12_card_le_whp docstring.
Reviewer B (round 1): resolved — Same fix as B1.
Reviewer C (round 1): resolved — Same fix as B1: regime stated in the docstring.


## Panel 1 (first): final votes
- Reviewer A: accept — All statements mean what the description says and are non-vacuous in the intended polylog regime. The loop law is the correct fresh-filter recursion, the union bound and the 12K-iteration shrink follow P0040 faithfully, and the cap is a hard per-level bound on every path. no_truncation is correct and satisfiable. Every issue was minor (wording or documentation) and is fixed. The new levels_eq_empty_of_gt closes the whole-pool memory gap under v τ ≤ L. No evidence of a defect was filed.
- Reviewer B: accept — The Lean correctly formalizes the fixed-length merge loop (fresh filters, union bound, 12K-iteration shrink to max(thr,|W₀|/4) with failure depending only on |W₀|) and a capped level schedule with no_truncation. A new depth lemma, levels_eq_empty_of_gt, closes the whole-pool memory gap. All issues were minor documentation or scope points and have been fixed in the revision.
- Reviewer C: accept — The statements are correct, non-vacuous and match the description. All seven minor issues were wording or documentation gaps; they are fixed by docstring and PR.md changes and by a new kernel-checked depth bound (levels_eq_empty_of_gt), which I checked. No evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands