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
