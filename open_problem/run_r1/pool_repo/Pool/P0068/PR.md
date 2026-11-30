type: lemma
title: Cover locality (P0045 C7, part a): P0030 covers, P0042 merge iterations and P0052's sub-pool process are determined by the interval losses of each merge input's copies between that input's breakpoints; the O(|pool|²)-number machine encoding is NOT done here
tags: infrastructure, pool, machine, merge
depends: P0030, P0042, P0052

**Limitations first.** Deterministic congruence lemmas only. No machine is defined and no storage bound is proved
here. The claim "a machine needs only O(|pool|²) stored numbers" is the *intended consequence* for the next part of
C7 (maintaining these interval losses as epochs pass and copies enter and leave); it is not a Lean statement. This is
the first piece of P0045's component C7 (the finite-state encoding).

**Why.** P0052's process takes the cover data `C : ι → ℕ → ℝ` (cumulative epoch losses of every copy at every
epoch) as a fixed function. A machine with polylogarithmic memory cannot store it. It can store, for each pool copy
`c`, its losses since the entry epochs of the other pool copies, which is O(|pool|²) numbers. These lemmas show that
the process reads nothing else: a merge from a pool `Q` at epoch `t` gives the same result for any two cover data
that agree on the interval losses `[e₁, e₂]` (`E f ≤ e₁ ≤ e₂`) of `Q`'s copies between `Q`'s breakpoints (entry
epochs of `Q` and `t`), and the whole process is determined by these values at its actual merge inputs
(`pools_congr_bp`).

**Proved** (`Pool/P0068/Locality.lean`):
- `Pool.P0068.AgreeOn E C C' Q S :⇔ ∀ f ∈ Q, ∀ e₁ e₂ ∈ S, E f ≤ e₁ → e₁ ≤ e₂ → Lint C f e₁ e₂ = Lint C' f e₁ e₂`.
- `Pool.P0068.bp E t Q = {t} ∪ {E g | g ∈ Q}`.
- `AgreeOn.mono`, `AgreeOn.mono_set`, `bp_mono`: monotonicity in the pool and in the set of points.
- `Pool.P0068.pieceSum_congr`: if every chain member's entry epoch and `t` are in `S`, and `C, C'` agree on `F`
  over `S`, then P0030's `pieceSum` of any `ChainOK` chain of `F`-members started at a point of `S` is the same for
  `C` and `C'`.
- `Pool.P0068.chainOK_le`: a valid chain starts no later than `t`.
- `Pool.P0068.covered_congr`: under the same hypotheses, plus `E j ∈ S` and (if `E j ≤ t`) equal
  `Lint · j (E j) t`, P0030's `Covered E C t θ F j len ↔ Covered E C' t θ F j len`.
- `Pool.P0068.filterRound_congr`: for `F ⊆ Q` and `AgreeOn E C C' Q (bp E t Q)`, P0030's
  `filterRound E C t θ Q F len` is the same for `C` and `C'`.
- `Pool.P0068.mstep_congr`: the same for P0042's `mstep`.
- `Pool.P0068.iter_congr`: `K` merge iterations from `Q` (P0042's `iter (mstep …) Q K φ`) are the same for `C` and
  `C'` when they agree on `Q`'s breakpoints. Intermediate pools are subsets of `Q` (P0042 `iter_sub`).
- `Pool.P0068.mergeUpTo_congr_bp`: one sweep of merges at the end of epoch `a` is the same for `C` and `C'` if they
  agree on the breakpoints (at time `a+1`) of every merge input of the sweep (inputs computed with `C`, via P0052's
  `stage`).
- `Pool.P0068.pools_congr_bp` (**process-level breakpoint locality**): if, at every merge that happens in the run
  with `C` (`ℓ ≤ lev a`), `AgreeOn E C C' X (bp E (a+1) X)` holds for that merge's input
  `X = beforeMerge … a ℓ (ℓ+1) ∪ beforeMerge … a ℓ ℓ` (P0052), then `pools E C … a = pools E C' … a` for every `a`.
- `Pool.P0068.pools_congr` (corollary): agreement of `Lint C c e₁ e₂` and `Lint C' c e₁ e₂` for all `c` and all
  `E c ≤ e₁ ≤ e₂` suffices.
- `Pool.P0068.sinceEntry`, `Pool.P0068.pools_sinceEntry`: the truncated representation "0 up to entry, then cumulative
  loss minus its value at entry" gives the same sub-pools as the true cumulative losses.

**How it is used (next part of C7, not done here).** The K-query machine stores, for each pool copy `c` and each
pool copy `g`, the loss of `c`'s arm since `g`'s entry. It defines from these numbers a cover function that agrees
with the true cumulative losses on each merge input's breakpoints, so by `pools_congr_bp` its sub-pools are exactly
P0052's. Maintaining the stored numbers under entries, evictions and the passage of epochs, and counting them, is
that next part.
