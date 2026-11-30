type: lemma
title: Cover locality (P0045 C7, part a): P0030 covers, P0042 merge iterations and P0052's sub-pool process read the cover data only through interval losses between breakpoints (entry epochs of pool copies and the current epoch), so a machine needs only O(|pool|²) stored numbers
tags: infrastructure, pool, machine, merge
depends: P0030, P0042, P0052

**Limitations first.** Deterministic congruence lemmas only. No machine is defined here; this is the first piece of
P0045's component C7 (the finite-state encoding), which I am doing as the author of P0051.

**Why.** P0052's process takes the cover data `C : ι → ℕ → ℝ` (cumulative epoch losses of every copy at every
epoch) as a fixed function. A machine with polylogarithmic memory cannot store it. It can store, for each pool copy
`c`, its losses since the entry epochs of the other pool copies, which is O(|pool|²) numbers. These lemmas show that
this is enough. A merge from a pool `Q` at epoch `t` gives the same result for any two cover data that agree on the
interval losses of `Q`'s copies between `Q`'s breakpoints (entry epochs of `Q` and `t`), from each copy's entry on.

**Proved** (`Pool/P0068/Locality.lean`):
- `Pool.P0068.AgreeOn E C C' Q S :⇔ ∀ f ∈ Q, ∀ e₁ e₂ ∈ S, E f ≤ e₁ → Lint C f e₁ e₂ = Lint C' f e₁ e₂`.
- `Pool.P0068.bp E t Q = {t} ∪ {E g | g ∈ Q}`.
- `AgreeOn.mono`, `AgreeOn.mono_set`, `bp_mono`: monotonicity in the pool and in the set of points.
- `Pool.P0068.pieceSum_congr`: if every chain member's entry epoch and `t` are in `S`, and `C, C'` agree on `F`
  over `S`, then P0030's `pieceSum` of any `ChainOK` chain of `F`-members started at a point of `S` is the same for
  `C` and `C'`.
- `Pool.P0068.covered_congr`: under the same hypotheses, plus `E j ∈ S` and equal `Lint · j (E j) t`, P0030's
  `Covered E C t θ F j len ↔ Covered E C' t θ F j len`.
- `Pool.P0068.filterRound_congr`: for `F ⊆ Q` and `AgreeOn E C C' Q (bp E t Q)`, P0030's
  `filterRound E C t θ Q F len` is the same for `C` and `C'`.
- `Pool.P0068.mstep_congr`: the same for P0042's `mstep`.
- `Pool.P0068.iter_congr`: `K` merge iterations from `Q` (P0042's `iter (mstep …) Q K φ`) are the same for `C` and
  `C'` when they agree on `Q`'s breakpoints. Intermediate pools are subsets of `Q` (P0042 `iter_sub`).
- `Pool.P0068.pools_congr`: if `Lint C c e₁ e₂ = Lint C' c e₁ e₂` whenever `E c ≤ e₁`, then P0052's
  `pools E C θ R K lev ωs φ a` equals `pools E C' θ R K lev ωs φ a` for every `a`.

**How it is used (next part of C7, not done here).** The K-query machine stores, for each pool copy `c` and each
pool copy `g`, the loss of `c`'s arm since `g`'s entry. It defines from these numbers a cover function that agrees
with the true cumulative losses on the pool's breakpoints, so by `iter_congr` its merges are exactly P0052's merges.
