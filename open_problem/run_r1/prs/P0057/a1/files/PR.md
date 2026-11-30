type: lemma
title: Peng–Rubinstein's multi-thread walk WITH inheritance (intervals may cross thread restarts): partition of [0,T), short intervals lie in bad epochs of the coarser thread (PR23 L4.18), and the Σ√|I| cost assembly
tags: walk, boosting, upper-bound, pool
depends: P0049

**What this is (limitations first).** A purely deterministic, combinatorial lemma about an abstract walk.
- It does not define any algorithm.
- It does not bound the number of bad epochs (that is PR23's Lemma 4.19, or a counting argument such as P0048 / P0045 C5).
- It says nothing about the regret on a covered interval, which comes from a cover certificate plus interval regret (e.g. P0025).

It is the inheritance version of P0049's walk. P0049 assumes (its `ev_le`) that a good interval of a finer thread
ends inside the enclosing coarser epoch, i.e. restarts **without** inheritance. Peng–Rubinstein's boosting
(arXiv:2303.01673, Algorithm 8) inherits pools at restarts, so a copy entering a fine thread can be covered after the
coarser boundary. Here such crossings are allowed, under one alignment hypothesis.

**Setting** (`Pool.P0057.Hyp`).
- Levels `r < R` (level 0 coarsest) with epoch lengths `B r > 0`, `B (r+1) ∣ B r`, and `B 0 ∣ T`.
- `t τ r : Option ℕ` is the cover time of a copy entering level `r` at the epoch start `τ` (`none` = bad epoch).
  For `t τ r = some e` the hypotheses are:
  - `lb`, `ub`, `edvd`: `τ + B r ≤ e ≤ T` and `B r ∣ e`;
  - `align`: if a boundary `m` of a coarser level `j < r` lies strictly inside `[τ, e)`, then `B j ∣ e`.
- Why `align` holds in PR23: a copy that survives the restart of its thread at `m` is inherited by the lowest thread
  with a new epoch at `m` (a level `≤ j`). Every later merge of that thread is at a multiple of `B j`.

**The walk** (`Pool.P0057.walk`, run from `(0,0)` with enough fuel in `Pool.P0057.theWalk`).
- At a covered point `(τ, r)` it records `[τ, e)` and jumps to `(e, canon e)`. Here `Pool.P0057.canon e` is the coarsest
  level whose grid contains `e`, i.e. PR23's `t(a) ⊕ 1` assigned to the lowest thread.
- At a bad point it descends to `(τ, r+1)`. At the finest level it records `[τ, τ + B r)` instead.

**Proved.**
- `Pool.P0057.theWalk_spec`:
  - the records are consecutive from 0 to T (`Pool.P0057.Chain`), and their lengths sum to T;
  - every record satisfies `Pool.P0057.RecOK`: a covered record carries `t start lvl = some stop`, a finest bad record
    has `t start (R-1) = none`, and `RecOK.short` says that a record shorter than `B j` lies inside a level-`j` epoch
    whose start `s` has `t s j = none`;
  - for every `j < R`, the records shorter than `B j` have total length ≤ `B j · nBad T B t j`, where
    `Pool.P0057.nBad` counts all bad level-`j` epochs. This is PR23's Lemma 4.18 for the inheritance walk.
- `Pool.P0057.sum_sqrt_le`:
  `Σ_I √|I| ≤ T/√(B 0) + Σ_{1 ≤ j < R} B (j−1)·nBad(j−1)/√(B j)`.
  With PR23's `B j = (T/n)/2^j` and `nBad ≤ Õ(n)` this is `Õ(√(nT))`, the assembly behind PR23's Lemma 4.21.
  Equivalently, the walk has Õ(n) intervals at each length scale (the claim of P0022 §1).
- The core is `Pool.P0057.walk_spec`, by induction on the fuel with the invariant `Pool.P0057.Inv` ("every coarser epoch
  containing the current point starts with a bad epoch"). The steps are `Pool.P0057.inv_descend`,
  `Pool.P0057.inv_cover` (this is where `align` is used) and `Pool.P0057.inv_finest`. The termination potential is
  `Pool.P0057.pot`.
- Generic list facts: `Pool.P0057.chain_sum_le` (disjoint consecutive intervals inside `[a,b)` have total length
  ≤ `b − a`), `Pool.P0057.sum_fiber` and `Pool.P0057.sum_filter_mono`.

**Tests** (`Tests.lean`).
- `Pool.P0057.Tests.hyp_example`: a two-level instance with a crossing interval. The copy entering level 1 at time 2 is
  covered at 8, across the level-0 boundary 4.
- `Pool.P0057.Tests.example_bound`: the conclusions instantiated on that instance.
- `Pool.P0057.Tests.not_hyp_bad_align` (negative control): with cover time 6, which is not a multiple of 4, `Hyp` fails.

**Why it matters.** PR23's √(nT) boosting needs this walk (with inheritance), and so does any K-query or
free-observation learner built on it (P0021 and P0027 then give Õ(n^{1/3}T^{2/3}) single-query). P0049's
no-inheritance walk would need a bad-epoch count for restarts that discard copies, which PR23's pool-growth argument
does not give.
