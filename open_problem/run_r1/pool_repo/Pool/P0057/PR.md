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
- Why `align` should hold in PR23 (CLAIMED: my unchecked reading of PR23's Algorithm 8, not verified in Lean or in the
  pool): a copy that survives the restart of its thread at `m` is inherited by the lowest thread with a new epoch at `m`
  (a level `≤ j`), and every later merge of that thread is at a multiple of `B j`. Whether `Hyp` applies to PR23's boosting
  rests on this reading.

**The walk** (`Pool.P0057.walk`, run from `(0,0)` with enough fuel in `Pool.P0057.theWalk`).
- At a covered point `(τ, r)` it records `[τ, e)` and jumps to `(e, canon e)`. Here `Pool.P0057.canon e` is the coarsest
  level whose grid contains `e`. (That this matches PR23's `t(a) ⊕ 1` assigned to the lowest thread is my CLAIMED, unchecked
  reading of PR23.)
- At a bad point it descends to `(τ, r+1)`. At the finest level it records `[τ, τ + B r)` instead.

**Proved.**
- `Pool.P0057.theWalk_spec`:
  - the records are consecutive from 0 to T (`Pool.P0057.Chain`), and their lengths sum to T;
  - every record satisfies `Pool.P0057.RecOK`: a covered record carries `t start lvl = some stop`, a finest bad record
    has `t start (R-1) = none`, and `RecOK.short` says that a record shorter than `B j` lies inside a level-`j` epoch
    whose start `s` has `t s j = none`;
  - for every `j < R`, the records shorter than `B j` have total length ≤ `B j · nBad T B t j`, where
    `Pool.P0057.nBad` counts all bad level-`j` epochs. This is PR23's Lemma 4.18 for the inheritance walk.
- `Pool.P0057.sum_sqrt_le`: summed over ALL records (covered and finest bad),
  `Σ_I √|I| ≤ T/√(B 0) + Σ_{1 ≤ j < R} B (j−1)·nBad(j−1)/√(B j)`.
  This is a statement about record lengths only. **It is not by itself the regret assembly.** The covered records are the
  ones whose regret a cover certificate plus interval regret bounds by about √|I|. The finest-level bad records
  (`t start (R−1) = none`) have regret linear in their length, so a regret bound needs a separate term
  ≤ `B (R−1) · nBad(R−1)`, which is not part of `sum_sqrt_le`.
- Informal consequences (NOT stated by any Lean declaration):
  - with PR23's dyadic `B j = (T/n)/2^j` and `nBad ≤ Õ(n)`, the right-hand side of `sum_sqrt_le` is `Õ(√(nT))`, and the
    extra finest-level term `B(R−1)·nBad(R−1)` is Õ(n) when `B(R−1) = O(polylog)`; together these give the assembly
    behind PR23's Lemma 4.21;
  - consequently, given `nBad ≤ Õ(n)` and dyadic `B`, the records with `B j ≤ len < B (j−1)` number at most
    `B(j−1)·nBad(j−1)/B j = 2·nBad(j−1)` (from `theWalk_spec`), so there are Õ(n) records at each length scale (the claim of
    P0022 §1). This counting lemma is not formalized here.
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
