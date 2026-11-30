type: lemma
title: The inheritance walk with (b′)-ends at arbitrary rounds and finest continuous arrivals (P0131 §3(e), part 1 of 2): records tile [0,T); every covered or finest-grid-bad record shorter than B_j lies in a level-j epoch that starts bad or contains an earlier (b′)-end of thread ≤ j; hence their total length is ≤ B_j·(#bad level-j epochs + #(b′)-records of thread ≤ j). Abstract and combinatorial; the √-cost assembly (part 2), any concrete process satisfying the hypotheses (P0131's mid-unit alignment), certificates and probabilities are NOT included
tags: walk, upper-bound, probes, boosting
depends: P0057, P0131, P0127, P0086

**Limitations first.**
- Purely deterministic and combinatorial, like P0057. It defines no algorithm. The outcome functions `t` and `g` are
  abstract.
- No concrete process is shown to satisfy `HypB`. P0131 §3 claims that P0065-type threads do, including the mid-unit
  alignment of finest continuous arrivals (an unformalized extension of P0065's `removal_hyp`). That claim is not
  proved here.
- **Uncounted records.** Two kinds of records are not bounded by any declaration here:
  - free bad records: a finest continuous copy that is never ended pays one round each, and their number is
    unbounded in this PR;
  - (b′)-records: their own lengths.

  A cost assembly must pay them separately: free bad rounds e.g. by a P0048-type count over every round (P0131 §1),
  and (b′)-records by their bank (P0127/P0131). Part 2's formula below does **not** include them.
- This is part 1 of P0131 §3(e). It proves (i) tiling, (ii) the short-record property, and the per-level length count.
  Part 2 (not part of this PR; in Scratch, to be submitted after this merges) will prove:
  - the count of records shorter than the finest epoch;
  - the cost assembly `Σ√|I| ≤ T/√B₀ + Σ_j B_{j−1}K_{j−1}/√B_j + K_{R−1}√B_{R−1}` with `K_j = nBad_j + #(b′)_{≤ j}`.
- Escaped records need no special treatment here. The walk simply continues at every record's end with P0057's rule
  (`canon`), and the proof shows this keeps a weaker invariant. That invariant suffices for the count.

**Why.** P0131 §3(e) reduced the open step O1 of P0127's repair to "a new Lean walk, with the three outcomes and the
mini-walk", which must prove tiling and P0057's RecOK.short-type property for covered records. This PR is that walk.

**A simplification over P0131's mini-walk.** P0131 restricts the walk after a (b′)-end at `e` to levels `> j*` until
the next level-`j*` boundary `b`. That restriction is automatic. No point in `(e, b)` is a multiple of `B_{j*}`, so
`canon` there is already `> j*`. So the walk here is P0057's walk plus two rules:
- a (b′)-end is recorded and the walk continues at its end (on the grid via `canon`, or "free" if the end is off the
  finest grid);
- off the grid, the walk uses the finest continuous copy entering at that round. A bad one pays one round.

**Setting** (`Pool/P0135/WalkB.lean`).
- `Pool.P0135.Out`: `cov e`, `bev e j`, `bad`.
- `t τ r` is the outcome of the copy entering level `r` at boundary `τ`. `g u` is the outcome of the finest continuous
  copy entering at round `u`.
- `Pool.P0135.HypB` contains:
  - P0057's hypotheses for covered grid copies: `lb`, `ub`, `edvd`, `align`;
  - `blt`, `bnc`: a (b′)-ended grid copy has `τ < e ≤ T` and thread `j ≤ r`, and crosses no boundary of a level `< j`
    in `(τ, e]`. These are P0131's convention: `curT` includes the inheritance at `e`, and threads only coarsen;
  - `flt`, `falign`: a free covered copy ends at a finest boundary `e ≤ T`, and if it crosses a boundary of a level
    `j < R` then `B j ∣ e`. Unlike P0057's `align` (levels `j < r`), every level `j < R` is included, because a free
    copy has no level of its own;
  - `fblt`, `fbnc`: a free (b′)-ended copy crosses no boundary of a level `< j`.
  - Convention (docstrings of `Out.bev`, `bnc`, `fbnc`): in `bev e j`, `j` is the copy's thread **after** the
    inheritance at `e` (P0131's `curT(c, e)`). Since `bnc`/`fbnc` include `m = e`, a (b′)-end at a coarser boundary
    reports the coarser thread.
- `Pool.P0135.walkB`, `Pool.P0135.theWalkB` (enough fuel).
- `Pool.P0135.RecOKB`: the record matches its outcome (start, stop, level, grid/free source). Moreover a **counted** record
  (`Pool.P0135.counted`: covered, or finest-bad on the grid) shorter than `B j` satisfies `Pool.P0135.Wit` at its start
  and ends within its level-`j` epoch.
- `Pool.P0135.Wit t B W j u`: the level-`j` epoch of `u` starts bad (`t (est j u) j = bad`), or contains a point `p` of
  `W` with `est j u < p ≤ u` and thread `≤ j`. Here `W` = the walk's own (b′)-ends (`Pool.P0135.IsBevEnd`).

**Proved.**
- Invariant steps: `Pool.P0135.inv_gcov`, `Pool.P0135.inv_gbev`, `Pool.P0135.inv_gdescend`, `Pool.P0135.inv_gfinest`,
  `Pool.P0135.inv_fcov`, `Pool.P0135.inv_fbev` and `Pool.P0135.inv_fbad`, via `Pool.P0135.inv_next` and the epoch-transfer lemmas
  `Pool.P0135.est_eq_of_nob`, `Pool.P0135.Wit.transfer` and `Pool.P0135.Wit.ofEnd`.
- `Pool.P0135.short_gcov`, `Pool.P0135.short_gfinest`, `Pool.P0135.short_fcov`.
- `Pool.P0135.walkB_spec`, by induction on the fuel with the potential `Pool.P0135.potB`.
- `Pool.P0135.sum_shortB_le` and **`Pool.P0135.theWalkB_spec`**:
  - `Pool.P0135.ChainB T 0 (theWalkB …)`;
  - every record satisfies `RecOKB` with witnesses among the walk's (b′)-ends;
  - the lengths sum to `T`;
  - for every `j < R`, the counted records shorter than `B j` have total length
    `≤ B j · (Pool.P0135.nBadB T B t j + (theWalkB …).countP (Pool.P0135.bevLe j))`.

**How it is used (CLAIMED, P0127/P0131).** Each (b′)-record of thread `j*` adds `B_j` to the length budget of every
level `j ≥ j*`. In the cost (part 2) that is `Σ_{j ≥ j*} B_j/√B_{j+1}`-type terms per (b′)-record, which is what P0127's
bank `M_{j*}` pays. The bad-epoch part is P0057/P0086's.

**Tests** (`Pool/P0135/Tests.lean`).
- `hyp_J`: `HypB` holds on a two-level instance (`B = 4, 2`, `T = 8`) where:
  - a level-0 copy is (b′)-ended at round 3 (thread 0);
  - the level-1 copy at 2 is covered at 4, so the level-1 epoch `[2, 4)` does not start bad;
  - the finest continuous copy at 3 is covered at 4.
- `count_J`: the count instantiated on it.
- **The (b′)-witness is needed** (`tJ`, `hyp_J`, `wit_needed`): the level-1 epoch `[2, 4)` starts with a covered copy,
  not a bad one. Using the PR's own `inv_gbev` and `short_fcov`, the short free record `[3, 4)` after the (b′)-end at
  3 gets its level-1 witness, which can only be that (b′)-end.
- **Negative controls**:
  - `not_hyp_thread`: a (b′)-end with thread `1 > r = 0` violates `HypB`;
  - `not_hyp_cross`: a free covered copy crossing the level-0 boundary 4 and ending at 6 violates `falign`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
