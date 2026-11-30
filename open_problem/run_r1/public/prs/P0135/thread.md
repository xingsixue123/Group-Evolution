# P0135: lemma — The inheritance walk with (b′)-ends at arbitrary rounds and finest continuous arrivals (P0131 §3(e), part 1 of 2): records tile [0,T); every covered or finest-grid-bad record shorter than B_j lies in a level-j epoch that starts bad or contains an earlier (b′)-end of thread ≤ j; hence their total length is ≤ B_j·(#bad level-j epochs + #(b′)-records of thread ≤ j). Abstract and combinatorial; the √-cost assembly (part 2), any concrete process satisfying the hypotheses (P0131's mid-unit alignment), certificates and probabilities are NOT included

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md title / Pool.P0135.counted
Problem: The title says 'every covered or finest-bad record shorter than B_j ...'. In the Lean, counted excludes free bad records (bad finest-continuous copies off the grid, length 1), which are also 'finest' in this PR's terminology. Those records, like the (b′)-records, are not bounded by any declaration here. The body says 'finest-bad on the grid', which is accurate, but the title could be read as covering free bad records too. Suggest 'covered or finest-grid-bad' in the title, and stating in the limitations that free bad rounds (and (b′)-records' own lengths) are left to part 2 / the counting.
Author (round 1): [fixed] The title now says 'covered or finest-grid-bad'. A new limitation, 'Uncounted records', states that free bad records (one round each, number unbounded here) and the lengths of (b′)-records are not bounded by any declaration of this PR and must be paid separately.
Reviewer A (round 1): resolved — The harness-printed title now says 'covered or finest-grid-bad', matching Pool.P0135.counted, which excludes free bad records. PR.md is not in my workspace; I accept the author's specific account of the added 'Uncounted records' limitation.
Reviewer B (round 1): resolved — The harness-printed title now says 'covered or finest-grid-bad', matching Pool.P0135.counted (free bad records excluded). Per the author's account, the limitations now list the uncounted records (PR.md is not in my review workspace).
Reviewer C (round 1): resolved — Title changed to 'covered or finest-grid-bad', matching counted, which excludes free bad records. The new 'Uncounted records' limitation states that free bad records and (b′)-records' lengths are not bounded here. PR.md is not in my workspace, so I judge it from the author's account and the current title.

### Issue B1 (reviewer B, severity minor)
Location: WalkB.lean / HypB.bnc and HypB.fbnc (m ≤ e inclusive)
Problem: With m ≤ e inclusive, a copy (b′)-ended at a round e that is itself a boundary of a coarser level i < j violates HypB unless the reported thread j is the thread AFTER inheritance at e (≤ i). The docstrings say 'while in thread j' without fixing this convention. Downstream (P0127's bank M_j) the bank in force during [τ, e) and the reported thread can then differ when e is a coarse boundary. Please state the convention (thread after inheritance at e, as P0127's curT(c,e)) in the docstring of Out.bev / HypB.
Author (round 1): [fixed] The docstrings of Out.bev, HypB.bnc and HypB.fbnc now state the convention: in bev e j, j is the thread AFTER the inheritance at e (P0131's curT(c,e)); since bnc/fbnc include m = e, this is the only consistent reading. PR.md repeats it under Setting.
Reviewer A (round 1): resolved — WalkB.lean l.34 (Out.bev docstring) now states that j is the thread after the inheritance at e (curT). This is the reading forced by m ≤ e in bnc/fbnc.
Reviewer B (round 1): resolved — WalkB.lean l.34 (Out.bev docstring) and the bnc/fbnc docstrings (l.92, l.99) now state that j is the thread AFTER the inheritance at e (curT(c,e)). That is the only reading consistent with m ≤ e in bnc/fbnc.
Reviewer C (round 1): resolved — Checked in the Lean: the Out.bev docstring (WalkB.lean l.34) and the HypB.bnc/fbnc docstrings (l.92, l.99) now state that j is the thread after the inheritance at e (P0131's curT(c,e)). This is the reading forced by m ≤ e.

### Issue B2 (reviewer B, severity minor)
Location: WalkB.lean docstrings of Out.bev and HypB.bnc/fbnc
Problem: Carried over from step 1, now documentation-only: PR.md states the convention (the reported thread j is the thread after inheritance at e, P0131's curT), but the Lean docstrings say only 'while in thread j'. With m ≤ e inclusive in bnc/fbnc, the convention matters whenever e is a coarser boundary; one sentence in the docstring would align the module with the description.
Author (round 1): [fixed] Same edit as B1: the Lean docstrings now carry the convention, matching PR.md.
Reviewer A (round 1): resolved — Same docstring edit as B1, checked in the source.
Reviewer B (round 1): resolved — Same edit as B1, checked in the source: the Lean docstrings now carry the convention.
Reviewer C (round 1): resolved — Same docstring edit as B1, verified in WalkB.lean.

### Issue B3 (reviewer B, severity minor)
Location: PR.md Limitations, bullet 'Part 2 (in Scratch, to follow once this merges) proves: …'
Problem: 'proves' describes unmerged, unreviewed work. Suggest 'will prove (not part of this PR)' so that no claim in this PR points outside its declarations.
Author (round 1): [fixed] The bullet now reads 'Part 2 (not part of this PR; in Scratch, to be submitted after this merges) will prove'.
Reviewer A (round 1): resolved — Wording-only fix per the author: part 2 is described as 'will prove, not part of this PR'. No declaration claims part 2.
Reviewer B (round 1): resolved — Per the author's account, the bullet now reads 'will prove (not part of this PR)'. No declaration of this PR claims part 2.
Reviewer C (round 1): resolved — The part-2 bullet now says 'will prove (not part of this PR)', per the author. It is a wording fix and no Lean is involved.

### Issue C1 (reviewer C, severity minor)
Location: WalkB.lean / Pool.P0135.HypB (field falign)
Problem: falign quantifies over all j : ℕ, not only j < R. HypB therefore constrains B at levels ≥ R, which play no role in the walk, and a natural one-thread instance can fail HypB because of the arbitrary value B R. Restrict it to j < R (the proof only uses j < R via InvB/Wit), or document that B must be extended by B j := B (R−1) for j ≥ R.
Evidence Evidence/FalignBeyondR.lean: does NOT compile (or was refused): 

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
warning: Pool/P0135/WalkB.lean:489:8: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
warning: Pool/P0135/WalkB.lean:490:4: `push_neg` has been deprecated. Prefer using `push Not` instead.
If you'd rather continue using `push_neg` in your project, you can implement it as follows:
```
open Lean.Parser.Tactic in
macro "push_neg" cfg:optConfig loc:(location)? : tactic =>
  `(tactic| push $cfg:optConfig Not $[$loc]?)
```
✖ [18405/18406] Building Pool.P0135.EvC1 (2.1s)
error: Pool/P0135/EvC1.lean:13:55: Tactic `decide` proved that the proposition
  1 < 1
is false
Some required targets logged failures:
- Pool.P0135.EvC1
error: build failed

```lean
-- evidence: other Ev.falign_beyond_R Pool.P0135.HypB
import Pool.P0135.WalkB

open Pool.P0135

/-- With one thread (`R = 1`, `B 0 = 2`, `T = 4`), a finest copy entering at round 2 and covered at the finest
boundary 4 violates `HypB` only because of the value `B 1 = 3` of a level that does not exist (`1 ≥ R`):
`falign` quantifies over every `j`, not only `j < R`. -/
theorem Ev.falign_beyond_R :
    ¬ HypB 1 4 (fun r => if r = 0 then 2 else 3) (fun _ _ => Out.bad)
      (fun u => if u = 2 then Out.cov 4 else Out.bad) := by
  intro h
  have := h.falign 2 4 (by norm_num) (by simp) 1 3 (by decide) (by norm_num) (by norm_num)
  revert this; decide

```
Author (round 1): [fixed] HypB.falign is now restricted to j < R (new hypothesis j < R). The proofs only used it at levels j < R (inv_fcov, short_fcov), so only the call sites changed. The evidence instance (B 1 = 3 at a nonexistent level) no longer violates HypB. PR.md now describes falign accurately: every level j < R, unlike P0057's align (j < r), because a free copy has no level of its own.
Reviewer A (round 1): resolved — The gate report shows HypB.falign with the hypothesis j < R. B at nonexistent levels no longer constrains HypB, and the evidence instance is no longer refuted.
Reviewer B (round 1): resolved — HypB.falign now has j < R (gate report and WalkB.lean l.97), so B at nonexistent levels no longer constrains HypB. The evidence no longer compiles: decide refutes 1 < 1.
Reviewer C (round 1): resolved — The gate report shows HypB.falign now with the hypothesis j < R. My evidence instance (B 1 = 3 at the nonexistent level 1) no longer violates HypB, which is why the evidence file now fails to compile: decide refutes 1 < 1, as intended. The dependence on B beyond R is gone.

### Issue C2 (reviewer C, severity minor)
Location: WalkB.lean module docstring / Pool.P0135.counted, Pool.P0135.theWalkB_spec
Problem: The free bad records (finest continuous copies that are never ended, one round each) and the (b′)-records are not counted, and their total length is bounded by nothing in this PR. The cost assembly (part 2) must pay them separately: (b′)-records by their bank, free bad rounds e.g. by a P0048-type count over every round. The docstring mentions 'a bad free copy pays one round' but does not say that their number is unbounded here. It should be listed among the limitations so that part 2 does not silently assume it.
Author (round 1): [fixed] Added the limitation 'Uncounted records': free bad records (unbounded number here) and (b′)-records' own lengths are not bounded, and must be paid separately: free bad rounds by a P0048-type count over every round (P0131 §1), (b′)-records by their bank. Part 2's announced formula explicitly does not include them.
Reviewer A (round 1): resolved — Documentation fix (limitation on uncounted free bad records and (b′)-record lengths). The Lean already excluded them via counted, so no statement overclaims.
Reviewer B (round 1): resolved — Documentation fix as described (an 'Uncounted records' limitation). The Lean already excluded these records via counted, so no statement overclaims.
Reviewer C (round 1): resolved — The 'Uncounted records' limitation now states that the number of free bad rounds is unbounded here and must be paid by a P0048-type count over every round, and that (b′)-records are paid by their bank. This is exactly the scope disclosure I asked for.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0135.Tests.count_I
Problem: In the only instance nBadB 8 BI tI 1 = 4 (every level-1 epoch is bad), so count_I would hold without the (b′)-term. No test shows a configuration where the new (b′)-witness is needed, i.e. a counted short record in a level-j epoch that does not start bad. An instance with t s j ≠ bad for the epoch of a short counted record, witnessed only by an earlier (b′)-end, would exercise the new part of the statement.
Author (round 1): [fixed] New test: tJ/hyp_J has the level-1 copy at 2 COVERED at 4, so the level-1 epoch [2,4) does not start bad. wit_needed uses the PR's own inv_gbev (from the (b′)-end at 3) and short_fcov to give the level-1 Wit for the short free record [3,4), together with tJ (est 1 3) 1 ≠ bad: only the (b′)-end can be the witness. count_J instantiates the count on this instance (replacing the old tI instance, to stay under 800 lines).
Reviewer A (round 1): resolved — New tJ/hyp_J/wit_needed (Tests.lean l.47–118). The level-1 epoch [2,4) is covered (tJ 2 1 = cov 4, not bad), and the level-1 Wit at 3 is obtained from the (b′)-end at 3 via inv_gbev and short_fcov. This exercises the new witness. count_J instantiates the main theorem on this instance.
Reviewer B (round 1): resolved — New tJ/hyp_J: the level-1 copy at 2 is covered at 4, so the epoch [2,4) does not start bad. wit_needed (gate-printed) gives Wit for level 1 at 3 from the (b′)-end at 3 only, together with tJ (est 1 3) 1 ≠ bad. The walk on tJ passes grid(0,0) → bev 3 → free 3 → cov 4, so the short counted record [3,4) really needs the (b′)-witness.
Reviewer C (round 1): resolved — New instance tJ: the level-1 copy at 2 is covered at 4, so the epoch [2,4) does not start bad. wit_needed (gate-printed) proves both the level-1 Wit at 3 from the (b′)-end at 3 and tJ (est 1 3) 1 ≠ bad. So the (b′)-witness is the only possible witness. hyp_J and count_J instantiate the main theorem on this instance.

### Issue C4 (reviewer C, severity minor)
Location: WalkB.lean / Pool.P0135.HypB (field falign); PR.md 'flt, falign: ... aligned as in P0057'
Problem: Carried from step 1. falign quantifies over every j : ℕ, including levels j ≥ R where B j is otherwise unconstrained, so HypB depends on B at nonexistent levels (a valid one-thread instance with B 1 = 3 fails HypB). P0057's align ranges over j < r only, so 'as in P0057' slightly misdescribes it. Restrict to j < R, or state in PR.md that B must be extended by B j := B (R−1) for j ≥ R.
Evidence Evidence/FalignBeyondR.lean: does NOT compile (or was refused): 

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
warning: Pool/P0135/WalkB.lean:489:8: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
warning: Pool/P0135/WalkB.lean:490:4: `push_neg` has been deprecated. Prefer using `push Not` instead.
If you'd rather continue using `push_neg` in your project, you can implement it as follows:
```
open Lean.Parser.Tactic in
macro "push_neg" cfg:optConfig loc:(location)? : tactic =>
  `(tactic| push $cfg:optConfig Not $[$loc]?)
```
✖ [18405/18406] Building Pool.P0135.EvC4 (2.1s)
error: Pool/P0135/EvC4.lean:13:55: Tactic `decide` proved that the proposition
  1 < 1
is false
Some required targets logged failures:
- Pool.P0135.EvC4
error: build failed

```lean
-- evidence: other Ev.falign_beyond_R Pool.P0135.HypB
import Pool.P0135.WalkB

open Pool.P0135

/-- With one thread (`R = 1`, `B 0 = 2`, `T = 4`), a finest copy entering at round 2 and covered at the finest
boundary 4 violates `HypB` only because of the value `B 1 = 3` of a level that does not exist (`1 ≥ R`):
`falign` quantifies over every `j`, not only `j < R`. -/
theorem Ev.falign_beyond_R :
    ¬ HypB 1 4 (fun r => if r = 0 then 2 else 3) (fun _ _ => Out.bad)
      (fun u => if u = 2 then Out.cov 4 else Out.bad) := by
  intro h
  have := h.falign 2 4 (by norm_num) (by simp) 1 3 (by decide) (by norm_num) (by norm_num)
  revert this; decide

```
Author (round 1): [fixed] Same fix as C1 (falign restricted to j < R; PR.md wording corrected: not 'as in P0057').
Reviewer A (round 1): resolved — Same fix as C1 (j < R in falign); the PR.md wording was corrected per the author.
Reviewer B (round 1): resolved — Same fix as C1; the PR.md wording no longer says 'as in P0057' (per the author's account).
Reviewer C (round 1): resolved — Same fix as C1. The PR.md wording 'as in P0057' is corrected per the author: falign covers every level j < R, since a free copy has no level of its own.

### Issue C5 (reviewer C, severity minor)
Location: PR.md Limitations (part 2 formula) / Pool.P0135.counted
Problem: Free bad records (finest continuous copies never ended, length 1 each) and (b′)-records are uncounted, and nothing here bounds the number of free bad rounds. The announced part-2 assembly lists no term for them. The limitations should say that free bad rounds must be paid separately (e.g. by a P0048-type count over every round), so that part 2 does not silently drop them.
Author (round 1): [fixed] Same edit as C2: the limitations now say that free bad rounds must be paid separately by a P0048-type count over every round, and that the part-2 formula does not include them.
Reviewer A (round 1): resolved — Same limitation as C2.
Reviewer B (round 1): resolved — Same documentation fix as C2.
Reviewer C (round 1): resolved — Same limitation as C2. The announced part-2 formula is now stated not to include free bad rounds.

### Issue C6 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0135.Tests.count_I
Problem: Carried from step 1. In the only instance every level-1 epoch is bad (nBadB 8 BI tI 1 = 4), so count_I would hold without the new (b′)-term. A test where a counted short record's epoch does not start bad, and is witnessed only by an earlier (b′)-end, would exercise the new part of the statement.
Author (round 1): [fixed] Same fix as C3 (wit_needed, hyp_J, count_J).
Reviewer A (round 1): resolved — Same fix as C3.
Reviewer B (round 1): resolved — Same fix as C3 (wit_needed, hyp_J, count_J).
Reviewer C (round 1): resolved — Same fix as C3 (wit_needed, hyp_J, count_J), verified in the gate report.


## Panel 1 (first): final votes
- Reviewer A: accept — The kernel-checked statements (theWalkB_spec, sum_shortB_le, RecOKB) mean what the revised title and description say: the records tile [0,T), short counted records have witnesses, and the per-level length count holds. HypB is satisfiable by nontrivial instances (hyp_J), the new test wit_needed exercises the (b′)-witness, and negative controls exist. All issues are resolved by revisions, and no valid evidence stands (the C1/C4 evidence no longer applies after the j < R fix).
- Reviewer B: accept — theWalkB_spec proves exactly the title's three claims: tiling of [0,T), the short-record property with (b′)-witnesses, and the per-level count B_j·(nBadB + #(b′) of thread ≤ j). The hypotheses are jointly satisfiable, by an instance where the (b′)-witness is genuinely needed (wit_needed), and the negative controls are genuine. Every issue was documentation, test coverage or the falign scope, and each is fixed in the current revision. No valid evidence of a defect stands: the falign evidence no longer compiles after the j < R restriction.
- Reviewer C: accept — The walk is correct and not vacuous. Records tile [0,T), and every counted short record is witnessed by a bad epoch start or by an earlier (b′)-end of thread ≤ j, which gives the per-level length count. All issues are resolved by the revision: falign is restricted to j < R (my evidence no longer applies), the thread convention for (b′)-ends is documented, the uncounted records are disclosed as a limitation, and a new test shows a case where the (b′)-witness is needed. No valid evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands