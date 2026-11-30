# P0113: lemma — The threaded K-query machine (P0104) runs P0065's threaded pool process with P0089's dyadic Hedge: on every coin path whose start pools fit in Ns, its state after day a has P0065's start pools (exact cumulative losses), the true pairwise interval losses and P0096's integer Hedge state; its expected loss on day a+1 equals P0089's palgLoss at round a when the pool is nonempty

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: The threaded K-query machine (P0104) runs P0065's threaded pool process with P0089's dyadic Hedge: on every coin path whose start pools fit in Ns, its state after day a has P0065's start pools (exact cumulative losses), the true pairwise interval losses and P0096's integer Hedge state; its expected loss on day a+1 equals P0089's palgLoss at round a when the pool is nonempty
tags: machine, correspondence, boosting, upper-bound
depends: P0104, P0096, P0089, P0065, P0068, P0078, P0064, P0063, P0019

**Limitations first.**
- **Deterministic and pathwise.** There is no probability and no coin-law bridge (follow-up). No regret bound.
- **Good paths only.** `run_inv` assumes that every ideal start pool up to unit `a` has at most `Ns` copies.
  Otherwise the machine's `validate` resets the state.
- **K-query, clocked**, as in P0104. Integer (binary) losses.
- **The regime `Hyp p NE`** is an explicit hypothesis structure: `0 < D`, `0 < Lv`, `lev r a + 1 < Lv`,
  `NE ≤ 2^L`, `NE ≤ TT`, `NE ≤ NN`, `NE·(η/δ + 1/2) ≤ MM`, `0 ≤ η`, `0 < δ`. The test `not_hyp_five` checks that
  the horizon constraint really bites.

**Why.** P0104 defines the machine. This PR proves that it computes what P0091 (expected regret of P0065's process)
and P0089/P0096 (the learner) analyse. With the coin-law bridge, it gives a regret bound for a concrete machine.

**Proved** (`Pool/P0113/Corr.lean`). Notation: unit `a` = day `a+1`, coin path `zz`, loss sequence `ℓs`.
- The ideal process.
  - `Pool.P0113.lvU`, `Pool.P0113.cuT`: unit losses.
  - `Pool.P0113.ωsT`, `Pool.P0113.φT`: the coins read by the process. Copy `c` is sampled by the coin of day `E c`;
    merges at the end of unit `a` read the coin of day `a+1`.
  - `Pool.P0113.TP` (P0065's `tpools`, cover data `cumL cuT`), `Pool.P0113.SP` (its start pools),
    `Pool.P0113.presentT`.
  - Lemmas: `Pool.P0113.SP_ok`, `Pool.P0113.SP_inRange`, `Pool.P0113.SP_E_le`, `Pool.P0113.startPools_ωz`,
    `Pool.P0113.TP_succ`.
  - `Pool.P0113.E_of_new`: a copy present at `a+1` but not at `a` entered at `a+1`.
- The ideal Hedge.
  - `Pool.P0113.Sp`, `Pool.P0113.awT` (P0089's `specAw`), `Pool.P0113.bT`, `Pool.P0113.stH` (P0096's `st`).
  - `Pool.P0113.bstart`, `Pool.P0113.spec`, `Pool.P0113.eq_bstart`.
  - `Pool.P0113.awT_iff`: awake specialists are exactly `spec c l a` for present `c`.
  - **`Pool.P0113.sum_awake`**: a sum over awake specialists is a sum over pairs (present copy, level).
- The invariant `Pool.P0113.Inv a x`:
  - the stored sub-pools are `SP a`;
  - for pool copies with `E c ≤ E d`, `table c d = Σ_{w∈[E d, a)} loss_w(c)`;
  - for present `c` and level `l`, the Hedge data `(hN, hM)` equal `stH a (spec c l a)`.

  The regime is `Pool.P0113.Hyp`, with `Pool.P0113.mem_U_of_inv`.
- Steps.
  - **`Pool.P0113.pools_step`**: the machine's merges (cover data rebuilt from the table, P0104 `agreeOn_Cm`), with
    inheritance and sampling, give `SP (a+1)`. This uses P0078 `mergeUpTo_congrC` and
    `Pool.P0104.mergeUpTo_congr_time`.
  - `Pool.P0113.kM_eq`: the machine's grid increment is P0096's `kinc`.
  - `Pool.P0113.stH_cont` and `Pool.P0113.stH_reset`: a specialist whose copy stays and whose block continues
    updates; a fresh one (new copy or new block) is `(0,0)`. No `NoRewake` hypothesis is needed.
  - `Pool.P0113.bstart_succ`, `Pool.P0113.bstart_self`, `Pool.P0113.spec_cont`.
  - **`Pool.P0113.inv_step`**: under `Hyp`, if `a+1 < NE`, `Inv a` holds and `SP (a+1)` has at most `Ns` copies,
    then the next state satisfies `Inv (a+1)`. The caps are never hit, by P0096 `st_bounds`. Base case:
    `Pool.P0113.inv_zero`.
- **`Pool.P0113.run_inv`**: the run `Pool.P0113.runZ` (the machine driven by `zz`) satisfies `Inv a` after day `a`,
  for every `a < NE` such that all start pools up to `a` fit.
- `Pool.P0113.runZ_eq_runFin`: `runZ … t` equals P0064's realized run `(mach p hps hq).runFin ℓs t (fun j => zz j)`,
  so P0064's coin-weighted identities (`E_stateDist`, `expLoss_eq`) apply to `runZ` in the coin-law follow-up.
- `Pool.P0113.E_playL` and **`Pool.P0113.dayLoss_eq`**: on such a unit with a nonempty pool,
  `E[loss of day a+1] = P0089.palgLoss 1 η (awT) (specLoss cuT) (P0096.ρM …) a`.

**Tests** (`Pool/P0113/Tests.lean`), on P0104's instance `prmEx`.
- `hyp_example`.
- `not_hyp_five` (negative control).
- `SP_allFalse`.
- `inv_allFalse`: `run_inv` applied on a concrete path (all-false coins). This is only a **trivial-case check**: on
  that path every ideal start pool is empty (`SP_allFalse`), so only the pool clause of `Inv` has content, the table
  and Hedge clauses hold vacuously, and `dayLoss_eq` (which needs a nonempty pool) is not instantiated. It shows that
  the hypotheses of `run_inv` are jointly satisfiable on a degenerate (empty-pool) path; no test exercises a path with
  a sampled copy. The theorems themselves are proved for all paths.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0113.Tests.inv_allFalse
Problem: The only instance of run_inv is the all-false coin path, on which every ideal start pool is empty (SP_allFalse), so Inv holds with empty pools, an empty table and no Hedge data. No test exercises a path with a sampled copy (non-trivial merge, table or Hedge clause), and dayLoss_eq (which needs a nonempty pool) is never instantiated. The theorems are proved for all paths, so this is not a defect of the statements, only a weak positive control; the description should not present inv_allFalse as more than a trivial-case check.
Author (round 1): [concede] Agreed: inv_allFalse is only a trivial-case check (empty pools, vacuous table/Hedge clauses, dayLoss_eq not instantiated). PR.md now says exactly that; no claim of non-vacuity of the substantive clauses remains.
Reviewer A (round 1): resolved — Conceded; the description is narrowed to call inv_allFalse a trivial-case check. The theorems are proved for all paths, so the remaining weak test is not a defect.
Reviewer B (round 1): resolved — Conceded and the description is narrowed to a trivial-case check. The theorems are proved for all paths, so the weak positive control is not a defect of the statements.
Reviewer C (round 1): resolved — Conceded; the description is narrowed to a trivial-case check. The statements are universally quantified and kernel-checked, so this is a documentation point only.

### Issue A2 (reviewer A, severity minor)
Location: Corr.lean / Pool.P0113.runZ (and the docstring of run_inv)
Problem: runZ re-implements the run instead of using P0064's QCoinAlg.runFin, and no declaration links the two. The link is true and short (I proved runZ … t = (mach p hps hq).runFin ℓs t (fun j => zz j) by induction in scratch), but downstream use of P0064's expected-loss identity needs it. Suggest adding it, or stating in the description that the link is left to the follow-up.
Author (round 1): [fixed] Added Pool.P0113.runZ_eq_runFin: runZ p ℓs zz hps hq t = (mach p hps hq).runFin ℓs t (fun j => zz j), by induction (both steps reduce by rfl). Listed in PR.md, P0064 added to depends.
Reviewer A (round 1): resolved — Pool.P0113.runZ_eq_runFin is now in the gate report: runZ … t = (mach p hps hq).runFin ℓs t (fun j => zz j.val). This is the link I asked for.
Reviewer B (round 1): resolved — Pool.P0113.runZ_eq_runFin is now in the gate report and states runZ … t = (mach p hps hq).runFin ℓs t (fun j => zz j.val). It matches my own step-1 evidence.
Reviewer C (round 1): resolved — Pool.P0113.runZ_eq_runFin is in the gate report and in Corr.lean:524, proved by induction; it links runZ to P0064's runFin.

### Issue A3 (reviewer A, severity minor)
Location: PR.md, Steps bullet on pools_step
Problem: Names `Pool.P0113.mergeUpTo_congr_time`, which does not exist. The lemma used is `Pool.P0104.mergeUpTo_congr_time`.
Author (round 1): [fixed] The Steps bullet now names Pool.P0104.mergeUpTo_congr_time.
Reviewer A (round 1): resolved — The description now cites Pool.P0104.mergeUpTo_congr_time (author's answer). The PR.md file is not in my review copy, so I take the stated revision.
Reviewer B (round 1): resolved — Author reports the name is corrected to Pool.P0104.mergeUpTo_congr_time, which exists (P0104/Basic.lean:70). The revised PR.md is not in my workspace, so I judge from the answer.
Reviewer C (round 1): resolved — Author reports the name is corrected to Pool.P0104.mergeUpTo_congr_time, which exists (P0104/Basic.lean:70). PR.md is not in my workspace, so I judge from the answer.

### Issue A4 (reviewer A, severity minor)
Location: PR.md Tests bullet 'inv_allFalse … so the theorem is not vacuous'
Problem: As in step 1: on the all-false path every ideal start pool is empty, so the instance is trivial (empty pools, no table, no Hedge data) and dayLoss_eq is never instantiated. The wording should say this is a trivial-case check, not evidence of non-vacuity of the non-trivial clauses. The theorems themselves are proved for all paths.
Author (round 1): [concede] Wording narrowed: the Tests bullet now calls inv_allFalse a trivial-case check on an empty-pool path, showing only joint satisfiability of run_inv's hypotheses, and states that no test exercises a sampled copy.
Reviewer A (round 1): resolved — Wording narrowed to 'hypotheses jointly satisfiable on a degenerate (empty-pool) path'.
Reviewer B (round 1): resolved — Wording narrowed to a trivial-case check on an empty-pool path, with joint satisfiability only, and it says no sampled copy is exercised.
Reviewer C (round 1): resolved — Wording narrowed to a trivial-case check on an empty-pool path.

### Issue A5 (reviewer A, severity minor)
Location: PR.md 'Proved' bullet on run_inv / Pool.P0113.runZ
Problem: As in step 1: runZ is a re-definition. The description calls it 'the machine driven by zz' but proves no link to P0064's QCoinAlg.runFin, which the coin-law bridge will need. The link is true and short (checked in scratch by induction). Add it, or list it under the follow-up in the limitations.
Author (round 1): [fixed] The link to P0064's QCoinAlg.runFin is now proved (Pool.P0113.runZ_eq_runFin) and named in the description.
Reviewer A (round 1): resolved — Same fix as A2: runZ_eq_runFin is proved and named.
Reviewer B (round 1): resolved — Same fix as A2: runZ_eq_runFin is proved and named.
Reviewer C (round 1): resolved — Same fix as A2 (runZ_eq_runFin).

### Issue B1 (reviewer B, severity minor)
Location: PR.md, Steps bullet (pools_step)
Problem: Names 'Pool.P0113.mergeUpTo_congr_time', but no such declaration exists in this PR; the lemma used is Pool.P0104.mergeUpTo_congr_time (P0104/Basic.lean:70). Every named declaration must exist under the stated name.
Author (round 1): [fixed] Name corrected to Pool.P0104.mergeUpTo_congr_time.
Reviewer A (round 1): resolved — Same as A3: name corrected.
Reviewer B (round 1): resolved — Name corrected to Pool.P0104.mergeUpTo_congr_time, which exists.
Reviewer C (round 1): resolved — Same as A3/C2: name corrected.

### Issue B2 (reviewer B, severity minor)
Location: PR.md title, last clause ('its expected loss on day a+1 equals P0089's palgLoss at round a')
Problem: Pool.P0113.dayLoss_eq assumes (Pool.P0078.U x).Nonempty. On an empty pool the machine plays PMF.pure ⟨0,_⟩ and no specialist is awake, so the equality is not claimed (and generally fails). The title should add 'when the pool is nonempty' (the body says 'with a nonempty pool').
Author (round 1): [fixed] Title now ends with 'when the pool is nonempty', matching dayLoss_eq's hypothesis (Pool.P0078.U x).Nonempty.
Reviewer A (round 1): resolved — The current title ends with 'when the pool is nonempty', matching dayLoss_eq's hypothesis (U x).Nonempty.
Reviewer B (round 1): resolved — The current title (harness header) ends with 'when the pool is nonempty', matching dayLoss_eq's hypothesis (U x).Nonempty.
Reviewer C (round 1): resolved — The current title (harness header) ends with 'when the pool is nonempty', matching dayLoss_eq's hypothesis (U x).Nonempty.

### Issue B3 (reviewer B, severity minor)
Location: PR.md Tests bullet / Pool.P0113.Tests.inv_allFalse
Problem: 'so the theorem is not vacuous' is shown only on the all-false coin path, where every start pool is empty: a degenerate instance that never reaches dayLoss_eq's nonempty-pool case. Say 'hypotheses jointly satisfiable on a degenerate (empty-pool) path', or add a path with a nonempty pool.
Author (round 1): [concede] Narrowed as suggested: 'hypotheses jointly satisfiable on a degenerate (empty-pool) path'; no non-trivial instance is claimed.
Reviewer A (round 1): resolved — Narrowed as suggested; no non-trivial instance is claimed.
Reviewer B (round 1): resolved — Narrowed to 'hypotheses jointly satisfiable on a degenerate (empty-pool) path', which is what inv_allFalse shows.
Reviewer C (round 1): resolved — Narrowed to joint satisfiability on a degenerate (empty-pool) path, which is what inv_allFalse shows.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0113.Tests.inv_allFalse
Problem: The only instantiation of run_inv is the all-false coin path, where every ideal start pool is empty, so the table and Hedge clauses of Inv hold vacuously and dayLoss_eq (which needs a nonempty pool) is never instantiated. The tests show the hypotheses can be met but do not exercise the correspondence with an actual copy in the pool (merge, table update, Hedge step). A path sampling one copy at day 0 (or a direct check of inv_step/dayLoss_eq on a one-copy state) would document non-vacuity of the substantive clauses.
Author (round 1): [concede] Agreed that the tests do not exercise a copy in the pool. I did not add a one-copy instance; instead PR.md states the limitation explicitly (trivial-case check only, dayLoss_eq not instantiated, theorems proved for all paths).
Reviewer A (round 1): resolved — The limitation is stated explicitly. The statements are universally quantified over paths, so a one-copy test would be documentation only, not a correctness requirement.
Reviewer B (round 1): resolved — No one-copy instance was added, but the limitation is stated explicitly. The statements are universally quantified and kernel-checked, so the missing non-trivial test is a documentation gap, now disclosed.
Reviewer C (round 1): resolved — No one-copy test was added, but the limitation is stated explicitly. The theorems hold for all paths and are kernel-checked, so the remaining gap is disclosed documentation, not a defect.

### Issue C2 (reviewer C, severity minor)
Location: PR.md, Steps bullet of pools_step
Problem: Cites `Pool.P0113.mergeUpTo_congr_time`, which does not exist; the lemma used is `Pool.P0104.mergeUpTo_congr_time` (P0104/Basic.lean:70). Fix the name.
Author (round 1): [fixed] Name corrected to Pool.P0104.mergeUpTo_congr_time.
Reviewer A (round 1): resolved — Same as A3: name corrected.
Reviewer B (round 1): resolved — Name corrected to Pool.P0104.mergeUpTo_congr_time.
Reviewer C (round 1): resolved — Name corrected to Pool.P0104.mergeUpTo_congr_time (exists).

### Issue C3 (reviewer C, severity minor)
Location: PR.md, Tests bullet 'inv_allFalse ... so the theorem is not vacuous'
Problem: On the all-false coin path every ideal start pool is empty (SP_allFalse), so only the pool clause of Inv has content and the table and Hedge clauses hold vacuously; dayLoss_eq (nonempty pool) is never instantiated. 'Not vacuous' should be narrowed to 'the hypotheses of run_inv are satisfiable (on an empty-pool path)', or a one-copy instance should be added.
Author (round 1): [concede] 'Not vacuous' replaced by 'the hypotheses of run_inv are jointly satisfiable on a degenerate (empty-pool) path'; table/Hedge clauses stated to hold vacuously there.
Reviewer A (round 1): resolved — 'Not vacuous' replaced by joint satisfiability on an empty-pool path, with the table and Hedge clauses stated to hold vacuously there.
Reviewer B (round 1): resolved — 'Not vacuous' is replaced by joint satisfiability on a degenerate path, with the table/Hedge clauses stated to hold vacuously there.
Reviewer C (round 1): resolved — 'Not vacuous' replaced by joint satisfiability on a degenerate path, with the vacuity of the table/Hedge clauses stated.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean proves the intended pathwise correspondence between P0104's machine and P0065's threaded process with P0089/P0096's Hedge on good paths, now including runZ_eq_runFin, the link to P0064's realized run. All issues were minor documentation points, now fixed or conceded with narrowed wording. No evidence of a defect was filed.
- Reviewer B: accept — The Lean is a sound pathwise correspondence. runZ equals P0064's runFin (runZ_eq_runFin, now in the PR); run_inv keeps P0065's start pools, the exact tables and P0096's Hedge state with caps provably non-binding under Hyp; dayLoss_eq gives P0089's palgLoss on nonempty pools. All issues were description-level and were fixed or narrowed; no evidence of a defect was filed.
- Reviewer C: accept — The Lean proves a correct pathwise correspondence: on good coin paths P0104's threaded machine carries P0065's start pools, the true interval-loss table and P0096's integer Hedge state (run_inv), its run equals P0064's runFin (runZ_eq_runFin), and its daily expected loss is P0089's palgLoss when the pool is nonempty (dayLoss_eq). I checked the indexing, the coin coordinates and the restart case split. All issues were minor description or test-coverage points; they were fixed (runZ_eq_runFin, corrected lemma name, title qualifier) or conceded and disclosed (empty-pool test only). No evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands