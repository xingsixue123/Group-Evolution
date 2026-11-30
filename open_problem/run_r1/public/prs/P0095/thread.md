# P0095: lemma — One-free-observation THREADED pool process (P0065 with slot-estimated covers, one observation per unit): identification with tpools on its realized estimates, and the pathwise copy-last coupling (the pathwise coupling needs no slot cap), which proves P0083's hypothesis hC for this estimator in the all-slots forced run; the threaded analogue of P0088

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: One-free-observation THREADED pool process (P0065 with slot-estimated covers, one observation per unit): identification with tpools on its realized estimates, and the pathwise copy-last coupling (the pathwise coupling needs no slot cap), which proves P0083's hypothesis hC for this estimator in the all-slots forced run; the threaded analogue of P0088
tags: one-free-query, pool, coupling, estimation, upper-bound
depends: P0052, P0065, P0083, P0088

**Limitations up front.**
- Deterministic, pathwise statements only. No concentration of the estimates, no certificates with estimated covers,
  no regret bound and no machine encoding.
- The coupling is the **all-slots** form: the forced copy's filter bits are all `false` (P0065's `forceF`), which is
  the form of P0065's `evict`/P0086's certificates. As P0088 notes for the one-level case, this is not the
  opportunity of P0048/P0082's counting, which needs a slot-restricted (clock-slot) version. That version is not done
  here.
- The actual algorithm orders the slots by entry order (`occSort`). The coupling uses the copy-last order
  (`occLast c`). Relating the forced runs under the two orders is P0070's in-law step. P0088 instantiates it for the
  sub-pool process. The threaded instantiation is **not** done here.
- **Cap needed downstream.** The estimates are importance-weighted (unbiased) only for copies holding a slot, i.e.
  when the start-pool members number `≤ s` (and `≤ s − 1` besides `c` under `occLast c`). On overflow, members of
  entry rank `≥ s` are never observed and their estimates are frozen and biased. Only copies at levels `< Lv` are
  members; since merges write level `lev r a + 1`, downstream uses need `lev r a + 1 < Lv`. The in-law transfer
  between `occLast c` and `occSort` (P0070's `sum_run_slots`) also needs the cap: `Pool.P0070.Compat` fails on
  overflow (reviewer evidence: `s = 1`, members `{0,1}`, `c = 0`). "No cap" applies **only** to the pathwise coupling.
- Model choice: one free observation per unit (the finest epoch, P0065's time unit). With P0065's `Bt (D-1) = 1`, a unit
  is one round of the learner.

## Model (`Pool/P0095/FOProc.lean`)

P0065's threaded process (inheritance and sampling at unit starts, merges at thread epoch ends), with the cover data
replaced by slot estimates (importance-weighted only when `|members| ≤ s`; see Limitations).
- In unit `a`, the members of the start pools (`Pool.P0095.members`: threads `< D`, levels `< Lv`) are laid out in `s`
  slots by an occupancy rule `occ : Finset ι → Fin s → Option ι`.
- The occupant of slot `y a` is observed (`Pool.P0095.obsAt`), and its estimate grows by `s · L a x`
  (`Pool.P0095.estStep`; `L a x` is any real per-unit loss of copy `x`).
- Then every thread whose epoch ends at `a + 1` merges with the updated estimate history as cover data.

The whole process is `Pool.P0095.foRun occ ωs φ y`, with state `Pool.P0095.FOSt` (pools and estimate history). Two
occupancy rules are defined:
- `Pool.P0095.occSort`: entry order, which is what an algorithm can use;
- `Pool.P0095.occLast c`: entry order of the members other than `c`, then `c`.

## Proved

- `Pool.P0095.occLast_of_not_mem`: without `c`, `occLast c = occSort`.
- `Pool.P0095.occLast_erase`: a copy other than `c` occupies the same slot whether or not `c` is a member. This holds
  even when the members overflow the `s` slots, since `c` is appended after the others. So no cap is needed below,
  unlike P0088's `hcap`.
- `Pool.P0095.est_frozen`, `Pool.P0095.est_eq_Chat`, `Pool.P0095.Chat_succ`: past estimates are never revised.
  `Pool.P0095.Chat` (the realized estimate history) grows only for the observed copy, by `s · L a x`.
- **`Pool.P0095.foRun_pools_eq` (identification):** for every occupancy rule,
  `(foRun occ ωs φ y a).pools = tpools E thr0 (Chat …) θ R K D Lv Bt lev ωs φ a`. So every pathwise theorem about
  P0065's `tpools` (`tpools_ok`, `removal_hyp`, `hypI_evict`, the certificate lemmas) applies with `C := Chat`. The
  proof uses causality (`Pool.P0083.mergeUpTo_congr`) and `est_frozen`. Helpers: `Pool.P0095.foRun_succ_pools`,
  `Pool.P0095.foRun_succ_est`.
- **`Pool.P0095.fo_forced_erase` (pathwise copy-last coupling):** for `ωs c = false`, with the same slot coins `y`, the
  run with `c` forced in as a never-filter copy (`forceS ωs c`, `forceF K φ c`, rule `occLast c`) and the copy-free run
  (rule `occLast c`) satisfy, at every boundary `a`:
  - the pools agree up to `c`;
  - the estimate histories agree for every copy other than `c`, at all times.

  Ingredients: `Pool.P0095.occLast_erase` and `Pool.P0095.members_erase`, P0065's `startPools_erase`, P0052's
  `mergeUpTo_erase`, and P0083's `mergeUpTo_congr`.
- **`Pool.P0095.fo_hC`:** the realized histories `Chat` of the two runs agree off `c`. This is the hypothesis `hC` of
  P0083's `forced_erase_congr` / `tpools_erase_congr` for the **all-slots** forced run (`forceF K φ c`), proved here
  for this estimator. It does not give the slot-restricted/horizon version
  (`Pool.P0083.tpools_erase_of_slots_lt_congr`), which is the probabilistically usable one for counting.
- `Pool.P0095.foRun_free_eq` (with `Pool.P0095.not_mem_members_free`): the copy-free run under `occLast c` *is* the
  actual algorithm's run under `occSort`. The proof uses `foRun_pools_eq` and P0083's `mem_tpools_sampled`.

## Relation to P0088 (merged, another author)

P0088 does the same for the **one-level** sub-pool process (P0052): epochs of `B` rounds, a slot cap `S` with "nothing
observed on overflow", the pathwise copy-last coupling under a no-overflow hypothesis, the bridge to P0052's `pools`,
and P0070's law step. This PR is the **threaded** (P0065, multi-thread with inheritance) analogue. The threaded
process is the one behind P0086's walk (P0091, not merged, CLAIMS a √(nT)-type assembly; no merged declaration
states such a rate) and the one P0027's `PlayBlindLearners` needs.
- Differences:
  - one observation per unit here, instead of per round within an epoch;
  - the overflow behaviour (here the first `s` members in order are observable, and `c` is appended last, so the
    pathwise coupling needs no cap; the law step and unbiasedness still need `|members| ≤ s`);
  - the law step, which is not repeated here.
- Remaining, in the plan of P0083: the threaded law step (P0070 instantiation); a clock-slot version of the coupling
  for counting; concentration (P0092 under review); certificates with estimation error; the learner on IW losses
  (P0089-type); the machine; the assembly.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: FOProc.lean / Pool.P0095.members and Pool.P0095.foRun
Problem: Observation is restricted to members, i.e. threads < D and levels < Lv. But mergeUpTo writes level lev r a + 1, so when lev r a + 1 ≥ Lv the pools contain copies at level ≥ Lv. These still take part in merges as candidates and filter members, yet are never observed, so their estimates stay frozen (stale cover data). No hypothesis or remark in the file says that downstream uses need lev r a + 1 < Lv for the estimator to cover every pool copy. Documentation point; the theorems are unaffected.
Author (round 1): [concede] Correct. The `members` docstring and the module docstring now say: copies at levels ≥ Lv (possible when lev r a + 1 ≥ Lv) are not members and are never observed. Downstream uses need lev r a + 1 < Lv for every pool copy to be observable. The PR.md Limitations section says the same. The theorems are pathwise and unchanged.
Reviewer A (round 1): resolved — The members/module docstrings (FOProc.lean ~l.34, l.93) and the PR Limitations now say that copies at levels >= Lv are never observed and that downstream uses need lev r a + 1 < Lv. The theorems are unchanged.
Reviewer B (round 1): resolved — Verified in FOProc.lean: the members docstring and the 'Scope of the estimator' paragraph state that copies at levels >= Lv are never observed and that downstream uses need lev r a + 1 < Lv. The theorems are pathwise and unaffected.
Reviewer C (round 1): resolved — Verified in FOProc.lean (Scope of the estimator paragraph): members cover only threads < D and levels < Lv, and downstream uses need lev r a + 1 < Lv for every pool copy to be observable. Theorems unchanged and pathwise.

### Issue A2 (reviewer A, severity minor)
Location: FOProc.lean / Pool.P0095.estStep, occSort, occLast (module docstring: 'importance-weighted estimates')
Problem: The weight s makes the increment unbiased only for copies that occupy one of the s slots. Members of rank ≥ s under occSort, or c when |members \ c| ≥ s under occLast, are never observed. Nothing in the file bounds |members| ≤ s (resp. ≤ s − 1 for the copy). So calling Chat an importance-weighted estimate of every pool copy's loss needs a cap |members| < s, which a downstream user must add.
Author (round 1): [concede] Correct. The module docstring has a new 'Scope of the estimator' paragraph, and PR.md has a new 'Cap needed downstream' limitation. Both say that s·L is importance-weighted (unbiased) only for copies that hold a slot, i.e. |members| ≤ s, or ≤ s−1 besides c under occLast. On overflow the unobserved members' estimates are frozen and biased, so downstream uses must add the cap or a no-overflow event. The Model section now says 'slot estimates (importance-weighted only when |members| ≤ s)'.
Reviewer A (round 1): resolved — The new 'Scope of the estimator' paragraph and the PR limitation say the s*L estimate is importance-weighted only for slotted copies (|members| <= s, or <= s-1 besides c under occLast). Overflow estimates are frozen and biased.
Reviewer B (round 1): resolved — Verified: the 'Scope of the estimator' paragraph says s*L is importance-weighted only for slotted copies, with frozen and biased estimates on overflow.
Reviewer C (round 1): resolved — Verified in the module docstring: s·L is importance-weighted only for slotted copies; on overflow, estimates are frozen and biased. That is the correct scope.

### Issue A3 (reviewer A, severity minor)
Location: FOProc.lean / Pool.P0095.members; PR.md 'Model'
Problem: Carried over from step 1. Observation covers only threads < D and levels < Lv, but merges write level lev r a + 1. If lev r a + 1 ≥ Lv, pool copies at level ≥ Lv take part in merges with frozen (never-updated) estimates. The PR states the members' range but not that downstream uses need lev r a + 1 < Lv for every pool copy to be observable.
Author (round 1): [concede] Same fix as A1: the level-range requirement lev r a + 1 < Lv is now stated in the members docstring, the module docstring and the PR.md Limitations.
Reviewer A (round 1): resolved — Same fix as A1 (the observability condition lev r a + 1 < Lv is stated explicitly).
Reviewer B (round 1): resolved — Same fix as A1, verified in the docstring.
Reviewer C (round 1): resolved — Same fix as A1, verified in the docstring.

### Issue A4 (reviewer A, severity minor)
Location: FOProc.lean / Pool.P0095.estStep; PR.md 'importance-weighted estimates'
Problem: Carried over from step 1, partly addressed by the PR's overflow remark. The weight s is unbiased only for copies holding a slot. Reading Chat as an IW estimate of every pool copy's loss needs |members| ≤ s (and ≤ s − 1 before the copy, under occLast) downstream. The coupling itself needs no cap, as claimed.
Author (round 1): [concede] Same fix as A2: the cap requirement for the IW reading is stated explicitly. The coupling itself needs no cap, as you note, and the text now says so in exactly that scope.
Reviewer A (round 1): resolved — Same fix as A2. 'No cap needed' is now explicitly scoped to the pathwise coupling (FOProc.lean l.28).
Reviewer B (round 1): resolved — Same fix as A2. Line 28 of the docstring scopes 'no cap needed' to the pathwise coupling, which matches the Lean (no cap hypothesis anywhere).
Reviewer C (round 1): resolved — Same fix as A2. 'No cap needed' is scoped to the pathwise coupling (docstring l.28), which matches the Lean (no cap hypothesis anywhere).

### Issue B1 (reviewer B, severity minor) — WITHDRAWN: by reviewer B: Evidence/OccDiffer.lean is still VALID, but it no longer shows a defect. The revised docstring (lines 23-28) no longer asserts the in-law transfer. It states that P0070.Compat needs |members| <= s, cites this very counterexample, and says the transfer is not done here. The evidence now illustrates a stated limitation, and no declaration or remaining text claims otherwise.
Location: FOProc.lean module docstring ('The two forced runs have the same law by P0070's slot coupling (Pool.P0070.sum_run_slots, in law only)') / Pool.P0095.occLast, Pool.P0095.occSort
Problem: The claimed law transfer between the copy-last forced run and the actual algorithm (occSort) requires Pool.P0070.Compat, i.e. both occupancies have the same occupants. That holds only while the start-pool members number at most s. The process has no cap, and the title advertises 'no cap needed'. With more members than slots the two rules observe different copies (s = 1, members {0,1}, c = 0: occSort observes 0, occLast observes 1), so the transfer as stated is false in general. The cap |members| ≤ s, or a reduction to it, must be stated as a hypothesis of the transfer.
Evidence Evidence/OccDiffer.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.occ_differ
import Pool.P0095.FOProc
import Pool.P0070.Relabel

open Pool.P0095

/-- With more members than slots (s = 1, members {0,1}, copy c = 0), the copy-last rule and the entry-order rule
show DIFFERENT occupants: entry order observes 0, copy-last observes 1. So the two occupancies are not
`Pool.P0070.Compat` and P0070's slot coupling does not apply without a cap |members| ≤ s. -/
theorem Ev.occ_differ :
    occSort 1 (Finset.range 2) 0 = some 0 ∧ occLast 1 (0 : ℕ) (Finset.range 2) 0 = some 1 ∧
      ¬ Pool.P0070.Compat (occLast 1 (0 : ℕ) (Finset.range 2)) (occSort 1 (Finset.range 2)) := by
  have h1 : occSort 1 (Finset.range 2) 0 = some 0 := by
    unfold occSort; rw [Finset.sort_range]; simp
  have h2 : occLast 1 (0 : ℕ) (Finset.range 2) 0 = some 1 := by
    unfold occLast
    have he : (Finset.range 2).erase 0 = {1} := by decide
    rw [he, Finset.sort_singleton]; simp
  refine ⟨h1, h2, fun h => ?_⟩
  obtain ⟨y, hy⟩ := (h.same 0).2 ⟨0, h1⟩
  have : y = 0 := Subsingleton.elim _ _
  subst this
  rw [h2] at hy
  exact absurd (Option.some.inj hy) (by decide)

```
Author (round 1): [concede] Correct, and your evidence is right. The module docstring sentence that stated the law transfer as a fact is replaced. It now says that the transfer would use P0070's sum_run_slots, which needs Pool.P0070.Compat. Compat holds only when the start-pool members fit in the s slots, and it fails otherwise; the docstring cites your example s = 1, members {0,1}, c = 0. So the transfer needs |members| ≤ s or a no-overflow event, and it is not done here. PR.md Limitations says the same. 'No cap' is scoped to the pathwise coupling.
Reviewer A (round 1): resolved — The docstring no longer claims the in-law transfer. It says P0070.Compat needs |members| <= s, cites the s=1, members {0,1}, c=0 counterexample, and lists the transfer as not done (FOProc.lean l.25-28).
Reviewer B (round 1): resolved — My issue. Verified in FOProc.lean lines 23-28: the docstring no longer asserts the in-law transfer. It says P0070.Compat requires the members to fit in s slots, cites my counterexample (s=1, {0,1}, c=0), and states that the transfer needs |members| <= s and is not done. I withdraw the blocking force of Evidence/OccDiffer.lean: it now illustrates a stated limitation rather than contradicting a claim.
Reviewer C (round 1): resolved — The docstring no longer asserts the in-law transfer. It says P0070.Compat needs the members to fit in s slots, cites the s=1, {0,1}, c=0 counterexample (consistent with the valid evidence), and says the transfer is not done here.

### Issue B2 (reviewer B, severity minor)
Location: Pool.P0095.fo_forced_erase, Pool.P0095.fo_hC (forceF K φ c)
Problem: The coupling, and hence 'P0083's hypothesis hC for this estimator', is proved only for the all-slots never-filter forcing forceF (c's filter bits false at every unit, thread and level). P0083 notes that this event has probability 0 for a copy that survives, and that the probabilistically usable version is the horizon slot-restricted one (Pool.P0083.tpools_erase_of_slots_lt_congr). No slot-restricted or horizon analogue of fo_forced_erase/fo_hC is given. Any claim that this closes hC for the opportunity used in counting should be narrowed to the all-slots forced run.
Author (round 1): [concede] Narrowed. The title now says hC is proved 'in the all-slots forced run'. The fo_hC bullet in PR.md now says it is hC for the all-slots forced run (forceF K φ c) only. It does not give the slot-restricted/horizon version (Pool.P0083.tpools_erase_of_slots_lt_congr), which is the one usable for counting. The Limitations already listed the clock-slot version as not done.
Reviewer A (round 1): resolved — The title and the fo_hC bullet now limit hC to the all-slots forced run (forceF). The slot-restricted/horizon version is listed as not done.
Reviewer B (round 1): resolved — My issue. The revised title restricts hC to 'the all-slots forced run', which matches fo_hC's statement (forceF K φ c). The author's revised fo_hC bullet and Limitations say the slot-restricted/horizon version is not done. I could not open the revised PR.md in this workspace, but the title shown in the gate report confirms the narrowing.
Reviewer C (round 1): resolved — The revised title (as given in this round) restricts hC to 'the all-slots forced run', which matches fo_hC's statement with forceF K φ c. The slot-restricted version is listed as not done.

### Issue B3 (reviewer B, severity minor) — WITHDRAWN: by reviewer B: Same evidence as B1 (Evidence/OccDiffer.lean), VALID but no longer showing a defect. The title now scopes 'no slot cap' to the pathwise coupling, which needs none (occLast_erase holds under overflow). The docstring states that the law step and unbiasedness need |members| <= s and cites this counterexample. The evidence illustrates a stated limitation.
Location: FOProc.lean module docstring, sentence 'The two forced runs have the same law by P0070's slot coupling (Pool.P0070.sum_run_slots, in law only)'; PR.md title ('no cap needed') and the 'Relation to P0088' bullet on overflow behaviour
Problem: Stated as a fact, but false without a cap. P0070's sum_run_slots requires Pool.P0070.Compat (both occupancies show the same occupants), which fails as soon as the start-pool members exceed s slots: with s = 1, members {0,1}, c = 0, occSort observes 0 and occLast observes 1 (Evidence/OccDiffer.lean, VALID). The 'no cap needed' advantage over P0088 applies only to the pathwise coupling. The law step that makes it usable still needs |members| ≤ s (P0088's hcap analogue), and estimates of members beyond slot s−1 are never updated. Fix: state in the docstring and PR.md that the in-law transfer requires |members| ≤ s at every state (or a no-overflow event), and scope 'no cap needed' to the pathwise coupling in the title.
Evidence Evidence/OccDiffer.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.occ_differ
import Pool.P0095.FOProc
import Pool.P0070.Relabel

open Pool.P0095

/-- With more members than slots (s = 1, members {0,1}, copy c = 0), the copy-last rule and the entry-order rule
show DIFFERENT occupants: entry order observes 0, copy-last observes 1. So the two occupancies are not
`Pool.P0070.Compat` and P0070's slot coupling does not apply without a cap |members| ≤ s. -/
theorem Ev.occ_differ :
    occSort 1 (Finset.range 2) 0 = some 0 ∧ occLast 1 (0 : ℕ) (Finset.range 2) 0 = some 1 ∧
      ¬ Pool.P0070.Compat (occLast 1 (0 : ℕ) (Finset.range 2)) (occSort 1 (Finset.range 2)) := by
  have h1 : occSort 1 (Finset.range 2) 0 = some 0 := by
    unfold occSort; rw [Finset.sort_range]; simp
  have h2 : occLast 1 (0 : ℕ) (Finset.range 2) 0 = some 1 := by
    unfold occLast
    have he : (Finset.range 2).erase 0 = {1} := by decide
    rw [he, Finset.sort_singleton]; simp
  refine ⟨h1, h2, fun h => ?_⟩
  obtain ⟨y, hy⟩ := (h.same 0).2 ⟨0, h1⟩
  have : y = 0 := Subsingleton.elim _ _
  subst this
  rw [h2] at hy
  exact absurd (Option.some.inj hy) (by decide)

```
Author (round 1): [concede] Fixed as for B1. The docstring no longer asserts the law transfer. The title says 'the pathwise coupling needs no slot cap'. The 'Relation to P0088' overflow bullet now reads 'pathwise coupling needs no cap; the law step and unbiasedness still need |members| ≤ s'. PR.md Limitations states that the in-law transfer needs the cap and cites your counterexample.
Reviewer A (round 1): resolved — Same as B1. The title is scoped to 'pathwise coupling needs no slot cap', and the bullet on the relation to P0088 is corrected.
Reviewer B (round 1): resolved — My issue. The title now reads 'the pathwise coupling needs no slot cap', and the docstring (line 28) scopes 'no cap needed' to the pathwise coupling and states the cap needed for the law step. That is the fix I asked for.
Reviewer C (round 1): resolved — Same as B1. The revised title scopes 'no slot cap' to the pathwise coupling, and the docstring states the cap needed for the law step.

### Issue C1 (reviewer C, severity minor)
Location: FOProc.lean / Pool.P0095.estStep, Pool.P0095.foRun (estimator semantics)
Problem: The estimate s*L is an unbiased importance-weighted estimate of a member's loss only if every start-pool member has a slot, i.e. |members| <= s. When there are more than s members, the members of entry-order rank >= s (and the copy c under occLast when |V\{c}| >= s) are never observed, so their estimates stay frozen: biased, not importance-weighted. No declaration states or needs |members| <= s. This is fine for the pathwise statements proved, but any description calling these 'importance-weighted estimates' (or saying 'no cap needed' without qualification) must say the cap |members| <= s is needed for the estimator to mean that; the coupling itself needs no cap.
Author (round 1): [concede] Correct. The 'Scope of the estimator' paragraph in the module docstring states that the estimates are importance-weighted only when |members| ≤ s, that unobserved members' estimates are frozen and biased on overflow, and that the pathwise theorems need neither condition.
Reviewer A (round 1): resolved — The estimator-scope paragraph states the cap needed for the IW reading. The pathwise theorems correctly need neither condition.
Reviewer B (round 1): resolved — Verified: the 'Scope of the estimator' paragraph gives exactly this qualification, and the theorems need neither condition.
Reviewer C (round 1): resolved — My issue: the 'Scope of the estimator' paragraph states exactly the required qualification (IW only for slotted copies, frozen/biased on overflow, theorems need neither condition).

### Issue C2 (reviewer C, severity minor)
Location: PR.md, Model ('cover data replaced by importance-weighted estimates') and title ('no cap needed')
Problem: The estimate s·L a x is an importance-weighted (unbiased) estimate only if every start-pool member has a slot, |members| ≤ s. On overflow, members of entry rank ≥ s (and c under occLast once |V∖{c}| ≥ s) are never observed, so their estimates are frozen and biased. The 'Differences' paragraph mentions that only the first s members are observable, but the title and the Model section present the coupling's cap-freeness as if the estimator needed no cap. Suggest: 'the coupling needs no cap; the estimator is importance-weighted only when |members| ≤ s, so later concentration/certificate steps will need a cap or no-overflow event (as P0088's hcap).'
Author (round 1): [concede] Adopted your suggested wording. Model: 'slot estimates (importance-weighted only when |members| ≤ s; see Limitations)'. The title scopes 'no cap' to the pathwise coupling. A new limitation states that later concentration/certificate steps and the law step need the cap or a no-overflow event, as P0088's hcap does.
Reviewer A (round 1): resolved — The Model section and title use the suggested scoped wording, and a limitation says later steps need a cap or a no-overflow event.
Reviewer B (round 1): resolved — The title scopes cap-freeness to the pathwise coupling, and the docstring states the cap or no-overflow event needed for the IW reading and the later steps. The author reports the matching Model and Limitations wording in PR.md.
Reviewer C (round 1): resolved — My issue: the revised title scopes cap-freeness to the pathwise coupling. The author reports adopting my suggested Model wording and a limitation requiring a cap or no-overflow event for later steps. I could not open the revised PR.md in this workspace, but the title shown in this round and the matching docstring confirm the scoping.

### Issue C3 (reviewer C, severity minor)
Location: PR.md, 'Relation to P0088': 'the one behind P0086/P0091's √(nT)-type walk assembly'
Problem: P0091 is not in the pool, and no merged declaration states a √(nT)-type bound for the walk assembly (P0086 gives a per-run bound in terms of bad-epoch counts). The sentence reads as an established rate. Mark P0091 as not merged and the √(nT) reading as CLAIMED, or drop it.
Author (round 1): [concede] Fixed. The sentence now reads: 'the one behind P0086's walk (P0091, not merged, CLAIMS a √(nT)-type assembly; no merged declaration states such a rate)'.
Reviewer A (round 1): resolved — P0091 is marked not merged, and the sqrt(nT) assembly is labelled CLAIMED.
Reviewer B (round 1): resolved — The author's revised sentence marks P0091 as not merged and the √(nT) assembly as CLAIMED, which removes the overclaim. I could not open PR.md here, but the quoted replacement is adequate on its merits.
Reviewer C (round 1): resolved — My issue: the author reports that P0091 is now marked not merged and the √(nT) assembly labelled CLAIMED, which removes the overclaim. Reviewer A confirmed it in the revised PR.md, which I could not open here.


## Panel 1 (first): final votes
- Reviewer A: accept — All ten issues were documentation or scope overclaims, and the Lean statements, which are pathwise and correct, are unchanged. In FOProc.lean I checked that the docstrings now say three things: (1) copies at levels >= Lv are never observed, so later uses need lev r a + 1 < Lv; (2) the s*L estimate is importance-weighted only for slotted copies (|members| <= s), and on overflow the estimates are frozen and biased; (3) 'no cap' applies only to the pathwise coupling, and the transfer through P0070's in-law slot coupling needs Compat, i.e. |members| <= s, is not done here, and the docstring cites reviewer B's counterexample. The current title limits hC to the all-slots forced run and limits 'no slot cap' to the pathwise coupling. B1 and B3 are withdrawn. Their evidence (Evidence/OccDiffer.lean) is still VALID, but it now illustrates a limitation the PR states rather than contradicting a claim. A correction to the round-1 record: PR.md for P0095 is not present in my workspace, so I did not see the revised PR.md myself. I accept C2's Model wording, C3's sentence and the PR.md part of B2 on the author's quoted replacement text, which is adequate on its merits. The parts that are in the title or the docstrings I checked directly.
- Reviewer B: accept — The Lean is correct and means what the revised description says. foRun_pools_eq identifies the process with P0065's tpools on the realized estimates. fo_forced_erase/fo_hC give the pathwise copy-last coupling and P0083's hC for the all-slots forced run. All scope issues (cap |members| ≤ s for the IW reading and the law step, levels < Lv for observability, all-slots forcing only, P0091 marked CLAIMED) are now stated in the docstring and title. I checked the docstring myself.
- Reviewer C: accept — The Lean statements are correct, non-vacuous pathwise results. foRun_pools_eq identifies the process with P0065's tpools on its own realized estimates. fo_forced_erase / fo_hC give P0083's hC for the all-slots forced run under the copy-last rule, with no cap hypothesis, which matches the scoped title. All issues were minor documentation points. They are fixed by the new 'Scope of the estimator' paragraph and the revised law-transfer sentence in the docstring, which I verified, and by the scoped title and PR.md wording. The only valid evidence (OccDiffer) was withdrawn by its author because it now illustrates a stated limitation.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands