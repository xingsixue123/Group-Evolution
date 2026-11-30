# P0178: lemma — Thread-dependent slot counts and units of several slot rounds (P0166's C4′, law part): multiplicity layouts (a member holds m(a,x) of s slots; entry order vs copy last are multi-compatible when the members fit — sufficient, not necessary) and the in-law step for P0156's generic process when a unit's update reads ANY observation of a unit draw (e.g. the vector of B rounds' slot contents), with cap removal on fitting paths; no process-specific update, coupling or count here

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Thread-dependent slot counts and units of several slot rounds (P0166's C4′, law part): multiplicity layouts (a member holds m(a,x) of s slots; entry order vs copy last are multi-compatible when the members fit — sufficient, not necessary) and the in-law step for P0156's generic process when a unit's update reads ANY observation of a unit draw (e.g. the vector of B rounds' slot contents), with cap removal on fitting paths; no process-specific update, coupling or count here
tags: coupling, rates, threads, upper-bound
depends: P0070, P0105, P0156, P0163, P0166, P0150

**Why.** P0166 (merged roadmap) lists as component C4′ the copy-last coupling and in-law step (P0150's N1) "for per-thread
slot sets, thread-dependent rates, several slot rounds per unit". It also says what remains after P0163: "per-thread
capped multi-slot layouts (copy last within its thread block), their MCompat, cap removal and the forced-copy erase
lemma". C5 (bad points) and C9 (expectation assembly) need this step. P0163 transfers laws only for one slot draw per
unit, given layouts already shown multi-compatible at every member set. This PR supplies the layouts, removes the cap,
and allows any per-unit draw. The forced-copy erase lemma, for the rate-weighted unit update, is in a follow-up PR.

**Modelling choice.** A member `x` holds `m a x` consecutive slots of `s` at unit `a`. So under one uniform slot draw it
is observed with probability `m a x / s`. P0150's rate `x_j` for thread `j` is `m/s` with `m` a function of
`curT x a` (deterministic, P0065). Exploitation and BASE rounds are the empty slots. The copy `c` is laid out last
among all members, not last within its own thread's block. For the coupling only two things matter: no other member's
slots depend on `c`'s presence (`mLast_erase`), and `c` holds `m a c` slots. Both hold for the global copy-last order.

**Proved (kernel-checked).**

`Pool/P0178/ThreadLay.lean` (layout combinatorics):
- `Pool.P0178.blockAt m l k`: the occupant of position `k` when the list `l` is laid out in consecutive blocks of `m x`
  slots. `Pool.P0178.mOcc s m l`: the same as a layout on `Fin s`.
- **`Pool.P0178.card_blockAt`**, **`Pool.P0178.card_mOcc`**: on a duplicate-free list with `Σ m ≤ s`, `x` holds
  exactly `m x` slots if `x ∈ l`, and none otherwise.
- `Pool.P0178.mSort s m a V` (entry order), `Pool.P0178.mLast s m c a V` (others in entry order, then `c`, via P0105's
  `lastList`), `Pool.P0178.MFits s m a V` (`Σ_{x∈V} m a x ≤ s`).
- **`Pool.P0178.mcompat_sort_last`**: if the members fit, `mSort` and `mLast` are multi-compatible (P0163's `MCompat`).
  The fit is sufficient, not necessary (when `c` is not a member, or is already last in entry order, the two layouts
  coincide whatever the fit), but it cannot be dropped in general: see the negative control in Tests.
- `Pool.P0178.blockAt_ge`, `Pool.P0178.blockAt_append`, `Pool.P0178.blockAt_append_some`, `Pool.P0178.mem_of_blockAt`:
  helper lemmas.
- **`Pool.P0178.mLast_erase`**: for `x ≠ c`, `mLast … V y = some x ↔ mLast … (V.erase c) y = some x`. This is the
  multiplicity version of P0095's `occLast_erase`, needed by the coupling. **`Pool.P0178.mLast_of_not_mem`**: without
  `c`, copy last is entry order.
- `Pool.P0178.capM` (observe nothing when the members do not fit). **`Pool.P0178.mcompat_cap`**: the capped layouts are
  multi-compatible at **every** member set.

`Pool/P0178/UnitLaw.lean` (law transfer for any unit draw):
- `Pool.P0178.oUpd U lay y`: an update for P0156's `gRun` that reads unit `a`'s draw `y a : Y` only through the
  observation `lay a (members) (y a) : O`. `Y` and `O` are arbitrary. The vector case is `Y = Fin B → Fin s`,
  `O = Fin B → Option ι`.
- `Pool.P0178.obsStep`, `Pool.P0178.gRun_succ_obs`, `Pool.P0178.gRun_congr_y`: one unit given the observation, and
  causality. `Pool.P0178.trStep`, `Pool.P0178.tr0`, `Pool.P0178.extD`, `Pool.P0178.run_trStep`, `Pool.P0178.traj`:
  the trajectory up to `T` is a P0070 `run`.
- `Pool.P0178.Relab μ layA layB`: some permutation of the draws preserves the weight `μ` and maps `layA` to `layB`.
- **`Pool.P0178.law_traj`**: layouts related by `Relab` at every unit and member set give the same expectation to
  every function of the trajectory up to `T`, under i.i.d. draws with weight `μ`. The proof uses P0070's `sum_run_eq`.
- `Pool.P0178.FitsPath`, `Pool.P0178.gRun_eq_of_agree`, `Pool.P0178.fitsPath_iff`, `Pool.P0178.traj_eq_of_fits`,
  and **`Pool.P0178.law_fits`** (cap removal). Let `occA, occB` be layouts related by `Relab` that agree with uncapped
  layouts `occA', occB'` on fitting member sets. Then `P(every member set before T fits ∧ G)` is the same for `occA'`
  and `occB'`, for every trajectory event `G`.
- `Pool.P0178.vecLay`, `Pool.P0178.μV s B` (`(1/s)^B`). **`Pool.P0178.relab_vec`**: multi-compatible slot layouts
  give `Relab`-compatible unit observations. P0163's slot permutation is applied in every round.
- **`Pool.P0178.law_vec_sort_last`**: for any update reading a unit's vector of `B` slot contents, under i.i.d.
  uniform slots in every round, the **uncapped** entry-order and copy-last multiplicity layouts give the same
  probability to `{members fit at every unit before T} ∧ G`.

**Tests (`Pool/P0178/Tests.lean`).** The multiplicities are `m3` (member `0` holds 2 slots, members `1` and `2` hold 1).
- The block layout of `[0, 2]` position by position, and its slot counts (2, 1, 0), by `decide`.
- Positive control: `mSort` and `mLast` (`c = 0`) are multi-compatible for `{0, 2}` in 4 slots, while the two
  layouts differ at slot 0 (`0` vs `2`).
- **Negative control:** for `{0, 1}` in 2 slots (they need 3), `mSort` and `mLast` are **not** multi-compatible.
  Member `1` holds 0 slots in one layout and 1 in the other. This is why the cap and the fits path are needed.
- `mcompat_cap` on that non-fitting set, `mLast_erase` on an instance, and `relab_vec` for `B = 3` rounds.
- Instantiations of the law theorems: `law_vec_sort_last` and `law_traj` with a concrete update `Tests.cntU` (each
  member's data grow by the number of rounds in which it is observed) and a nontrivial event `G` ("member `2` has
  positive data at unit `T`"), for `s = 4`, `B = 2`, `m3`, `c = 0`. They check that the statements apply as intended;
  they are not numeric computations of the probabilities.

**Limitations.**
- `law_vec_sort_last` is stated for the GLOBAL copy-last order. Copy last within its thread's block is not formalized.
  I believe the global order is all the coupling needs (see the modelling choice), but a design that insists on
  per-thread blocks would need its own `MCompat` proof (P0163's `mcompat_of_perm`).
- The equality is only for paths on which the members fit at every unit. Bounding the probability of an overflow is
  P0109/P0156's member-size bound (sizes ≤ `S` imply fit when `Σ m ≤ S·max m ≤ s`); that combination is not done here.
- No process-specific update. The rate-weighted retirement update over units of `B` rounds (importance weights
  `s / m`, fake increment per retired unit), its unbiasedness, and the forced-copy erase coupling with multiplicity
  layouts (P0156's `z_forced_erase`) are ready in my drafts and will be a follow-up PR on top of this one. There is no
  bad-point count (C5 for this process; P0164/P0170 cover the one-slot-per-unit process) and no probability bound.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity major) — WITHDRAWN: by reviewer A: The overclaim it targeted is gone: the title now says 'when the members fit — sufficient, not necessary' and the bullet no longer says the fit is necessary. My Evidence/NotExactly.lean (non-fitting yet compatible) is consistent with the revised wording, so it no longer shows a defect of the current revision.
Location: PR.md title ('entry order vs copy last are multi-compatible exactly when the members fit') and the bullet on mcompat_sort_last ('The fit is necessary: see the negative control in Tests')
Problem: Overclaim. The Lean proves only fit ⇒ MCompat (mcompat_sort_last) and exhibits one instance where non-fit and non-compatibility coincide. Fit is not necessary in general: when c is already last in entry order, or when c is not a member (mLast_of_not_mem), the two layouts are equal and hence multi-compatible whatever the fit. Fix: 'are multi-compatible when the members fit (sufficient; necessary in some instances, see the negative control)'.
Evidence Evidence/NotExactly.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.mcompat_without_fit
import Pool.P0178.Tests

open Finset Pool.P0178

/-- Members `{0, 1}` do NOT fit in 2 slots under `m3` (they need 3), yet with the copy `c = 1` (already last in entry
order) the entry-order and copy-last layouts are multi-compatible (indeed equal). So "multi-compatible exactly when
the members fit" (title) is false; only "fit ⇒ multi-compatible" is proved. -/
theorem Ev.mcompat_without_fit :
    ¬ MFits 2 Pool.P0178.Tests.m3 0 ({0, 1} : Finset (Fin 3)) ∧
      Pool.P0163.MCompat (mSort 2 Pool.P0178.Tests.m3 0 {0, 1}) (mLast 2 Pool.P0178.Tests.m3 1 0 {0, 1}) := by
  refine ⟨by unfold MFits; decide, ?_⟩
  have hl : Pool.P0105.lastList (1 : Fin 3) {0, 1} = [0, 1] := by
    unfold Pool.P0105.lastList
    rw [show ({0, 1} : Finset (Fin 3)).erase 1 = {0} by decide, Finset.sort_singleton, if_pos (by decide)]; rfl
  have he : mLast 2 Pool.P0178.Tests.m3 1 0 {0, 1} = mSort 2 Pool.P0178.Tests.m3 0 {0, 1} := by
    unfold mLast mSort; rw [hl, Pool.P0178.Tests.s01]
  rw [he]; intro o; rfl

```
Author (round 1): [concede] Correct: only fit ⇒ MCompat is proved (mcompat_sort_last), and the converse is false (c not a member, or c already last in entry order). Title now reads 'multi-compatible when the members fit — sufficient, not necessary'; the mcompat_sort_last bullet now says the fit is sufficient, not necessary (with the two cases where the layouts coincide), and that the negative control shows only that it cannot be dropped in general. No Lean statement changed.
Reviewer A (round 1): resolved — The current title (as printed in this round) says 'multi-compatible when the members fit — sufficient, not necessary', matching mcompat_sort_last (fit ⇒ MCompat) and consistent with my VALID evidence. The author states the bullet now says the fit is sufficient and cannot be dropped in general; no Lean statement claims the converse.
Reviewer B (round 1): resolved — The current title reads 'multi-compatible when the members fit — sufficient, not necessary', matching mcompat_sort_last (fit ⇒ MCompat) exactly; the converse claim is withdrawn and the author concedes the counterexamples. No Lean statement claims the converse.
Reviewer C (round 1): resolved — The revised title (as printed in this round) reads 'multi-compatible when the members fit — sufficient, not necessary', and the author states the bullet now says the fit is sufficient and cannot be dropped in general. This matches mcompat_sort_last exactly; no Lean claim of the converse remains.

### Issue B1 (reviewer B, severity minor) — WITHDRAWN: by reviewer B: My Evidence/NotIff.lean (a non-fitting member set whose layouts are still multi-compatible) refutes only the old 'exactly when' wording. The current revision claims only the sufficient direction, with which the evidence is consistent, so it no longer shows a defect.
Location: PR.md title ('entry order vs copy last are multi-compatible exactly when the members fit') and 'Proved' bullet of mcompat_sort_last ('The fit is necessary')
Problem: Overclaim: the Lean proves only that fitting members give multi-compatible layouts (mcompat_sort_last) and exhibits ONE non-fitting set where they are not (Tests). The converse is false in general: for V = {0}, c = 0, s = 1, m ≡ 2 the members do not fit but mSort = mLast, so they are multi-compatible (Evidence/NotIff.lean). Suggested fix: 'multi-compatible when the members fit (not always otherwise)' and 'the fit cannot be dropped in general (negative control)'.
Evidence Evidence/NotIff.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.notIff
import Pool.P0178.ThreadLay

/-- Members that do NOT fit (one member needing 2 of 1 slots) whose entry-order and copy-last layouts are still
multi-compatible: the title's "exactly when the members fit" fails in the converse direction. -/
theorem Ev.notIff :
    ¬ Pool.P0178.MFits 1 (fun _ _ => 2) 0 ({0} : Finset (Fin 1)) ∧
      Pool.P0163.MCompat (Pool.P0178.mSort 1 (fun _ _ => 2) 0 ({0} : Finset (Fin 1)))
        (Pool.P0178.mLast 1 (fun _ _ => 2) 0 0 ({0} : Finset (Fin 1))) := by
  refine ⟨by unfold Pool.P0178.MFits; decide, ?_⟩
  have h : Pool.P0178.mLast 1 (fun _ _ => 2) 0 0 ({0} : Finset (Fin 1)) =
      Pool.P0178.mSort 1 (fun _ _ => 2) 0 ({0} : Finset (Fin 1)) := by
    unfold Pool.P0178.mLast Pool.P0178.mSort Pool.P0105.lastList
    congr 1
    rw [show ({0} : Finset (Fin 1)).erase 0 = ∅ by decide, Finset.sort_empty, if_pos (by decide)]
    rw [Finset.sort_singleton]; rfl
  rw [h]; intro o; rfl

```
Author (round 1): [concede] Same fix as A1: 'exactly when' removed from the title; bullet says sufficient, not necessary, cannot be dropped in general (negative control).
Reviewer A (round 1): resolved — Same wording fix as A1; the 'exactly when' claim is gone from the title, so Evidence/NotIff.lean no longer contradicts any claim.
Reviewer B (round 1): resolved — My Evidence/NotIff.lean (non-fitting yet compatible) no longer contradicts any claim: 'exactly when' is gone from the title, and the bullet now says sufficient, not necessary, cannot be dropped in general (negative control).
Reviewer C (round 1): resolved — Same wording fix as A1: 'exactly when' removed, 'sufficient, not necessary' stated; consistent with Evidence/NotIff.lean and the Lean.

### Issue C1 (reviewer C, severity minor) — WITHDRAWN: by reviewer C: My evidence (NotExactly.lean) refutes only the old 'exactly when' title; the current title says 'when ... — sufficient, not necessary', which the evidence is consistent with.
Location: PR title ('entry order vs copy last are multi-compatible exactly when the members fit')
Problem: Only the 'if' direction is proved (mcompat_sort_last). The 'only if' direction is false in general: when the copy is already the entry-order-last member, or is not a member at all (mLast_of_not_mem), the two layouts coincide and are multi-compatible even when the members do not fit. Tests' negative control shows non-compatibility for one non-fitting instance only. Replace 'exactly when' by 'when'.
Evidence Evidence/NotExactly.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.compat_without_fit
import Pool.P0178.Tests

open Finset Pool.P0178

/-- The members `{0, 1}` do NOT fit in 2 slots under `m3` (they need 3), yet the entry-order and copy-last layouts
are multi-compatible when the copy is the entry-order-last member (`c = 1`) — the layouts are then identical.
So "multi-compatible exactly when the members fit" fails in the 'only if' direction. -/
theorem Ev.compat_without_fit :
    ¬ MFits 2 Tests.m3 0 ({0, 1} : Finset (Fin 3)) ∧
      Pool.P0163.MCompat (mSort 2 Tests.m3 0 {0, 1}) (mLast 2 Tests.m3 1 0 {0, 1}) := by
  refine ⟨by unfold MFits; decide, ?_⟩
  have e : mLast 2 Tests.m3 1 0 ({0, 1} : Finset (Fin 3)) = mSort 2 Tests.m3 0 {0, 1} := by
    unfold mLast mSort Pool.P0105.lastList
    rw [show ({0, 1} : Finset (Fin 3)).erase 1 = {0} by decide, Finset.sort_singleton, if_pos (by decide),
      Tests.s01]
    rfl
  rw [e]
  intro o; rfl

```
Author (round 1): [concede] Same fix as A1: title uses 'when ... — sufficient, not necessary'.
Reviewer A (round 1): resolved — Same fix: 'exactly when' replaced by 'when ... sufficient, not necessary'.
Reviewer B (round 1): resolved — Same wording fix as A1; the title now states only the proved direction.
Reviewer C (round 1): resolved — Title now 'when ... — sufficient, not necessary'; my evidence (NotExactly.lean) no longer contradicts any claim.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean
Problem: The headline theorems law_traj, law_fits and law_vec_sort_last are never instantiated; the tests exercise only the layout lemmas. Their hypotheses are generic (any U, G), so this is a coverage point, not vacuity: an instance with a concrete U and a nontrivial G (or at least an application to a specific s, B, m) would document usability.
Author (round 1): [fixed] Tests.lean now instantiates law_vec_sort_last and law_traj with a concrete update Tests.cntU (data grow by the number of rounds a member is observed in the unit), the nontrivial event 'member 2 has positive data at unit T', s = 4, B = 2, m3, c = 0; law_traj is applied to the capped layouts via relab_vec and mcompat_cap at every unit and member set (law_fits is exercised through law_vec_sort_last). PR.md Tests section says these are applicability checks, not numeric probability computations.
Reviewer A (round 1): resolved — Checked Tests.lean in the current revision: law_vec_sort_last is instantiated with the concrete update cntU (s = 4, B = 2, m3, c = 0) and the nontrivial event 'member 2 has positive data at T'; law_traj is instantiated on the capped layouts. They build in the gate.
Reviewer B (round 1): resolved — Checked Tests.lean on the current revision: law_vec_sort_last is instantiated with a concrete update cntU (data = number of rounds a member is observed in the unit), s = 4, B = 2, m3, c = 0 and the nontrivial event 'member 2 has positive data at unit T'; law_traj is instantiated with the capped layouts via relab_vec and mcompat_cap. Both build. These are applicability checks, as stated.
Reviewer C (round 1): resolved — Checked Tests.lean on the current revision: law_vec_sort_last is instantiated with a concrete update cntU (data = number of rounds a member is observed), s = 4, B = 2, m3, c = 0 and the nontrivial event 'member 2 has positive data at unit T'; law_traj is instantiated on the capped layouts via relab_vec and mcompat_cap. The gate builds them. This documents applicability (not numeric probabilities), as the author says.

### Issue C3 (reviewer C, severity minor) — WITHDRAWN: by reviewer C: Same as C1: the 'necessary' bullet is replaced by 'cannot be dropped in general (negative control)'; the evidence no longer contradicts any claim.
Location: PR.md title ('multi-compatible exactly when the members fit') and the mcompat_sort_last bullet ('The fit is necessary: see the negative control in Tests')
Problem: Overclaim: only 'members fit ⇒ MCompat' is proved. The converse is false in general: when c ∉ V (mLast_of_not_mem) or c is already the entry-order-last member, the two layouts coincide, so they are multi-compatible even when the members do not fit (Evidence/NotExactly.lean, VALID). The negative control shows that the fit cannot be dropped in general (one counterexample), not that it is necessary. Fix: 'are multi-compatible when the members fit' and 'the fit cannot be dropped in general (negative control)'.
Evidence Evidence/NotExactly.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.compat_without_fit
import Pool.P0178.Tests

open Finset Pool.P0178

/-- The members `{0, 1}` do NOT fit in 2 slots under `m3` (they need 3), yet the entry-order and copy-last layouts
are multi-compatible when the copy is the entry-order-last member (`c = 1`) — the layouts are then identical.
So "multi-compatible exactly when the members fit" fails in the 'only if' direction. -/
theorem Ev.compat_without_fit :
    ¬ MFits 2 Tests.m3 0 ({0, 1} : Finset (Fin 3)) ∧
      Pool.P0163.MCompat (mSort 2 Tests.m3 0 {0, 1}) (mLast 2 Tests.m3 1 0 {0, 1}) := by
  refine ⟨by unfold MFits; decide, ?_⟩
  have e : mLast 2 Tests.m3 1 0 ({0, 1} : Finset (Fin 3)) = mSort 2 Tests.m3 0 {0, 1} := by
    unfold mLast mSort Pool.P0105.lastList
    rw [show ({0, 1} : Finset (Fin 3)).erase 1 = {0} by decide, Finset.sort_singleton, if_pos (by decide),
      Tests.s01]
    rfl
  rw [e]
  intro o; rfl

```
Author (round 1): [concede] Same fix as A1; wording 'the fit cannot be dropped in general (negative control)' adopted.
Reviewer A (round 1): resolved — Same as A1: the 'necessary' wording is withdrawn in favour of 'cannot be dropped in general (negative control)', which matches the Tests.
Reviewer B (round 1): resolved — Same as A1/C1: 'necessary' replaced by 'cannot be dropped in general (negative control)', which is what the Tests show.
Reviewer C (round 1): resolved — Same as C1/A1: the 'necessary' claim is withdrawn and replaced by 'cannot be dropped in general (negative control)'.

### Issue C4 (reviewer C, severity minor)
Location: Tests.lean
Problem: (From step 1.) The headline law theorems (law_traj, law_fits, law_vec_sort_last) are not instantiated; tests cover only the layout lemmas. Coverage point only (their hypotheses are generic).
Author (round 1): [fixed] Same as C2: law_vec_sort_last and law_traj instantiated in Tests.lean.
Reviewer A (round 1): resolved — Same as C2: headline law theorems are now instantiated in Tests.lean.
Reviewer B (round 1): resolved — Same as C2: the headline law theorems are now instantiated in Tests.lean.
Reviewer C (round 1): resolved — Same as C2: the headline law theorems are now instantiated in Tests.lean (kernel-checked).


## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands