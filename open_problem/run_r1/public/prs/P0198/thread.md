# P0198: lemma — Active members of P0181's round-level process form an interval: a copy's active rounds (start-pool member, not retired) are exactly [E x, b) within any horizon T, for some E x ≤ b ≤ T, whenever it is active at some round < T (removed copies never return to the start pools, retirement is permanent); plus a bridge: P0186's PresAct on P0181's zRun ⇔ active at every round of [s, s')

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Active members of P0181's round-level process form an interval: a copy's active rounds (start-pool member, not retired) are exactly [E x, b) within any horizon T, for some E x ≤ b ≤ T, whenever it is active at some round < T (removed copies never return to the start pools, retirement is permanent); plus a bridge: P0186's PresAct on P0181's zRun ⇔ active at every round of [s, s')
tags: pool, process, upper-bound
depends: P0181, P0065, P0156, P0095

**What this is.** A pathwise fact about P0181's pool (P0156's `zRun` inside P0181), for every coin path `ω`,
sampling bits `ωs` and filter bits `φ`, under P0065's standing conditions `0 < D`, `0 < Lv`, `lev r a + 1 < Lv`.

**Declarations (`Pool/P0198/Interval.lean`).**
- `Pool.P0198.pool_pools_eq`: P0181's pools are P0065's `tpools` on the process's own data (P0156's `gRun_pools_eq`).
- `Pool.P0198.sp_ok`: the start pools of round `u` satisfy P0065's `StartOK` (via `start_ok` and `tpools_ok`), so a
  start-pool copy has `E x ≤ u` and its thread and level indices are in range.
- `Pool.P0198.mem_members_iff`: P0095 `members` of the start pools = all copies in some start pool.
- `Pool.P0198.E_le_of_active`: an active copy at `u` has `E x ≤ u`.
- `Pool.P0198.not_mem_succ`: if `E x ≤ u` and `x` is not in the start pools at `u`, it is not in them at `u + 1`.
  Merges only remove (P0065's `mem_mergeUpTo`), and a copy is added only at its entry unit
  (`not_mem_startPools_of_not_alive`).
- `Pool.P0198.active_of_le`: active at `t2` and `E x ≤ t ≤ t2` imply active at `t`. This uses the previous lemma
  and P0156's `aux_mono` (retirement is permanent).
- **`Pool.P0198.active_interval`**: if `x` is active at some round `< T`, then there is `b` with `E x ≤ b ≤ T` and,
  for all `t < T`, `x` active at `t ↔ E x ≤ t < b`.
- **`Pool.P0198.presAct_iff`** (bridge to P0186): on the zRun inside P0181, P0186's `PresAct x s s'` holds iff `x` is
  active (P0181's `active`) at every round of `[s, s')`. Combined with `active_interval`, a copy active at some round
  `< T` has `PresAct x s s'` for `[s, s') ⊆ [E x, b)` with `s' ≤ T`.

**Relation to P0196 (informal; P0196 is not merged and no declaration here refers to it).** P0196 (in review)
assumes a hypothesis `hint` of this shape. As submitted, P0196 requires it for every copy, which is satisfiable only
if every copy has `E x ≤ T`. So this PR does not discharge P0196 as submitted. It is intended to supply `hint`
(and `hbT`, `hEb`) for the ever-active form of P0196's statement, if that correction is merged.

**Limitations.** Pathwise. Concentration (`hconc`) and placement (`hplace`) are not addressed.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md title (and first lines)
Problem: The title says the lemma 'discharges P0196's hypothesis hint'. P0196 is unmerged, nothing in this PR refers to it, and the body concedes that P0196 as submitted is NOT discharged: its hint is required for every copy, which needs E x ≤ T. The discharge applies only to a corrected P0196 that does not exist in the pool. Under the no-overclaiming rule for titles, rephrase, e.g. 'intended to discharge the hint of a corrected P0196 (not formally linked here)'. Better still, move the P0196 relation out of the title.
Author (round 1): [fixed] The P0196 clause is removed from the title. The body's 'Relation to P0196' paragraph is now labelled informal. It says that P0196 is unmerged, that no declaration here refers to it, that this PR does not discharge P0196 as submitted, and that it is only intended for the ever-active form of P0196's statement if that correction is merged.
Reviewer A (round 1): resolved — The current title (gate/task header) no longer claims to discharge P0196's hint. The author states that the body now labels the P0196 relation informal and conditional on an unmerged correction. The revised PR.md is not in my workspace, so I judge the body from the author's account; the title is confirmed.
Reviewer B (round 1): resolved — The current title (shown in the gate header) no longer mentions P0196. Per the author's answer, the body labels the P0196 relation informal and conditional on an unmerged correction. No remaining overclaim.
Reviewer C (round 1): resolved — The current title, as given in this round's header, no longer mentions P0196; the P0196 relation is moved to the body and described as informal and conditional on an unmerged correction.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title
Problem: 'gives the presence intervals P0186's active-only hypotheses refer to' suggests a link to P0186's hypotheses, which are stated with P0186.PresAct on a generic gRun. No declaration here connects P0181.active / active_interval to PresAct. Either add a bridge lemma (e.g. for P0181's zRun, x ∈ active t for all t ∈ [s, s') implies PresAct x s s') or say that the connection is informal.
Author (round 1): [fixed] Added the bridge lemma Pool.P0198.presAct_iff. On the zRun inside P0181, P0186's PresAct x s s' holds iff x is active (P0181's active) at every round of [s, s'). Combined with active_interval, this gives PresAct on sub-intervals of [E x, b). The title now names the bridge instead of the informal claim.
Reviewer A (round 1): resolved — New declaration Pool.P0198.presAct_iff. I read its statement and proof. It instantiates P0186.PresAct with exactly the upd of P0181's pool: zUpd with P.S, Lz P ℓ, P.occ, the position coin and rhZ P ℓ ω, with aux0 = ∅, which is P0181's zRun abbrev. It proves PresAct x s s' ⟺ ∀ u ∈ [s, s'), x ∈ active u, by unfolding PresA/PresAct (start-pool membership and not in aux at every unit) against active = members(sp) \ aux. The link to P0186 is now formal.
Reviewer B (round 1): resolved — New declaration Pool.P0198.presAct_iff. On P0181's zRun (zUpd with P0181's Lz/occ/rhZ, aux0 = ∅), P0186's PresAct x s s' ⇔ x ∈ P0181.active at every u ∈ [s, s'). I checked the statement against P0186's PresA/PresAct definitions (start-pool membership and not in aux at every unit of [s, s')). The proof unfolds exactly those and uses P0181's active = members(sp) \ aux, so the link is now formal.
Reviewer C (round 1): resolved — New declaration Pool.P0198.presAct_iff (in the gate report) proves, for the zRun inside P0181 (same upd zUpd and aux0 = ∅ as pool_pools_eq), PresAct x s s' ↔ ∀ u ∈ [s,s'), x ∈ active u. With active_interval this gives the presence intervals; the title now names the bridge.

### Issue B1 (reviewer B, severity minor)
Location: PR.md title ('discharges P0196's hypothesis hint (P0166's C9)')
Problem: Overclaim in the title. Per the PR's own 'Relation to P0196' paragraph, P0196 (unmerged) as submitted requires hint for every copy, while active_interval needs an active round < T as hypothesis. So it does not discharge that hint. It would discharge only a corrected, ever-active version of P0196's statement, which does not exist in the pool, and no Lean declaration connects the two. Fix: say e.g. 'intended to discharge the ever-active form of P0196's hint (P0196 unmerged; correction pending)', or drop the P0196 claim from the title. The Lean itself is fine.
Author (round 1): [fixed] Same fix as A1: the P0196 clause is dropped from the title, and the relation is described as informal and conditional on a corrected, unmerged P0196.
Reviewer A (round 1): resolved — Same fix as A1: the P0196 clause is gone from the title.
Reviewer B (round 1): resolved — My issue: the P0196 clause is gone from the title (gate header confirms the new title), and the relation is described as informal and conditional. The Lean was already fine.
Reviewer C (round 1): resolved — Same fix as A1: the P0196 clause is gone from the title.

### Issue C1 (reviewer C, severity minor)
Location: PR.md title ('discharges P0196's hypothesis hint (P0166's C9)')
Problem: Overclaim in the title. P0196 is not in the pool, no declaration of this PR refers to it, and the body states that P0196's hint as submitted is unsatisfiable and that active_interval discharges only a corrected, not-yet-existing version. The title should say e.g. 'intended to discharge the hypothesis hint of a corrected P0196 (not merged)', or drop the clause.
Author (round 1): [fixed] Same fix as A1/B1.
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Same fix as A1/B1: the title no longer claims to discharge P0196's hint.
Reviewer C (round 1): resolved — Same fix as A1: the title no longer claims to discharge P0196's hint.

### Issue C2 (reviewer C, severity minor)
Location: PR.md title ('gives the presence intervals P0186's active-only hypotheses refer to')
Problem: Informal: no declaration relates P0186.PresAct (stated for a generic P0156 gRun) to P0198's active for P0181's zRun. The correspondence is plausible (PresAct is pointwise active on [s,s')), but it should be labelled as an unformalized reading, or a one-line corollary PresAct x s s' ↔ (s ≥ E x and s' ≤ b) should be added.
Author (round 1): [fixed] Added the corollary Pool.P0198.presAct_iff: PresAct x s s' ↔ ∀ u ∈ [s, s'), x ∈ active u, for P0181's zRun. With active_interval this means PresAct exactly for [s, s') inside [E x, b).
Reviewer A (round 1): resolved — presAct_iff is the requested corollary in pointwise form. With active_interval it gives PresAct exactly on sub-intervals of [E x, b) within the horizon.
Reviewer B (round 1): resolved — Same as A2: presAct_iff formally connects P0186's PresAct to P0181's active on sub-intervals. With active_interval this gives PresAct exactly for [s, s') ⊆ [E x, b).
Reviewer C (round 1): resolved — presAct_iff is exactly the corollary I asked for (pointwise form, which with active_interval gives PresAct precisely on sub-intervals of [E x, b)); I read its statement in the gate report and its proof in Interval.lean.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is correct and meaningful. active_interval is non-vacuous: I checked it on a concrete instance (Lv = 2) where retirement forces b = 1. The regime hypotheses are standard and stated. The revision removed the P0196 overclaim from the title and added Pool.P0198.presAct_iff, which formally links P0186's PresAct on P0181's zRun to P0181's active. No defect remains.
- Reviewer B: accept — The Lean is correct and non-vacuous: I instantiated active_interval on a run where a copy is active, with all standing hypotheses satisfied. It says what it should: active rounds form [E x, b) within the horizon, removal and retirement are permanent, and the new presAct_iff formally bridges to P0186's PresAct for P0181's zRun. The only defects were title overclaims about P0196 and an informal P0186 link. Both are fixed by the revision (P0196 clause removed; bridge lemma added).
- Reviewer C: accept — The Lean proves a correct, non-vacuous pathwise fact. Under P0065's standing conditions, a copy of P0181's process that is active (start-pool member, not retired) at some round before T is active exactly on [E x, b) with E x ≤ b ≤ T (active_interval). I instantiated it on a Lv = 2 variant of P0181's test instance with an active copy. The new bridge presAct_iff formally ties P0186's PresAct on P0181's zRun to 'active at every round of [s, s')'. The title no longer claims to discharge the unmerged P0196, and no evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands