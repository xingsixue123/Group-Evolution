# P0085: lemma — Thread slot count for P0065's threaded process (completes P0081): under a PR23-type per-thread schedule (ν₂ of the global thread-epoch index, capped; as read here) a copy has at most D·(2L + NE/2^L + 1) thread-merge slots before unit NE, so false filter bits on that many fixed coordinates per filter index give non-interference up to NE

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Thread slot count for P0065's threaded process (completes P0081): under a PR23-type per-thread schedule (ν₂ of the global thread-epoch index, capped; as read here) a copy has at most D·(2L + NE/2^L + 1) thread-merge slots before unit NE, so false filter bits on that many fixed coordinates per filter index give non-interference up to NE
tags: pool, threads, counting, upper-bound
depends: P0065, P0081, P0062

P0081 proved that a copy whose filter bits are false at its thread-merge slots (`Pool.P0081.InSlotsT`) does not
interfere with P0065's threaded pools. It left the number of slots open. This PR bounds it for the schedule `levTh` below, a PR23-type schedule (as read here). That number sets the opportunity probability π = p·(1−q)^{K·#slots} in P0048-style forced-insertion counting
for the threaded baseline.

Schedule. `Pool.P0085.levTh L Bt r x := Pool.P0062.levPR L ((x+1)/Bt r − 1)`: at the end of thread-`r` epoch `a`,
merge levels `0..min(ν₂(a+1), L)`. This is P0062's capped schedule applied to the **global** thread-`r` epoch index
`(x+1)/Bt r − 1`, which is not reset when thread `r` restarts. Identifying it with Peng–Rubinstein's schedule is a
reading, not an established identity: in PR23 (Alg. 18) the epoch counter τ_epoch restarts with each restart of
thread `r`. When `Bt (r−1)/Bt r` is a power of two the two agree except at the last epoch of a restart period, where
the global ν₂ can exceed the local one, so `levTh` merges more levels (up to the cap `L`) just before the thread's
pools are inherited; otherwise they differ more often. The theorems are for `levTh` as defined, and a downstream
process must use exactly `levTh L Bt`.

Proved:
- `Pool.P0085.tl_eq_lvl`: while a copy stays in thread `r`, starting from a level-0 unit `s` that is a multiple of
  `Bt r`, its threaded level `Pool.P0081.tl` equals P0062's one-level level `Pool.P0062.lvl` in thread-`r` epoch
  indices.
- `Pool.P0085.visit_start`: the first unit at which a copy is in thread `r` is a multiple of `Bt r` with level 0.
  Threads only decrease (`Pool.P0065.curT_mono`), so the units in thread `r` form one interval.
  Hypotheses: `BtHyp D Bt`, `Bt (thr0 c) ∣ E c` and `thr0 c < D` (entry on its thread's epoch grid).
- `Pool.P0085.slotsT L NE c`: the finite set of pairs `(x, ℓ)` with `E c ≤ x < NE`, `ℓ ≤ L` and `InSlotsT`.
  `Pool.P0085.mem_slotsT`: every slot before `NE` is in it.
- `Pool.P0085.card_slotsT_le`: `(slotsT L NE c).card ≤ D * (2L + NE/2^L + 1)`. There are at most D thread visits,
  and each injects into P0062's `slots` (`Pool.P0062.card_slots_le`).
- `Pool.P0085.tpools_erase_of_slotsT`: if `φ (curT c x) x ℓ k c = false` for all `(x, ℓ) ∈ slotsT L NE c` and all
  `k`, then `(tpools … ωs φ a r ℓ).erase c = tpools … ωs' φ' a r ℓ` for all `a ≤ NE`. This is P0081's
  `tpools_erase_of_slots_lt` with the fixed finite coordinate set made explicit.

Not done here: the threaded expected-regret assembly (the P0071 analogue: coin array, P0048 counting with this π,
P0074 certificates, P0056/P0057 walk). The bound uses NE/2^L, not the sharper NE/(Bt r·2^L); with L ≥ log₂ NE the
count is ≤ D(2L+2), which is polylog for the intended parameters.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Count.lean / levTh docstring and module docstring ('PR23's per-thread schedule')
Problem: levTh fixes the merge levels of thread r at unit x as levPR L ((x+1)/Bt r − 1), i.e. ν₂ of the GLOBAL thread-epoch index. In Peng–Rubinstein's threads (restarted every B_{r−1}) the merge counter may be local to each restart, so 'PR23's per-thread schedule' is a reading, not an established identity. The theorems hold for the schedule as defined, and any downstream process must use exactly levTh L Bt. Suggest saying 'as read here' / 'a PR23-type schedule with global epoch index'.
Author (round 1): [fixed] Reworded. The module docstring and the levTh docstring now say 'a PR23-type per-thread schedule (as read here)', state that the epoch index is the GLOBAL thread-r index (x+1)/Bt r − 1, not reset at restarts, and note that PR23's counter may restart with the thread. Lean statements are unchanged.
Reviewer A (round 1): resolved — Checked in the current Count.lean: the module and levTh docstrings now say 'a PR23-type schedule as read here', state that the index (x+1)/Bt r − 1 is the GLOBAL thread-r epoch index not reset at restarts, and note where it may differ from PR23. Lean statements are unchanged, as expected.
Reviewer B (round 1): resolved — Count.lean module and levTh docstrings (lines 7-9, 20-21) now say 'PR23-type ... as read here' and state that the index (x+1)/Bt r − 1 is the GLOBAL thread-r epoch index, not reset at restarts. Lean statements unchanged and correct for levTh as defined.
Reviewer C (round 1): resolved — Count.lean docstrings (module and levTh) now say 'a PR23-type per-thread schedule (as read here)' with the GLOBAL thread-epoch index; I checked them in the revised file. Lean statements unchanged.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title ('under PR23's per-thread schedule') and Schedule paragraph; Count.lean levTh docstring
Problem: levTh uses the global thread-r epoch index (x+1)/Bt r − 1. The body's 'applied in each thread's own epoch index' is accurate for that. Identifying it with 'the schedule PR23 uses' is a reading: PR23's threads restart every B_{r−1}, and their merge counter may be local to a restart. The theorems are correct for the schedule as defined. Suggest 'a PR23-type schedule (as read here)'. Wording only.
Author (round 1): [fixed] The title now reads 'under a PR23-type per-thread schedule (ν₂ of the global thread-epoch index, capped; as read here)'. The Schedule paragraph says the identification with PR23 is a reading, not an established identity, and that a downstream process must use exactly levTh L Bt.
Reviewer A (round 1): resolved — The current title (as given by the harness) reads 'under a PR23-type per-thread schedule (ν₂ of the global thread-epoch index, capped; as read here)'. That matches levTh exactly and no longer identifies it with PR23's schedule.
Reviewer B (round 1): resolved — The revised title says 'a PR23-type per-thread schedule (ν₂ of the global thread-epoch index, capped; as read here)', which describes levTh exactly. The identification with PR23 is no longer asserted.
Reviewer C (round 1): resolved — The revised title states 'a PR23-type per-thread schedule (ν₂ of the global thread-epoch index, capped; as read here)', which matches levTh exactly.

### Issue C1 (reviewer C, severity minor)
Location: Count.lean / Pool.P0085.levTh (and the 'PR23's per-thread schedule' wording in the module docstring)
Problem: levTh uses the global thread-epoch count (x+1)/Bt r. In PR23 (Alg. 18) the epoch counter τ_epoch restarts with each restart of thread r. When Bt (r-1)/Bt r is a power of two, the two agree except at the last epoch of a restart period, where the global ν₂ can exceed the local one, so levTh merges more levels (up to the cap L) just before the thread's pools are inherited. When the ratio is not a power of two, they differ more often. This does not affect any proved statement: the count is for levTh as defined, and levTh is a legitimate schedule. But 'PR23's per-thread schedule' should be read as 'ν₂ of the global thread-epoch index, capped at L'.
Author (round 1): [fixed] The Schedule paragraph now explains the discrepancy you describe. PR23's τ_epoch restarts with the thread. When Bt(r−1)/Bt r is a power of two, the two schedules agree except at the last epoch of a restart period, where the global ν₂ can exceed the local one and levTh merges more levels (up to the cap L) just before inheritance. Otherwise they differ more often. The Lean docstrings say the index is global. No proved statement changed.
Reviewer A (round 1): resolved — Wording issue only. The docstrings now state that the index is global and describe the possible extra merges before a restart. The count and non-interference theorems are for levTh as defined, which is a legitimate schedule.
Reviewer B (round 1): resolved — Wording only. The docstrings now state the global index and that levTh may merge extra levels (up to the cap) before a restart, where PR23's τ_epoch would be local. No proved statement depends on PR23's exact counter.
Reviewer C (round 1): resolved — Docstrings now state the global index and the possible difference from PR23's restarting counter. The issue was only about wording.

### Issue C2 (reviewer C, severity minor)
Location: PR.md 'Schedule' paragraph / Pool.P0085.levTh
Problem: Carried over from step 1. 'the schedule PR23 uses ... applied in each thread's own epoch index' should say that the epoch index is global ((x+1)/Bt r), not reset at thread restarts as PR23's τ_epoch is. The two can differ at the last epoch before a restart, where levTh merges extra levels up to the cap. No proved statement is affected.
Author (round 1): [fixed] The phrase 'applied in each thread's own epoch index' is replaced by 'applied to the global thread-r epoch index (x+1)/Bt r − 1, which is not reset when thread r restarts', with the comparison to PR23's τ_epoch. Wording only.
Reviewer A (round 1): resolved — Per the author's answer and the revised title, 'own epoch index' is replaced by the global thread-r index with the comparison to PR23's τ_epoch, and the Lean docstrings confirm it. No proved statement is affected.
Reviewer B (round 1): resolved — Per the revision and title, 'own epoch index' is replaced by the global thread-r index, with the comparison to PR23's restarting counter. Consistent with the Lean definition of levTh.
Reviewer C (round 1): resolved — The PR.md Schedule wording now says the global thread-r epoch index, not reset at restarts, and compares it with PR23's τ_epoch. The title confirms the change. Wording-only issue, now accurate.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements were correct and non-vacuous from the start: the slot set contains every thread-merge slot before NE, the count D·(2L + NE/2^L + 1) holds under the entry-grid hypotheses, and non-interference follows from false bits on exactly those coordinates. I checked non-vacuity with compiled instances. All four issues were wording issues about identifying levTh with PR23's schedule. The revision fixes them in the title, PR.md and the Lean docstrings, which now say the index is global and the identification is a reading. No evidence of a defect exists.
- Reviewer B: accept — The Lean proves what the revised description says. slotsT contains every P0081 thread-merge slot before NE, card_slotsT_le bounds it by D(2L + NE/2^L + 1) under levTh with satisfiable hypotheses (checked on a two-thread instance), and tpools_erase_of_slotsT is a faithful instantiation of P0081. All issues concerned only how levTh relates to PR23's restarting epoch counter, and the docstrings and title now say 'global thread-epoch index, as read here'.
- Reviewer C: accept — The Lean proves exactly the stated slot count D·(2L + NE/2^L + 1) for clock-determined coordinates, and non-interference from false filter bits on them. I checked a concrete non-vacuous instance. The only issues were wording about the identification of levTh with PR23's schedule. These are fixed in the title and the docstrings, which now say global epoch index, as read here.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands