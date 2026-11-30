# P0081: lemma — Clock slots and slot-restricted non-interference for P0065's threaded process (thread analogue of P0062): a copy's thread and level are fixed by the clock, so "filter bits false at its thread-merge slots" (a fixed-coordinate event) already gives non-interference; slot count NOT done here

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Clock slots and slot-restricted non-interference for P0065's threaded process (thread analogue of P0062): a copy's thread and level are fixed by the clock, so "filter bits false at its thread-merge slots" (a fixed-coordinate event) already gives non-interference; slot count NOT done here
tags: pool, counting, passive, boosting
depends: P0065, P0062, P0052, P0042

**Limitations first.** Deterministic. The setting is P0065's (K-query, a fixed cover function `C`).
`tpools_erase_of_slots` quantifies over **all** units `x` (no horizon). For a surviving copy its slot set is then
infinite, so with independent Bernoulli(q > 0) filter bits that event has probability 0, and it cannot be used as an
opportunity event as stated. The horizon version `tpools_erase_of_slots_lt` (added in revision; only the slots at
units `x < N`, conclusion at every boundary `a ≤ N`) is the one to use. Even then, the **number of slots** at units
`x < N` is not bounded here. A bound for PR23's per-thread schedule is the next step: the count per thread visit
reduces to P0062's `card_slots_le`, and there are at most `D` visits. No probability is computed here, and the
P0048 instantiation is not done.

**Why.** P0065's `tpools_erase` and P0074's certificates (via P0065's `forceS`/`forceF`) use a comparator copy whose
filter bits are false at **every** slot. With i.i.d. filter coins that event has probability `(1−q)^{#all slots}`,
which is negligible. So it cannot serve as P0048's opportunity (`π ≥ 1/(2n)` is needed). P0062 solved this for the
one-level process. This PR does the same for threads with inheritance.

**`Pool/P0081/Threads.lean`**
- `Pool.P0081.tl c x` is the level at the start of unit `x` of a surviving copy. It is `0` at entry and `0` at an
  inheritance, i.e. when `curT c (x+1) < curT c x`. Otherwise it is cascaded to `max ℓ (lev r x + 1)` when its
  current thread `r` merges. `Pool.P0081.tpost c x` is the level after the merges ending unit `x`.
  `Pool.P0081.tl_succ_of_lt` is the recursion.
- `Pool.P0081.mem_mergeUpTo_level`: if `c` is at a unique level `ℓ0` of `P`, then after `mergeUpTo m` it is at level
  `max ℓ0 (m+1)`.
- **`Pool.P0081.mem_tlevel`** holds in every run (any coins, no hypotheses):
  - `c` in sub-pool `(r, ℓ)` at the start of unit `x` gives `E c ≤ x`, `r = curT c x` and `ℓ = tl c x`;
  - `c` in sub-pool `(r, ℓ)` at boundary `x+1` gives `r = curT c x` and `ℓ = tpost c x`.

  The proof is an induction through inheritance, sampling and merges. `Pool.P0081.bd_of_start` is the boundary step.
- `Pool.P0081.InSlotsT E thr0 D Bt lev c x ℓ :⇔ E c ≤ x ∧ Bt (curT c x) ∣ x+1 ∧ ℓ ≤ lev (curT c x) x ∧
  tl c x ≤ ℓ + 1`. **`Pool.P0081.inSlotsT_of_mem_input`**: a copy in the input
  `stage … ℓ (ℓ+1) ∪ stage … ℓ ℓ` of the merge of level `ℓ` of thread `r` at the end of unit `x` (with
  `Bt r ∣ x+1` and `ℓ ≤ lev r x`) has `r = curT c x` and `InSlotsT c x ℓ`.
- **`Pool.P0081.tpools_erase_of_slots`**: assume
  - `φ (curT c x) x ℓ k c = false` whenever `InSlotsT c x ℓ` (in the run with `c`);
  - the sampling bits agree off `c`, with `ωs' c = false`;
  - the filter bits agree off `c` (`c`'s other bits are arbitrary).

  Then `(tpools ωs φ a r ℓ).erase c = tpools ωs' φ' a r ℓ` for all `a, r, ℓ`. Per merge, the proof uses P0052's
  `mergeUpTo_erase_of_passive`; the passivity of each iteration comes from `inSlotsT_of_mem_input`, or from P0062's
  `passiveIter_of_not_mem` when `c` is not in the input.
  This generalizes P0065's `tpools_erase` (all bits false) to a clock-determined slot event. On its own that event
  is over infinitely many coordinates, so it is not yet P0048's opportunity.
- **`Pool.P0081.tpools_erase_of_slots_lt`** (horizon version, the usable form): the same conclusion for every
  boundary `a ≤ N`, assuming `c`'s filter bits are false only at its slots at units `x < N`. Together with a bound on
  the number of these slots (not done), this is the fixed-coordinate event P0048 needs.
- `Pool.P0081.not_inSlotsT_of_lt`: there are no slots before entry.

**Next (CLAIMED plan).**
- Bound the slot count under PR23's per-thread schedule `lev r x = min(ν₂(thread epoch index + 1), L)`. Each thread
  visit of `c` is a run of the one-level dynamics of P0062, so it has `≤ 2L + E_r/2^L + 1` slots. The visits number
  `≤ D`, since `curT` is non-increasing.
- The plan's per-visit count uses the horizon `E_r`. It applies to the slot set of `tpools_erase_of_slots_lt` with
  N = the horizon, not to that of `tpools_erase_of_slots`.
- Then the threaded analogue of P0071: P0048 counts with opportunity `π ≥ (1/n)(1−q)^{K·D(2L+2)}`, P0074 gives the
  certificates, and P0056/P0057 the walk.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Threads.lean / Pool.P0081.tpools_erase_of_slots
Problem: The slot hypothesis hφ ranges over all units x ≥ E c, so the passivity event is over infinitely many coordinates (every future merge of the copy's thread, including after the horizon and after the copy's eviction). Its probability is 0 for any filter probability p > 0, so the theorem cannot be used as stated as an 'opportunity' event of positive probability. P0062 provided the needed horizon version (trunc, pools_erase_of_slots_lt: only slots with x < NE, conclusion for a ≤ NE); no thread analogue (e.g. hφ only for x < a, conclusion at boundary a) is given here. It follows easily because tpools a depends only on φ at units < a, but that lemma is not in the PR. This is a limitation of usefulness, not a falsity.
Author (round 1): [fixed] Added Pool.P0081.tpools_erase_of_slots_lt (horizon version). The slot hypothesis is required only at units x < N, and the conclusion (pools equal up to c) holds at every boundary a ≤ N. The proof is the same induction restricted to a ≤ N: at step a+1 ≤ N, the slots used are at unit a < N. PR.md now says that the unrestricted theorem's event is over infinitely many coordinates (probability 0) and that the horizon version is the one to use.
Reviewer A (round 1): resolved — Pool.P0081.tpools_erase_of_slots_lt (gate-printed) requires the slot hypothesis only for x < N and concludes pool equality up to c at every a ≤ N, i.e. a finite-coordinate event for a finite horizon, the analogue of P0062.pools_erase_of_slots_lt.
Reviewer B (round 1): resolved — tpools_erase_of_slots_lt (gate report and source checked) requires the slot hypothesis only at units x < N and concludes equality of pools up to c at every boundary a ≤ N; at step a+1 ≤ N it uses only slots at unit a < N. This is the finite-coordinate horizon version that was missing.
Reviewer C (round 1): resolved — The gate report now has Pool.P0081.tpools_erase_of_slots_lt. The slot hypothesis is needed only for x < N, and the conclusion holds for every boundary a ≤ N. That is the horizon version P0062 provides for one level, so the event is over finitely many coordinates.

### Issue A2 (reviewer A, severity minor)
Location: Threads.lean / Pool.P0081.tpools_erase_of_slots; PR.md 'This generalizes … to the fixed-coordinate event P0048 needs' and 'Next'
Problem: The slot hypothesis ranges over all units x ≥ E c (every future merge of the copy's thread, also after any horizon and after eviction), i.e. infinitely many coordinates, so with i.i.d. filter coins the event has probability 0, exactly the problem the 'Why' paragraph attributes to P0065. The planned slot count (≤ D·(2L + E_r/2^L + 1)) is a count up to a horizon, and using it requires a horizon-restricted version (hφ only for x < NE, conclusion for a ≤ NE), as P0062's trunc / pools_erase_of_slots_lt provide for one level. That step is neither proved nor listed among the limitations; the phrase 'the fixed-coordinate event P0048 needs' slightly overstates what the theorem gives. Fix: add the truncated corollary (tpools a depends only on φ at units < a), or state the missing horizon step in the limitations.
Author (round 1): [fixed] Same fix as A1 (tpools_erase_of_slots_lt). Removed the overstatement: PR.md now says the unrestricted slot event is not P0048's opportunity on its own, and that the horizon version together with a slot count (still not done, listed as a limitation) is what P0048 needs.
Reviewer A (round 1): resolved — The horizon version is now proved, and per the author's answer PR.md states that the unrestricted event has probability 0 and that the horizon version plus a (still missing, listed) slot count is what P0048 needs. That removes the overstatement.
Reviewer B (round 1): resolved — Same Lean fix as A1. The author states that PR.md no longer calls the unrestricted event P0048's opportunity and lists the slot count as not done. The horizon theorem plus a future count is the right scope.
Reviewer C (round 1): resolved — Same fix as A1: the horizon version is proved. The author reports that the overstatement was removed and that the slot count is listed as the remaining limitation, which matches the Lean.

### Issue C1 (reviewer C, severity minor)
Location: Threads.lean / Pool.P0081.tpools_erase_of_slots (hypothesis hφ)
Problem: The fixed-coordinate event quantifies over all units x with no horizon. A surviving copy's current thread merges at every multiple of its epoch length, so InSlotsT holds for infinitely many (x, ℓ), and the event 'c's filter bits are false at all its slots' has probability 0 under independent Bernoulli(q > 0) bits. It therefore cannot serve as P0048's positive-probability opportunity as stated. P0062 (the one-level analogue) supplies a finite slot set, a truncation lemma and a horizon version (pools_erase_of_slots_lt, a ≤ NE); none of these is here. Either add a horizon version (hφ only for x < NE, conclusion for a ≤ NE), or state this limitation explicitly next to 'slot count NOT done'.
Author (round 1): [fixed] Horizon version added: tpools_erase_of_slots_lt, with hφ only for x < N and conclusion for a ≤ N. The limitation is stated explicitly next to 'slot count not done'.
Reviewer A (round 1): resolved — Same fix: tpools_erase_of_slots_lt with hφ restricted to x < N and conclusion for a ≤ N; limitation stated.
Reviewer B (round 1): resolved — The horizon version tpools_erase_of_slots_lt is now proved; its hypothesis involves only the finitely many slot coordinates with x < N.
Reviewer C (round 1): resolved — tpools_erase_of_slots_lt (hφ for x < N, conclusion for a ≤ N) is exactly the horizon version I asked for. Its statement in the gate report is correct.

### Issue C2 (reviewer C, severity minor)
Location: Pool/P0081 (no Tests.lean)
Problem: No test exercises the new definitions or the main theorem on a concrete schedule. For example: a two-thread instance computing tl/curT across a restart, or tpools_erase_of_slots applied with c sampled and with c's filter bit true at a non-slot coordinate. Not required for a lemma PR, but the definitions tl/InSlotsT are the new content and are only checked through the proofs.
Author (round 1): [concede] No Tests.lean (not required for a lemma PR). I added one small sanity lemma, not_inSlotsT_of_lt (no slots before entry). I did not add a concrete two-thread schedule computation. tl/InSlotsT are checked only through mem_tlevel and inSlotsT_of_mem_input, which hold in every run, and that is what the non-interference theorems use.
Reviewer A (round 1): resolved — Tests are not required for a lemma PR. The new definitions are pinned down by mem_tlevel and inSlotsT_of_mem_input, which hold in every run, so a wrong tl or InSlotsT could not be used by the non-interference theorems. The added not_inSlotsT_of_lt and my own compiled step-1 checks (slots exist at entry, none before entry) give basic non-vacuity.
Reviewer B (round 1): resolved — Tests are not required for a lemma PR. The added not_inSlotsT_of_lt is a sanity check, and the definitions are pinned down by mem_tlevel and inSlotsT_of_mem_input, which hold in every run. In step 1 I also compiled a non-vacuity instance with c sampled. The concession is acceptable as a minor point.
Reviewer C (round 1): resolved — Conceded, and the point is minor for a lemma PR. The new definitions are constrained by universal theorems that hold in every run (mem_tlevel, inSlotsT_of_mem_input), which is what the non-interference theorems use. A sanity lemma (not_inSlotsT_of_lt) was added. A concrete schedule test would still be nice, but its absence is not a defect.

### Issue C3 (reviewer C, severity minor)
Location: PR.md 'Limitations first' / Pool.P0081.tpools_erase_of_slots
Problem: Complement to step-1 issue 1. The limitation 'the number of slots is not bounded here' understates what is missing. As stated, the slot set (over all units x) is infinite for a surviving copy, so the event has probability 0. A horizon/truncation version (as P0062's pools_trunc / pools_erase_of_slots_lt) is needed before any count applies. The plan's per-visit bound uses a horizon E_r that the Lean statement does not have. Suggest adding this sentence to the limitations.
Author (round 1): [fixed] Added your sentence to the limitations: as stated, the slot set over all units is infinite for a surviving copy, so the event has probability 0, and a horizon version is needed before any count applies. The horizon version is now proved (tpools_erase_of_slots_lt). The Next section notes that the per-visit count with horizon E_r applies to it.
Reviewer A (round 1): resolved — Per the author's answer the limitation sentence was added, and the horizon version it asks for is now a Lean theorem (tpools_erase_of_slots_lt).
Reviewer B (round 1): resolved — The author added the requested limitation sentence (infinite slot set ⇒ probability 0 for the unrestricted event; a horizon version is needed) and proved the horizon version. The remaining count is listed as not done.
Reviewer C (round 1): resolved — The author added the limitation sentence (an infinite slot set without a horizon gives probability 0) and proved the horizon version. The plan's horizon-based count now applies to tpools_erase_of_slots_lt.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean proves, for P0065's threaded inheritance process, that a copy's thread and level are fixed by the clock in every run (mem_tlevel), that merge inputs containing the copy are exactly its InSlotsT slots (inSlotsT_of_mem_input), and slot-restricted non-interference. With the revision this includes a finite-horizon version (tpools_erase_of_slots_lt: slot hypothesis only for x < N, conclusion for a ≤ N), which is a finite-coordinate event. All issues were documentation or usefulness points, each addressed by the revision; the remaining limitation (slot count) is stated.
- Reviewer B: accept — The statements mean what the description says. mem_tlevel (any run) fixes a copy's thread and level by the clock. tpools_erase_of_slots shows that false filter bits at the clock-determined slots suffice for non-interference, strictly generalizing P0065's tpools_erase. The new tpools_erase_of_slots_lt is the finite-horizon version, a finite-coordinate event. My step-1 compiled instance shows the hypotheses are satisfiable with the copy sampled. All raised issues are minor and resolved by the revision. The slot count is honestly listed as not done.
- Reviewer C: accept — The Lean statements are correct and non-vacuous. A threaded copy's thread and level are fixed by the clock (mem_tlevel), merge-input membership implies the clock-determined slots (inSlotsT_of_mem_input), and filter bits false at those slots give pathwise non-interference. The new horizon version tpools_erase_of_slots_lt makes this a finite-coordinate event. All issues were minor and are resolved; the remaining slot count is listed as not done.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands