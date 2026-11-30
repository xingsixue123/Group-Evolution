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
