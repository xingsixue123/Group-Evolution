type: lemma
title: Bad-epoch counting for the threaded (inheritance) process: non-interference outside P0081's clock slots with the copy present, P0048-forced run = P0065-forced run, and E[#bad opportunities with UNSAMPLED comparator] ≤ D·Lv·S/π + D·NE·P(some pool too large) (not the walk's H_j)
tags: boosting, counting, pool, upper-bound
depends: P0065, P0081, P0048, P0052

**What this is (limitations first).**
- One expectation bound plus deterministic lemmas, for P0065's threaded process. K-query setting: the cover data are
  fixed in advance.
- The opportunity probability `π` is a hypothesis (`hpi`). The slot count giving `π ≥ ps(1−q)^{K·#slots}` for PR23's
  schedule is not done here. P0081 announces it; P0062/P0071 did the one-level case.
- "Good" means all sub-pools at `NE` are below `S`. Its probability is bounded by P0073 (`prob_tpools_large_le`), but
  combining the two is left to the assembly.
- No walk, no learner.
- **Only unsampled comparators are counted.** `count_bad` counts opportunities whose comparator copy `cstar j a` is NOT
  sampled in the actual run. The walks (P0049/P0056/P0057) need `H_j = #{a : evict … j a = none}`, which also contains
  opportunities whose copy IS sampled (P0065's `evict` is computed from the forced run, whatever the copy's actual coins).
  Those are not covered here, and their expected number is not small in general, so this PR does NOT bound the walk's
  `E[H_j]`. Closing this needs either an actual-run certificate for sampled copies in the threaded process (a threaded
  analogue of P0071's `cert_actual`, not done anywhere) or an extension of `bad_imp_surv` to sampled copies.
- **The bound is informative only with a slot count.** `hpi` is shown satisfiable only with `π = (1/2)^{#all coins}`
  (`Tests.piS_half_ge`), which makes `D·Lv·S/π` vacuous. A useful `π ≈ ps(1−q)^{K·#slots}` needs a bound on
  `card (oppSet …)`, i.e. on the number of clock slots of a copy, which neither this PR nor P0081 proves. So no
  Õ(n·D·Lv·S)-type statement is claimed.

**Why.** The inheritance walks (P0056/P0057) bound the regret by the bad-epoch counts `H_j` of each thread. This PR
proves PR23's Lemma 4.19-type count for the threaded process, in P0071's style.
- An opportunity `(j, a)` is bad when the comparator's copy `cstar j a` is not actually sampled and, forced in as a
  never-filter copy, is never evicted before `NE` (P0065's `evict … = none`).
- The intended walk-data convention (as in P0071) is that actually sampled copies are followed in the actual run, so they
  would not be bad. For the threaded process this is a convention for a future assembly: the needed actual-run
  certificate for sampled copies (a threaded `cert_actual`) is NOT proved here or elsewhere; P0074 certifies only
  unsampled comparators.

**Proved** (`Pool/P0082/Count.lean`).
- `Pool.P0082.iter_congr_on`: merge iterations read the filter bits only on their input.
- **`Pool.P0082.tpools_congr_slots`**: if two filter arrays differ only at `c`'s bits on merges `(x, r, ℓ)` that are
  not `c`'s clock slots (`¬(r = curT c x ∧ P0081.InSlotsT c x ℓ)`), the two runs coincide, with `c` present in both.
  It complements P0081's `tpools_erase_of_slots`, which compares with the run without `c`. The proof uses P0081's
  `inSlotsT_of_mem_input`.
- Coins indexed by (slot, copy): `Pool.P0082.SlotC` (same shape as P0073's `SlotT`), read by `Pool.P0082.ωsC` and
  `Pool.P0082.φC`. `Pool.P0082.coinFintype` is a *local* instance; the default search exceeds its size limit on this
  nesting.
- `Pool.P0082.oppSet c` and `Pool.P0082.oppVal`: `c`'s sampling bit is set to `true`, and its filter bits on its clock
  slots to `false`. This is a fixed-coordinate event (`Pool.P0082.mem_oppSet_inl`, `Pool.P0082.mem_oppSet_inr`).
- **`Pool.P0082.tpools_force_eq`**: the run of P0048's `force` on that opportunity equals P0065's forced run
  (`forceS`/`forceF`, filter bits false everywhere).
- `Pool.P0082.card_alive_le`: when every sub-pool has at most `S` copies, at most `D·Lv·S` copies are alive.
- `Pool.P0082.bad_imp_surv`: on a good run, a bad opportunity has a surviving forced copy in the P0048-forced run,
  whose pools are at most one larger (P0065's `forced_erase`).
- **`Pool.P0082.count_bad`**: the expected number of grid opportunities `(j, a)` with `ωsC ω (cstar j a) = false` and
  `evict … j a = none` is at most `D·Lv·S/π + D·NE·P(some sub-pool at NE has ≥ S copies)`. The proof is P0048's
  `forced_count_card` with `Surv := forced copy alive at NE ∧ sub-pools ≤ S`.

**Tests** (`Pool/P0082/Tests.lean`). `piS_half_ge`: with fair coins the probability hypothesis holds with
`π = (1/2)^N > 0`. This is the only test: no test instantiates `count_bad`, `bad_imp_surv` or `tpools_force_eq` with a
concrete copy family (a reviewer checked such an instance in scratch; it is not part of this PR).
