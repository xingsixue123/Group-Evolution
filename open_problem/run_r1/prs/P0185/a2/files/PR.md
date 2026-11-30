type: lemma
title: Bad walk points of Design Z's PER-THREAD multi-slot process (P0166's C5 for P0176's dzRun; P0164/P0170 for one slot per unit): E[#opportunities whose unsampled comparator copy, forced into its own copy-last-within-thread dzRun, is never evicted before NE] ≤ D·Lv·S/π + D·NE·P(actual run not GoodAD), and in closed form with P0091's coin law ≤ D·Lv·(s0+D·Lv·S'+1)/(ps(1−q)^{K·D(2Ld+NE/2^Ld+1)}) + D·NE·(NE·D·δs + NE·D·(Lt+1)·K·delta), over sampling/filter coins and independent rounds with per-thread rates
tags: counting, pool, retirement, upper-bound
depends: P0176, P0164, P0170, P0119, P0111, P0109, P0091, P0085, P0073, P0070, P0048

**Limitations up front.**
- **The bad notion is P0119's.** It counts copies never EVICTED before `NE`: P0065's `evict … = none`, on the
  forced run's own data. A copy that retires but is not removed by a merge before `NE` also counts. So the bound is
  on a superset of "never evicted and never retired", which is what a walk ending records at retirement needs. This
  PR does not connect the count to a walk.
- **Fixed retirement rule.** `rh` is a fixed function and the fake increment `Bm` is a constant, as in P0156/P0176.
  A rule reading BASE's estimate is covered only when that estimate is independent of the members' process.
- The round weights per unit are the product `wU` of the per-round weights `wRT` (P0176). In the closed form they
  must sum to 1 (`hw1`).
- **Slot capacities: no per-thread saving.** In `prob_notGoodAD_le` and `count_bad_DZ_closed`, the hypothesis `hsl`
  asks EVERY thread's block to hold P0109's bound on ALL members:
  `D·((s0 + D·Lv·S') + (Lv−1)·S') + D·s0 + 1 ≤ sl j` for every `j`. The proof only uses `blockMem ⊆ members`. So
  the total slot count is at least `D` times the member bound, and a design with thread-sized blocks cannot use the
  closed form as is. It would need a per-thread member bound, which is not proved here. `count_bad_DZ` itself (with
  `P(¬GoodAD)` left as is) has no such hypothesis.
- Only the data/pool side, as in P0176: ALG, BASE and the play of empty slots do not appear.

## Why

P0166's roadmap lists C5, the bad-opportunity count with (b″) for the concrete process, as open. It needs C4′
(P0176, merged). P0164/P0170 did C5 for P0156's one-slot-per-unit `zRun` with i.i.d. uniform slots. P0176's `dzRun`
has per-thread slot blocks, per-thread rates `x_j` and `B` slot rounds per unit. This is the count for that process.
The expectation assembly (C9) needs it.

## What is proved (`Pool/P0185/DZCount.lean`)

- **`Pool.P0185.forced_lawD`** (per-opportunity law step). Take the slot average of "no thread overflows ∧ `c`
  survives at `NE` with small pools" in `c`'s forced copy-last run (`lastLay`). It equals `fSurvD`, the same average
  for the ENTRY-ORDER run (`sortLay`), evaluated at P0048's forced coins `force (oppSet …) oppVal ω`. Ingredients:
  P0164's `gRun_congr_slots`-type congruence and P0176's `law_sort_last_DZ`.
- `Pool.P0185.Vblk_forced_card_le`. In the forced run, each thread block has at most one more member than in the actual
  run.
- `Pool.P0185.GoodAD`: the good event, with one unit of slack for the forced copy. Every thread block has at least
  one FREE slot at every unit before `T` (`(blockMem …).card + 1 ≤ sl j`), and every sub-pool at `T` has at most
  `S − 1` copies (`card + 1 ≤ S`).
  `Pool.P0185.bad_leD`: an unsampled opportunity that is never evicted in its forced run either survives there
  without overflow (indicator ≥ 1) or the actual run is not `GoodAD`.
- `Pool.P0185.card_surv_leD`, `Pool.P0185.cap_fSurvD`, `Pool.P0185.cap_fGD`, `Pool.P0185.hper_fGD`: the capacity
  inputs of P0119's real-weighted forced count.
- **`Pool.P0185.count_bad_DZ`**: `E[#bad] ≤ D·Lv·S/π + D·NE·P(¬GoodAD)`. The expectation is over P0082's array
  weights `wtv p` and the round weights `wR (wU …)`. `π` is the hypothesis `hpi`, as in P0119.
- `Pool.P0185.sum_wU`, `Pool.P0185.sum_wU_one`, `Pool.P0185.blockMem_sub_members`.
- **`Pool.P0185.goodAD_of_goodRunT`**: P0073's good-run event and few members imply `GoodAD`.
  **`Pool.P0185.prob_notGoodAD_le`**: `P(¬GoodAD) ≤ NE·D·δs + NE·D·(Lt+1)·K·delta`. This uses P0176's
  `prob_members_large_DZ` and P0109/P0155-type sub-pool sizes.
- **`Pool.P0185.count_bad_DZ_closed`**: the closed form in the title, with P0085's schedule `levTh Ld Bt`, P0091's coin
  law `pC ps q` (P0091's `piS_geT` gives `π`), and the size parameters of P0109/P0170.

## Tests (`Pool/P0185/Tests.lean`)

- Joint-satisfiability check for `count_bad_DZ` on P0119's two-copy instance: one thread, one slot of rate 1/2, one
  round per unit. This is an instantiation only. Its right-hand side exceeds the trivial bound `D·NE = 2`, so it
  does not show that the bound is informative.
- Negative control: with no slot in a thread, no run is `GoodAD` before a positive horizon.
- Joint-satisfiability check for `count_bad_DZ_closed` on P0126's instance: one thread with 53 slots at rate 1/106,
  losses in [0,1], any retirement rule. This is an instantiation only. With `ps = 1`, `q = 0` and `δs = 0`, every
  copy is sampled, so the counted set is empty and the inequality holds trivially (its right-hand side, 70, also
  exceeds `D·NE`). It shows that the hypotheses are jointly satisfiable, not that the closed form is exercised
  non-trivially.
