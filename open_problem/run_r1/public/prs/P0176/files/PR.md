type: lemma
title: Design Z's member process with PER-THREAD slots and rates and several slot rounds per unit (P0166 §2, data/pool side) with retirement, and its in-law step (P0150's N1 proper / P0166's C4′): the sorted layout (order of the copy type; entry order when copies are ordered by entry) and copy-last-within-its-thread layouts give the same weighted law of {no thread overflows ∧ G} under independent rounds (slot k of thread j with weight x_j); plus the forced-copy coupling, its copy-free bridge, and P0109's pool sizes
tags: coupling, threads, rates, retirement, upper-bound
depends: P0065, P0070, P0083, P0095, P0109, P0111, P0156, P0163

**Limitations up front.**
- **Data/pool side only**, as in P0156. ALG, BASE, the play of non-slot rounds and of empty or retired slots are not
  modelled. The per-round slot coin `RT` merges exploitation and BASE rounds into `none` (only their total weight
  `w0` enters).
- **Rates are per thread but fixed** (`xr : Fin D → ℝ`). A member is observed at the rate of the thread whose pools hold
  it at the unit's start (its current thread, P0065's `curT`). This is P0150's change 1. The unit coins `z`, the
  losses `ℓr` and the retirement rule `rh` are fixed. The laws are stated for i.i.d. unit coins with per-round weights
  `wRT` (`x_j` per slot of thread `j`, `w0` otherwise). That the weights sum to 1 is not used or checked here.
- The unit increment of an observed member is `ℓ/x_j` summed over the unit's slot rounds (importance weighting at its
  thread's rate). Unbiasedness, concentration, retirement margins and the walk are not here.
- **No bad-point count** for this process (P0119/P0164's analogue). It is the follow-up and uses
  `law_sort_last_DZ`, `dz_forced_erase` and `dz_free_eq`.
- The pool-size bound `prob_members_large_DZ` is for fixed unit coins and fixed `rh`, as in P0156.
- **"Entry order" means the order of the copy type `ι`.** `sortLay` is P0111's `occSort` per thread: it sorts a
  thread's members by the order of `ι`, which is entry order when `ι` is ordered by entry (as for the intended copy
  type). The law step holds for any order of `ι`.
- **The fake increment `Bm` of a retired copy.** The Lean only assumes `0 ≤ Bm ≤ B/x_min` (for the size bound). A unit
  here has `B` rounds, so the domination used by P0156/P0160's retired-segment certificate (fake data ≥ ALG's loss
  over the unit) needs **`Bm ≥ B`**. Downstream certificates should take `Bm = B`, which satisfies `B ≤ B/x_min`
  since `x_min ≤ 1`. Nothing here checks `Bm ≥ B`.

## What is proved (`Pool/P0176/DZProc.lean`)

**The process.**
- `RT D sl = Option (Σ j : Fin D, Fin (sl j))`: one round's type. `blockMem Lv sp j` is thread `j`'s members.
- `obsR lay sp r`: a slot round `some ⟨j, k⟩` observes `lay j (blockMem sp j) k`, together with `j`.
- `dzC`, `dzIncO`: a non-retired copy's unit increment is `Σ_t ℓ(aB+t)/x_j` over the rounds observing it; a retired
  copy gets the fake `Bm`.
- `dzUpdO`, `dzUpd` (retirement as in P0156: start-pool members whose updated own history triggers `rh`).
- **`Pool.P0176.dzRun`**: P0156's generic `gRun` with this update.

**The in-law step (N1 proper).**
- `dzStepO`, `dzRun_succ_obs`: one unit given its observations. `dzRun_congr_z`: causality in the unit coins.
- `extZ`, `trStepD`, `tr0D`, **`run_trStepD`**: the trajectory up to `T` is a P0070 `run` over unit coins
  `Fin T → Fin B → RT`.
- `wRT`, `wU` (independent rounds), `permRT` (a slot permutation per thread, acting on round types),
  `wRT_perm` (weights depend only on the thread), `obsR_perm`.
- **`Pool.P0176.trajD_law`**: if at every unit, thread and member set the two layouts are P0070-`Compat`, then every
  function of the trajectory has the same expectation. The proof is P0070's `sum_run_eq` with the blockwise
  permutation applied to every round of the unit. Thread-dependent rates need no slot blow-up and no `MCompat`:
  the permutation stays inside each thread's block, whose slots all have weight `x_j`.
- `capLay`, `sortLay`, `lastLay`, `Fits`, `obsU_cap`, `dzRun_cap_eq`, `dzRun_cap_eq'`, `NoOverflowD`, `trajD`,
  `trajD_cap`: the per-thread capped layouts (P0111's `capOcc` per block) are invisible when no thread overflows.
- **`Pool.P0176.law_sort_last_DZ`**: for every copy `c` and every trajectory event `G`, the weight of
  {no thread overflows before `T` ∧ `G`} is the same for the sorted layout in every thread and for `c` last within its
  thread. The proof applies P0111's `compat_cap` per block.

**The forced-copy coupling** (P0156's `z_forced_erase` for this process).
- `blockMem_erase`, `dzC_congr`, `obsR_last_erase`: with `c` last in its thread, the others' observations do not
  see `c`.
- **`Pool.P0176.dz_forced_erase`**: the run with a never-filter copy `c` forced in and the copy-free run have, at every
  unit, the same pools up to `c`, the same data for every other copy, and the same retired set up to `c`.
- `dz_not_mem_members_free`, `mem_blockMem_members`, **`Pool.P0176.dz_free_eq`**: when `c` is not sampled, the
  copy-last run is the entry-order run.

**Sizes.**
- `dzC_bounds`, `dzInc_bounds`: increments lie in `[0, B/x_min]` (losses in `[0, 1]`, `0 ≤ Bm ≤ B/x_min`).
- **`Pool.P0176.prob_members_large_DZ`**: P0109's member bound for this process, through P0156's
  `prob_members_large_gen` with `Tmax = B·NE/x_min`.

## Tests (`Pool/P0176/Tests.lean`)
- Unit tests of the increment: a slot round of a thread with rate `1/2` observing a copy with loss `1` adds `2`;
  a copy that is not observed gains nothing.
- A retired copy gains `Bm` whatever is observed.
- Weights are invariant under per-thread slot permutations (two threads, different rates).
- The capped sorted and copy-last layouts of a block are compatible.
- **Negative control for `NoOverflowD`** in `law_sort_last_DZ`: in a thread with one slot and two members `{0, 1}`,
  the uncapped sorted layout observes copy `0` and the copy-last layout (`c = 0`) observes copy `1`. On overflow
  the two layouts observe different copies; the capped layouts observe nothing there.
- `law_sort_last_DZ`, `dz_forced_erase` and `dz_free_eq` instantiated.
- **Joint positive control for `prob_members_large_DZ`**: every hypothesis is discharged on a concrete instance
  (`ι = Fin 2`, one thread with one slot, `B = 1`, `Bm = 1`, `x = 1`, zero losses, `NE = 2`, `R = 1`, `K = 20`,
  `M0 = S = 16`, `s0 = 2`, `δs = 0`), for every retirement rule and unit coins.

## Why it matters
P0166's C4′ asks for the copy-last coupling and the in-law step for per-thread slot sets, thread-dependent rates and
several slot rounds per unit. P0163 gives the abstract multi-slot transfer, but not P0150's thread-dependent holdings.
This PR defines P0166 §2's member process and proves C4′ for it. It is the input for the bad-point count (C5) and the
expectation assembly (C9) on this process.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
