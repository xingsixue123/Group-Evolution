type: lemma
title: The walk outcomes of Design Z's retirement process satisfy P0135's walk hypothesis HypB (P0166's component C6, for P0156's one-slot-per-unit zRun on the unit grid): for each grid opportunity, read in its own forced copy-last run, the outcome is (b″)-retirement at its first retired boundary e (reporting the thread curT after the inheritance at e), else P0065's eviction time on the forced run's own data, else bad; covered outcomes inherit P0065's hypI_evict facts, retired ones satisfy blt/bnc by curT's monotonicity, and bad outcomes have evict = none (P0164/P0170's bad notion); deterministic
tags: walk, upper-bound, pool, design
depends: P0135, P0164, P0065, P0156, P0166

**Limitations up front.**
- **Process.** This is P0156's `zRun`: one observed slot per unit, every member at the same rate. It is not P0150's
  thread-dependent rates or multi-slot rounds. Those are P0166's C4′ and are not done here. HypB itself is about
  removal and retirement times only, so the same proof should carry over once that process is defined (CLAIMED).
- **No free copies.** The finest-continuous outcome is `g = bad` everywhere. This is P0166 §1.1's unit-grid design:
  (b″) is checked at unit ends, a unit is the finest epoch, so every boundary lies on the finest grid. A process with
  mid-unit (b″)-ends is not covered.
- Deterministic and pathwise in the coins. There are no probabilities and no certificates. The (b″) witness at a
  retirement time (that `rh` fired at `e − 1`) is not extracted here. P0156's `mem_aux_succ` gives it, together with
  the copy's absence from the retired set at its entry, which is not proved here.

**Why.** P0166's roadmap lists C6, "`HypB` for the concrete process", as open. It is the bridge from the pool process
to P0135's walk, and from there to P0137/P0153's counts and cost assembly. This PR is that bridge for the merged
retirement process.

**Definitions (module `Pool.P0183.ZHyp`).**
- `Pool.P0183.fz j a`: the forced copy-last `zRun` of the comparator copy `cstar j a`. The copy is forced in with
  `forceS`, made never-filter with `forceF`, and placed last with `occLast`. This is exactly P0164's forced run.
- `Pool.P0183.Cz j a`: the cover data of that run, i.e. its `gChat`.
- `Pool.P0183.retT j a`: the first boundary `e ∈ (a, T]` at which the copy is in the run's retired set, if any.
- **`Pool.P0183.zOut τ r`** is P0135's outcome function `t τ r`:
  - `bev e (curT … e)` if `retT = some e`;
  - otherwise `cov e` if P0065's `evict` on the data `Cz` is `some e`;
  - otherwise `bad`.

**Proved.**
- **`Pool.P0183.hypB_zOut`**: under P0065's `BtHyp` and the hypotheses of `hypI_evict` (`0 < Lv`,
  `lev + 1 < Lv`, the copy indexing `hE`, `hthr`) and `Bt 0 ∣ T`, we have `HypB D T Bt zOut (fun _ => .bad)`.
  - The covered fields `lb`, `ub`, `edvd`, `align` come from P0065's `hypI_evict.key`, applied to each
    opportunity's own forced data.
  - `blt` comes from `retT_spec` and `curT_le_thr0`.
  - `bnc` comes from `curT_le_canonT` and `canonT_le_of_dvd`: after a crossed boundary of level `i`, the current
    thread is `≤ i`.
- `Pool.P0183.retT_spec`: `retT = some e → a < e ≤ T`.
- `Pool.P0183.evict_none_of_bad`: a `bad` outcome has `evict = none` in the forced run. This is P0164's bad-point
  notion, so for opportunities whose comparator copy is not sampled, P0164/P0170's count bounds the walk's bad grid
  outcomes. How sampled opportunities are counted is P0164's business and is not changed here.
- `Pool.P0183.zOut_of_retT_some` and `Pool.P0183.zOut_of_retT_none`: the two branches of `zOut` (retirement takes
  precedence).

**Tests (module `Pool.P0183.Tests`).**
- Non-vacuity: `hypB_zOut`'s hypotheses hold on a one-copy, one-thread instance (`ι = Fin 1`, `D = 1`, `Lv = 2`,
  `T = 1`), for any retirement rule, slot sequence and coins.
- **Negative control `entry_thread_violates`**: an outcome that reports a retirement with the copy's entry thread
  `1` after crossing a level-0 boundary violates `HypB.bnc`. So reporting `curT` (the thread after inheritance) is
  needed, as P0135's convention says.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
