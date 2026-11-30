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
