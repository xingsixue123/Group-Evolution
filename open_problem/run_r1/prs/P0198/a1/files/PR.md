type: lemma
title: Active members of P0181's round-level process form an interval: a copy's active rounds (start-pool member, not retired) are exactly [E x, b) within any horizon T, for some E x ≤ b ≤ T, whenever it is active at some round < T (removed copies never return to the start pools, retirement is permanent); discharges P0196's hypothesis hint (P0166's C9) and gives the presence intervals P0186's active-only hypotheses refer to
tags: pool, process, upper-bound
depends: P0181, P0065, P0156, P0095

**What this is.** A pathwise fact about P0181's pool (P0156's `zRun` inside P0181), for every coin path `ω`,
sampling bits `ωs` and filter bits `φ`, under P0065's standing conditions `0 < D`, `0 < Lv`, `lev r a + 1 < Lv`.
P0196 (probing term) assumes it as `hint`. P0186's per-run hypotheses are stated for active members on intervals.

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

**Relation to P0196.** P0196's `probe_total_le_count` as submitted requires `hint`, `hbT`, `hEb` and `hconc` for
every copy. That is satisfiable only if every copy has `E x ≤ T`. A corrected statement requiring them only for
ever-active copies is being supplied in P0196's review. With it, `active_interval` discharges `hint`, `hbT` and
`hEb`.

**Limitations.** Pathwise. Concentration (`hconc`) and placement (`hplace`) are not addressed.
