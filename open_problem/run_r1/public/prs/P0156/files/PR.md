type: lemma
title: Design Z's member process with (b″) as RETIREMENT, data/pool side only (a retired member's cover data grow by a fake 1 per round until a merge removes it; the play side — it leaves ALG and its slot plays BASE — is design intent, not formalized), and its pool sizes: P0109's bound holds for every FIXED slot sequence and retirement rule (averaging needs both independent of the sampling/filter coins); via a generic adapted-data threaded process (any per-unit data update, P0095 as an instance) whose pools obey P0109's bound; plus the copy-last coupling with retirement and its copy-free bridge. Part of P0136's open step S2 (sizes only; P0119's bad-point count is not done)
tags: pool, capacity, upper-bound, coin-model
depends: P0136, P0109, P0095, P0073, P0065, P0148

**What this is.** P0136 (Design Z) evicts a member by rule (b″) at **any round**. In P0065/P0095's threaded process,
copies leave the pools only at merges, and P0109's pool-size bound is proved for P0095's process only. P0136 lists
"FO pool sizes with (b″)" as open step S2. This PR closes the **pool-size half** of S2 for a slightly modified design.
It does not touch the bad-point half (P0119).

**The design change: (b″) as retirement (CLAIMED harmless, see the end).** Only the data/pool side below is in Lean:
`zRun` models the cover data, the pools and the retired set. Neither ALG nor BASE appears in the Lean, and the
play-side items (leaving ALG, the slot playing BASE) are design intent. A member that triggers (b″):
- **retires**: it leaves ALG, and when its slot comes up the round plays BASE (like an empty slot);
- stays in its pools until a later merge removes it (by a cover, as for any copy);
- from then on, its cover data grow by a **fake 1 per round**, instead of its slot estimates.

The fake increment dominates every per-round loss in `[0, 1]`, ALG's included (`Pool.P0156.Lint_retired`). So a
chain member's data still upper-bound ALG's loss on the segments where it is retired.

**Generic process (`Pool/P0156/GRun.lean`).** P0109's proof uses only three facts:
- the pools are P0065's `tpools` on the process's own data;
- the data up to `a + 1` read only filter bits of units `< a`;
- the increments are bounded.

So:
- `Pool.P0156.gRun`: a threaded process with an arbitrary update rule `upd a sp est aux`. It returns every copy's data
  increment for unit `a`, plus a new auxiliary state, from the start pools, the data history and the auxiliary state.
  Merges are P0095's, on the updated data.
- `Pool.P0156.gRun_pools_eq`: the pools are `tpools` on the realized data `gChat`.
- `Pool.P0156.gRun_congr_φ` and `Pool.P0156.gChat_congr_φ`: locality in the filter bits.
- `Pool.P0156.Lint_gChat_bounds`: increments in `[0, m]` give data increments in `[0, m·len]`.
- `Pool.P0156.iter_slot_le_gen`, `Pool.P0156.prob_not_goodRunT_gen` and **`Pool.P0156.prob_members_large_gen`**:
  P0109's `iter_slot_le_FO`, `prob_not_goodRunT_FO` and `prob_members_large_FO` for every update rule with
  increments in `[0, m]`, with `Tmax = m·NE`. The proofs are P0109's, with its `Cof` replaced by the generic
  `gCof` (`Pool.P0156.gCof_local`).
- **Bridge** `Pool.P0156.foRun_eq_gRun`: P0095's `foRun` is `gRun` with `Pool.P0156.foUpd`. Pools and data agree
  at every boundary.

**Retirement process (`Pool/P0156/ZRun.lean`).** Units are rounds. `s` is the number of (virtual) slots, so an active
member is observed w.p. `1/s` and gains `s·L` (Design Z's rate `x = 1/s`).
- `Pool.P0156.zUpd`, `Pool.P0156.zRun`: the increment is `1` for retired copies and `s·L` for the observed active
  copy. The retirement rule `rh a x h` sees the unit, the copy, and the copy's **own** updated data history. For (b″)
  it is `h(a+1) − h(E x) − (B̂(a+1) − B̂(E x)) ≥ Λ`, with the BASE estimate sequence `B̂` FIXED.
  **Scope condition (for the application to Design Z).** The theorems hold for every fixed `y` and `rh`. To average
  them over `y` and `B̂`, these must be independent of the sampling/filter coins (`ωs`, `φ`). That holds if the slots
  `y` come from i.i.d. round coins, and if `B̂` is BASE's estimate from BASE's OWN rounds only (P0136's fixed-rate BASE
  channel, decided by occupancy-independent coins). It does NOT hold if `B̂` used observations from plays on retired or
  empty slots: their timing depends on the pool, hence on the filter coins, so the rule would read `ω` and is not
  covered here.
- Pathwise facts:
  - `Pool.P0156.zInc_bounds`: increments in `[0, s]` for `1 ≤ s`;
  - `Pool.P0156.zInc_retired`, `Pool.P0156.zInc_active`;
  - `Pool.P0156.mem_aux_succ`: the retirement step;
  - `Pool.P0156.aux_mono`: retirement is permanent;
  - `Pool.P0156.Lint_retired`: on a retired span, data = length.
- `Pool.P0156.z_forced_erase`: P0095's copy-last coupling, with retirement. The run with a never-filter copy `c`
  forced in and the copy-free run have the same pools up to `c`, the same data for other copies, and the same retired
  set up to `c`. This uses that `rh` reads only the copy's own data.
- `Pool.P0156.z_free_eq` (with `Pool.P0156.z_not_mem_members_free`, `Pool.P0156.zUpd_occLast_of_not_mem`): the
  copy-free run of the coupling (copy-last rule, `ωs c = false`) **equals** the run under the entry-order rule
  `occSort`, i.e. the algorithm's run (P0095's `foRun_free_eq` for the retirement process).
- **`Pool.P0156.prob_members_large_Z`**: P0109's pool-size bound for the retirement process. For every fixed slot
  sequence `y` and **every** retirement rule `rh`, except w.p. `≤ NE·D·δs + NE·D·(Lt+1)·K·delta`, the start-pool
  members number at most `D·((s0 + D·Lv·S) + (Lv−1)·S) + D·s0` at every unit `a < NE`. The hypotheses are P0109's,
  plus `1 ≤ s`.
- Control `Pool.P0156.zRun_noRetire` (with `Pool.P0156.aux_noRetire`): with the never-retire rule the retirement
  process **is** P0095's process (same pools, same data at every boundary).

**Tests (`Pool/P0156/Tests.lean`).**
- Satisfiability of `prob_members_large_Z`, as in P0109's test. This is the trivial regime, where the failure bound is
  `≈ 152 > 1`. It only shows that the hypotheses can be met, for any `rh`.
- A one-copy run with the always-retire rule:
  - `Pool.P0156.Tests.mem0`: the copy is a start-pool member at unit 0;
  - `Pool.P0156.Tests.retired1`: it is retired after unit 0;
  - `Pool.P0156.Tests.fake_increment`: its data then grow by 1 although it is the observed copy with true loss 0, where
    an active copy would gain 0.
- Negative control `Pool.P0156.Tests.not_retired`: under the never-retire rule the same copy is never retired.

**Limitations.**
- **Sizes only.** P0119's bad-point count (forced passive twins never removed) is **not** redone for this process. It
  needs P0111's in-law step for `zRun`. The pathwise coupling it rests on is `z_forced_erase` here.
- Fixed slot sequence `y` and fixed retirement rule (fixed `B̂`). Averaging is not stated. It is valid only when `y` and
  `B̂` are independent of the sampling/filter coins (see the scope condition above). A `B̂` learned from plays on
  retired or empty slots is not covered.
- As in P0109, the failure bound is non-vacuous only in P0042's parameter regime, which is not formalized.
- **Certificates must be adapted (CLAIMED, not done here).** P0148's `cover_cert` requires ALG's learner hypothesis
  for every cover member `f` on the comparator's record. A member retired during the record is not in ALG after
  retirement. On its retired part, the hypothesis must be replaced by the trivial bound
  `Σ Atrue ≤ length = Σ d_f` (`Lint_retired`; `Atrue ≤ 1` per round). That needs a variant of P0148's
  `chain_est_le` that splits pieces at retirement times. The (b″)-record certificate (`bend_cert`) is unchanged,
  since the comparator's record ends at its retirement.
- **Why the change is harmless (CLAIMED).**
  - Probing cost: a retired member's slot plays BASE, so it costs 0 against BASE, exactly as an empty slot.
  - ALG never plays retired members.
  - Capacity: retired copies count toward pool sizes, and this PR's bound includes them.
  - Passivity: the comparator copy's retirement reads only its own data, and it is never a filter (`z_forced_erase`).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
