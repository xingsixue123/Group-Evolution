type: lemma
title: The threaded K-query pool learner as a P0064 machine (definition + memory bound): P0078's bounded state (≤ Ns copies) holding P0065's thread/level sub-pools, a pairwise loss table and P0096's integer Hedge data per copy and dyadic level; update = P0052 merges with table-rebuilt covers + P0065 inheritance/sampling + a P0096-style capped Hedge step (equality with P0096 not proved); log₂|S| ≤ Ns·log₂(|ι|·2^{Lt+1}·HB+1) + Ns²·log₂(TT+1)
tags: machine, boosting, pool, memory, upper-bound
depends: P0064, P0078, P0096, P0089, P0065, P0068, P0052, P0051

**Limitations first.**
- **Definition and memory only.** No correspondence theorem: it is NOT proved here that the machine runs P0065's
  threaded process with P0089's Hedge (no analogue of P0078's `run_inv`). "Designed to run" below is a statement of
  intent, checked only on inspection, by one-step unfolding lemmas (`unitEnd_fst`, `unitEnd_table`,
  `unitEnd_hedge`, `decH_unitEnd`) and by the behavioural tests. The correspondence is a planned follow-up.
- **The Hedge step is P0096-style, not P0096's step.** It is a new, capped definition (uniform prior, ℕ-valued grid
  sums with `toNat`, caps `NN`, `MM`); its equality with P0096's `stepR` is not proved.
- **K-query, clocked.** `Ns` free queries per day. The update reads the day index (`t = 0`, unit `t − 1`, merge
  schedule `Bt r ∣ a+1`, `lev r a`, dyadic block ends `2^l ∣ a+1`). The memory bound counts the state set only: a
  homogeneous machine (P0001's `withClock`, as in P0021/P0084/P0087) needs `log₂(T+1)` more bits. Day `0` plays an
  arbitrary arm.
- **Memory bound = log₂ of the state count** (P0064 `memBits_toQ` and P0078 `card_PState_le`). It is polylog only
  for polylog `Ns, D, Lv, L` and for `TT, NN, MM` polynomial in `T`. No parameters are chosen here.
- **Overflow, capacity and the intended regime (not enforced by `Prm`).** `mach` and `memBits_mach_le` are stated for
  all parameters, including degenerate ones. If more than `Ns` copies are present, `validate` resets the state. The
  definition is designed for, and the follow-up correspondence will need, all of the following; outside them it
  silently saturates or truncates:
  - `0 < D` and `0 < Lv` (else `Lt = 0` by truncated subtraction; with `Lv = 0`, `pl` is always `∅` and the pools are
    never read back). The Basic lemmas assume these.
  - `lev r a + 1 < Lv` for every merge (else `mkP` drops the merged copies at level `lev r a + 1`, as found in P0072's
    review).
  - `lev r a ≤ Lf` for every merge (else `φz` gives constant-false filter coins and the merge covers nobody).
  - Caps large enough that `capF` never saturates: `TT` and `NN` at least the number of days, `MM` at least the
    largest grid sum (about `NE·(η/δ + 1/2)`); and a horizon at most `2^L` (P0089's dyadic blocks; beyond it the
    level-`L` blocks keep restarting).
  - `0 ≤ η` and `0 < δ`: then `Pool.P0104.kM_nonneg` gives `kM ≥ 0`, so the `toNat` in `unitEnd` is exact.
  The cover data `Cm` and the play use only the stored data.

**Why.** P0091 gives the expected regret of P0065's threaded process for any learner that satisfies P0086's
interval hypothesis. P0089 together with P0096 gives such a learner in integer form. To turn these into a
`QMachine` regret bound (and, via P0021/P0015, a single-query rate), one needs a finite-state machine that
runs both. This PR defines it, following P0072/P0078's design for the one-level baseline.

**The machine** (`Pool/P0104/Machine.lean`).
- `Pool.P0104.Prm` bundles the parameters.
- The state is `Pool.P0104.St p = Pool.P0078.PState ι p.Lt p.Ns p.TT p.BB`:
  - sub-pools `(r, ℓ)`, `r < D`, `ℓ < Lv`, flattened to `D·Lv` slots (`Pool.P0104.pl`, `Pool.P0104.mkP`,
    `Pool.P0104.pl_mkP`);
  - a pairwise table;
  - per copy a Hedge code, `Pool.P0104.hEquiv : Fin (BB+1) ≃ (Fin (L+1) → Fin (NN+1) × Fin (MM+1))`, with
    `Pool.P0104.decH`, `Pool.P0104.encH`, `Pool.P0104.decH_encH`, `Pool.P0104.hN` and `Pool.P0104.hM`.
- Play: `Pool.P0104.playL`, Hedge over the specialists `(c, l)` of the pool with weights
  `Pool.P0104.wM = exp(−η·n + δ·m)` (uniform prior). Helpers: `Pool.P0104.armW`, `Pool.P0104.totW`,
  `Pool.P0104.sum_armW`.
- Queries: `Pool.P0104.qry`, the arms of the sorted pool (`Pool.P0104.lst`). Bits: `Pool.P0104.bitOf`.
- Update: `Pool.P0104.unitEnd` (end of unit `a`, day `a+1`) does the following.
  - The table adds the day's bits, and the Hedge data add the bits and the grid increment `Pool.P0104.kM`
    (rounded log-ratio of the awake masses).
  - Every thread `r` with `Bt r ∣ a+1` runs P0052's `mergeUpTo` on its levels `0..lev r a`. The filter coins
    come from the day's coin (`Pool.P0104.φz`), and the cover data `Pool.P0104.Cm` are rebuilt from the table.
  - P0065's `startPools` does inheritance and sampling for unit `a+1` (`Pool.P0104.ωz`).
  - A specialist whose copy is present before and after and whose block does not end keeps its data. Others
    start at `(0,0)`, and the table entries of new copies are `0`.

  Day 0 is `Pool.P0104.initRaw`. `Pool.P0104.validate` resets invalid data. The coin law is `Pool.P0104.qd`
  (`ps` on sampling bits, `q` on filter bits).
- **`Pool.P0104.mach`** is the `Pool.P0064.QCoinAlg n p.Ns`.
- **`Pool.P0104.memBits_mach_le`**: `memBits ≤ Ns·log₂(|ι|·2^{Lt+1}·HB + 1) + Ns²·log₂(TT + 1)`, where
  `HB = ((NN+1)(MM+1))^{L+1}`.

**Basic lemmas** (`Pool/P0104/Basic.lean`), used by the correspondence.
- `Pool.P0104.InRange`, `Pool.P0104.pl_eq_of`, `Pool.P0104.mem_U_mkP`.
- `Pool.P0104.mergeUpTo_congr_time`: merges at the end of unit `a` read only the filter coins of time `a`.
- `Pool.P0104.Cm_bp` and **`Pool.P0104.agreeOn_Cm`**. Suppose the table holds the true losses since each pool
  copy's entry. Then `Cm` and the true cumulative losses agree on every interval between breakpoints (P0068
  `AgreeOn`/`bp`), so P0078's `mergeUpTo_congrC` gives the true merges.
- `Pool.P0104.lst_length_le`, `Pool.P0104.mem_lst` and **`Pool.P0104.bitOf_eq`**: on valid data, the queried bit of
  a pool copy is its arm's loss bit.
- `Pool.P0104.P1of`, `Pool.P0104.unitEnd_fst`, `Pool.P0104.unitEnd_table` and `Pool.P0104.unitEnd_hedge` unfold the
  update. `Pool.P0104.decH_unitEnd` decodes the Hedge reset rule (a specialist continues iff its copy was present
  before and its dyadic block does not end), `Pool.P0104.unitEnd_table_new` gives zero table entries for new copies,
  and `Pool.P0104.kM_nonneg` shows the `toNat` truncation is inactive for `η ≥ 0`, `δ > 0`. These three follow
  reviewer A's evidence.

**Tests** (`Pool/P0104/Tests.lean`). The concrete instance `prmEx` has copy type `Fin 4`, two threads and
`Ns = 3`.
- `memBits_instance`.
- `decH_encH_instance`.
- `capF_caps` (control: saturation at the cap, exact below it).
- `pl_mkP_instance`, and `pl_out_of_range` (negative control: level `2 ≥ Lv` is never stored).
- Behaviour of the update on the instance:
  - `initRaw_samples` (all coins true: copy `0`, entry unit `0`, is in the day-0 pool) and `initRaw_none` (negative
    control: all coins false gives an empty pool);
  - `hedge_resets` (at the end of unit `1` the level-1 specialist restarts at `(0,0)`) and `hedge_continues`
    (at the end of unit `0` the level-2 specialist of a copy present before and after continues);
  - `table_new` (a copy entering the pool starts with zero table entries).
  No test runs a merge that evicts a covered copy.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
