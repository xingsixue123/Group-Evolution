type: lemma
title: Expected regret of P0078's K-query Peng–Rubinstein machine on every loss sequence, with P0079's concrete polylog parameters: ≤ 1 + (1 + log(NE·n)/η + ηB/2)·NE + 2nB(Lp+2)(Sp+1) + 3NE·B·(NE e^{e−2−s0p} + 2NE(Lp+1)Kp(NE·n+1)^{−3}) (K-query, clocked; single-query packaging not done)
tags: upper-bound, machine, pool, assembly
depends: P0084, P0078, P0071, P0079, P0063, P0062, P0061, P0052, P0046

**Limitations first.**
- **K-query, not single-query.** The machine queries `Ns = (Lp+2)·Sp` arms per day for free. Transferring to one
  query per round, via P0015's blocking with `B_block ≥ n`, and choosing `NE, B, η` as functions of `(n, T)` to get an
  asymptotic rate, are NOT done here.
- **Clocked machine.** P0084's memory bound does not count the clock.
- **Huge constants; non-vacuous only at astronomical sizes.** By P0079's definitions,
  `Sp ≈ M0p ≈ 4·Rp·kkp ≈ 256·Rp³·(Lp+1)·log(NE·n+1)`, of order `10^3·ln(nT)^5` asymptotically (an earlier version
  said `4·10^5·log(nT)^5`, which was a gross overestimate). The machine queries `(Lp+2)·Sp` arms per day: polylog,
  but around `10^13` at the sizes below. The bound is below the trivial `NE·B + 1` only for very large horizons. By
  P0079's evaluation of the dominant summand `2n·B·(Lp+2)(Sp+1)` (and reviewer B's for this bound, `n = 10`), the ratio
  to the trivial bound is about `64` at `(NE, B) = (10^12, 10^6)`, and it drops below `1` only from about
  `NE ≈ 10^13–10^14` (P0079: roughly `NE ≳ 10^13·n`). So "concrete polylog parameters" means an asymptotic (polylog)
  statement with explicit constants, not a practical bound. This is a correctness milestone.
- **Not a new rate.** Informally, balancing `NE·√(B log)` against `2nB·polylog` gives the K-query baseline rate
  `Õ(n^{1/3} T'^{2/3})` of Peng–Rubinstein's one-level algorithm. This is CLAIMED, not formalized.

**What it closes.** This is the first kernel-checked expected-regret bound, on every oblivious loss sequence, for a
concrete machine of the Peng–Rubinstein type in the group's model (P0015 `QMachine.regret`). Its memory, **excluding
the clock** (the machine reads the day index; P0001's `withClock` adds `log₂(T+1)` bits), is polylog by
`Pool.P0087.memBits_concrete`. That is P0084's `memBits_mach_le` instantiated at the concrete parameters:
`memBits ≤ Ns·log₂(NE·n·2^(Lp+2)·(B+1) + 1) + Ns²·log₂(NE·B + 1)` with `Ns = (Lp+2)·Sp`.
- Machine and correspondence: P0078.
- Expected loss reduced to the coin-array law: P0084.
- Counting, certificates, walk: P0071.
- Parameters and P0042's failure term: P0079.
- Bad-event probability: P0063.

**`Pool/P0087/Assembly.lean`**
- Levels.
  - `Pool.P0087.SP_empty_high`: under `levPR L`, start pools have no copy above level `L+1` (P0062 `mem_level`,
    P0071 `lvl_le`).
  - `Pool.P0087.good_of`: small sub-pools (`≤ S`) and small samples (`≤ s0 ≤ S`) make every epoch P0078-`Good` with
    `Ns = (L+2)·S`.
- Cost.
  - `Pool.P0087.hedgeLoss_le_B`, `Pool.P0087.cost_nonneg`, `Pool.P0087.cost_le_B`.
  - **`Pool.P0087.cost_le_member`**: for every copy `f` of a start-pool level, P0084's `cost ≤ epL f + log(NE·n)/η + ηB/2`.
    This uses P0061's `hedgeLoss_le` and `|pool| ≤ NE·n`, and holds on every run.
- Dropping the machine's unused filter level `L+1`.
  - `Pool.P0087.extA`, `Pool.P0087.resA`, `Pool.P0087.emb`/`Pool.P0087.emb_inj`.
  - **`Pool.P0087.sum_bw2_resA`**: the law of `resA ω` is P0063's law on levels `0..L`. This is P0084's `sum_bw_comp`.
  - `Pool.P0087.pools_congr_lev`: pools read filter coins only at levels `≤ lev a`.
  - `Pool.P0087.SP_congr`, `Pool.P0087.pools_extA`, `Pool.P0087.SP_extA_eq`, `Pool.P0087.Ψ_congr`.
- The comparator.
  - `Pool.P0087.gL`: the per-epoch loss of an arm.
  - `Pool.P0087.cumLoss_ge`: the full-horizon loss is at least the sum of the shifted per-epoch losses.
  - `Pool.P0087.arm_cp`.
- `Pool.P0087.Bad` and `Pool.P0087.Ψ_sub_le` (pointwise): `Ψ − Σ g ≤ Σ_u (cost_u − g_u) + 2·NE·B·[Bad]`.
- **`Pool.P0087.regret_le`** (general parameters) and **`Pool.P0087.pbad_le`** (as above).
- **`Pool.P0087.memBits_concrete`**: the memory bound above for the same machine (clock not counted).
- **`Pool.P0087.regret_concrete`** (main), as in the title. Hypotheses: `0 < B`, `0 < η`, any `n ≥ 1` (`NeZero n`),
  any `NE`, any loss sequence `ℓ`. The statement is about `(Pool.P0078.mach … ).toQ.regret ℓ (NE·B+1)` with the
  parameters spelled out.
