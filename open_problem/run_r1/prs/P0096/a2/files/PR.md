type: lemma
title: A finite-data recursion reproduces P0089's perturbed sleeping Hedge exactly: two integers per AWAKE specialist (loss, summed grid increments of the normaliser) give P0089's weights with |ρ_t| ≤ δ/2, with explicit ranges, and the stored data evolves by an explicit step when awake sets are intervals (true for P0089's dyadic specialists without re-entry)
tags: hedge, machine, finite-precision, upper-bound
depends: P0089, P0019

**Limitations first.**
- **No machine object, no finite state space, no memory bound.** The stored data has type `ι → Option (ℕ × ℤ)`, indexed by
  ALL specialists; it is not a finite type, and an encoding that lists only the awake specialists (with their indices) is
  not done. "Two integers per awake specialist" is a design statement, not a theorem. No `QMachine`/`QCoinAlg` is built here, and memory is not counted in bits. The result is
  a finite-data recursion (`stepR`) together with its correspondence to P0089, plus ranges for the integers. A pool
  machine that embeds this recursion is future work.
- **Integer losses.** `b t i : ℕ`. P0001's binary losses are the intended case. For `[0,1]`-valued real losses, and
  for importance-weighted loss estimates (not integers), this PR does not apply as stated; a separate rounding/scaling
  argument would be needed.
- **`stR_succ` needs `NoRewake`.** No specialist may wake again after falling asleep. For P0089's `specAw` this holds
  when presence has no re-entry (`specAw_noRewake`). P0065's pools have no re-entry
  (`Pool.P0065.not_mem_startPools_of_not_alive`), but that instantiation is not done here. Without the hypothesis
  the conclusion fails (test `rewake_breaks`).
- **Rounding precision.** `kinc` uses Mathlib's real `round` of a real logarithm. "Finite data" means that the
  state is integers. The rounding is not done in finite-precision arithmetic.

**Why.** P0089 bounds the regret of sleeping Hedge whose normaliser is perturbed by `e^{ρ_t}`, `|ρ_t| ≤ δ`. Its
docstring marks as CLAIMED that a finite-state machine runs this algorithm. This PR proves only the data-recursion part
of that claim: an integer recursion with explicit ranges that reproduces P0089's weights exactly, with perturbation
`|ρ_t| ≤ δ/2` (rounding to the nearest grid point). Building the finite-state machine (encoding, memory bound) is future
work.

**Proved** (`Pool/P0096/State.lean`).
- Definitions:
  - `Pool.P0096.wOf q η δ σ i = q i·exp(−η·n i + δ·m i)`;
  - `Pool.P0096.kinc` = `round(log(awakeMass/expMass)/δ)`;
  - `Pool.P0096.st`, the integer state, which updates an awake specialist by `(n, m) ↦ (n + b, m + kinc)`;
  - `Pool.P0096.ρM t = δ·kinc t − log(ratio t)`.
- **`Pool.P0096.pw_eq_wOf`**: `pw q η aw b ρM t = wOf q η δ (st t)` for every `t`, with no hypothesis beyond
  `q > 0`.
- **`Pool.P0096.abs_ρM_le`**: `|ρM t| ≤ δ/2` for `δ > 0`.
- `Pool.P0096.pprob_eq`: P0089's play distribution, computed from the integer state.
- Ranges, when `b ≤ bmax` and `η ≥ 0`:
  - `Pool.P0096.ratio_bounds`: `1 ≤ ratio ≤ exp(η·bmax)`;
  - `Pool.P0096.kinc_bounds`: `0 ≤ kinc ≤ η·bmax/δ + 1/2`;
  - `Pool.P0096.st_bounds`: `n ≤ t·bmax` and `0 ≤ m ≤ t·(η·bmax/δ + 1/2)`.

  Informally (not proved): the two integers of an awake specialist take about `log₂(t·bmax) + log₂(t·(η·bmax/δ + 1))`
  bits; a machine must also store or recompute which specialists are awake (their indices or the schedule `aw`).
- Storage of awake specialists only:
  - `Pool.P0096.NoRewake`, with `Pool.P0096.NoRewake.and`, `Pool.P0096.NoRewake.window` and
    **`Pool.P0096.specAw_noRewake`** (P0089's aligned dyadic specialists, when presence has no re-entry);
  - `Pool.P0096.st_of_never`;
  - `Pool.P0096.stR`, which keeps the data of awake specialists only (`none` otherwise), and `Pool.P0096.wR`.
  - `Pool.P0096.stepR` is an explicit step:
    - a specialist awake at both `t` and `t+1` adds its loss and the grid increment computed from the stored data;
    - a newly awake specialist starts at `(0, 0)`;
    - asleep specialists are dropped.
  - **`Pool.P0096.stR_succ`**: under `NoRewake`, `stR (t+1) = stepR (stR t) (aw t) (aw (t+1)) (b t)`.
  - `Pool.P0096.pprob_eq_stR`: the play distribution is a function of `stR t`.
- `Pool.P0096.machine_regret` (name aside, about the recursion, not a machine): P0089's `pert_sleeping_hedge_regret` for this run, with `δ/2`.

**Tests** (`Pool/P0096/Tests.lean`).
- `st_two` (computed).
- `pw_eq_instance` and `abs_ρM_instance`.
- `aw2_noRewake`, `stR_succ_instance`, `stR_succ_window` (positive controls): `NoRewake` holds for concrete schedules and
  `stR_succ` applies to them.
- `not_noRewake` and `rewake_breaks` (negative control). A specialist that wakes again has true data `≠ (0,0)`,
  while `stepR` restarts it at `(0,0)`. So `stR_succ` fails without `NoRewake`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
