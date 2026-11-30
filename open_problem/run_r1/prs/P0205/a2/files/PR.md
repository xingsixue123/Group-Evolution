type: lemma
title: Locality of P0194's per-thread round-level process in the sampling and filter coins (its play at round u reads only the sampling bits of copies entering at rounds ≤ u and the filter bits of units < u), P0156's gRun reads only sampling bits of copies entering before the boundary, and coin-sum tools for P0050 coin algorithms (future coins integrate out; the total expected loss over T rounds is one coin sum over T rounds of coins)
tags: coins, locality, upper-bound, infrastructure
depends: P0194, P0176, P0156, P0065, P0050

**Why.** P0166's C10 needs a coin-law step from the machine's coins (P0201's machine for P0194's process, under
review) to P0194's round coins and P0091's Bernoulli law on the coin array. The machine draws the sampling and filter
bits round by round. P0091's array has slots for every unit, and copies may enter at any unit. To match the two, one
needs that the process up to round `u` reads only the bits it has drawn. P0194 proves locality in its round coins only.
This PR supplies locality in the sampling and filter coins and the generic coin-algorithm tools. The coin-law step itself
is future work (CLAIMED, unsubmitted, not backed by any declaration of this PR). It will depend on P0201 and its
correspondence follow-up.

**Limitations.** Infrastructure only: no probability law of the sampling/filter coins, no machine, no regret.

**Proved (`Pool/P0205/Locality.lean`).**
- `Pool.P0205.startPools_congr_ωs`: P0065's `startPools` at unit `a` reads only the sampling bits of copies with
  `E c = a`.
- **`Pool.P0205.gRun_congr_ωs`**: for every update rule, P0156's `gRun` at boundary `a` reads only the sampling bits of
  copies with `E c < a`. P0156's `gRun_congr_φ` is the filter-bit analogue.
- For P0194, with `Pool.P0205.AgreeS ωs ωs' φ φ' u` (sampling bits agree on copies with `E c < u`, filter bits on units
  `< u`) and `Pool.P0205.AgreeS'` (also on copies with `E c = u`):
  - `Pool.P0205.pool_congr_s` (boundary `u` under `AgreeS u`);
  - `sp_congr_s`, `active_congr_s`, `sA_congr_s` (induction), `occAtS_congr_s`, `algCh_congr_s` (under `AgreeS' u`);
  - **`Pool.P0205.play_congr_s`**: `play P ℓ ω ωs φ u = play P ℓ ω ωs' φ' u` under `AgreeS' u`.
- For a P0050 coin algorithm `A`:
  - **`Pool.P0205.sum_W_restrict`**: `Σ_{ω : Fin T → Y×Z} W ω · F(ω restricted to Fin k) = Σ_{ω : Fin k → Y×Z} W ω · F ω`
    for `k ≤ T`;
  - `Pool.P0205.run_congr`: `A.run ℓ ω t` reads only the coins of rounds `< t`;
  - `Pool.P0205.ext`: a finite coin sequence extended by a default coin;
  - **`Pool.P0205.sum_expLoss_eq`**: `Σ_{t<T} A.toMachine.expLoss ℓ t = Σ_{ω : Fin T → Y×Z} W ω · Σ_{t<T} ℓ_t(A.act t
    (A.run ℓ (ext ω₀ ω) t) (ext ω₀ ω t).1)` (via P0050's `expLoss_eq_coins_run`).

**Tests (`Pool/P0205/Tests.lean`).** On P0194's test process (`Pool.P0194.Tests.par`, one copy entering at round `0`,
every round a slot round):
- `filter_irrelevant` (positive control): `play_congr_s` at round `0` applies to any two filter-coin families.
- `agreeS_not_enough` (negative control): the sampling vectors `true` / `false` satisfy `AgreeS` at round `0`, but the
  plays at round `0` differ (the member's arm `0` vs BASE's arm `1`). So the clause of `AgreeS'` for copies entering AT
  round `u` is needed in `play_congr_s`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
