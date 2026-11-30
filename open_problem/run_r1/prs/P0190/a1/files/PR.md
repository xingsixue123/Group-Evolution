type: lemma
title: A finite-state homogeneous coin algorithm for P0181's round-level process (P0166's component C10, part 1: definition, homogeneity, memory bound, tests): P0104's bounded pool state with codes = (retired flag, BASE count at entry), BASE's state and count, ALG's state, a clock; small stored action coin (position, draw, BASE action), unstored update coin (BASE update, filter and sampling bits); log₂|S| ≤ BASE's bits + Ns·log₂(|ι|·2^{Lt+1}·2(TB+1)+1) + Ns²·log₂(TT+1) + log₂((TB+1)(Tc+1)·|σA|·S·N)
tags: machine, memory, upper-bound, coin-model
depends: P0181, P0104, P0078, P0050, P0173, P0065, P0052

**Limitations first.**
- **No correspondence and no regret here.** This PR defines the machine and proves its homogeneity and memory bound.
  It does NOT prove that the machine runs P0181's process. The pathwise correspondence (an invariant `Inv u`: the stored
  start pools are P0181's `sp u`, the table holds P0181's data since entry, the codes hold the retirement set and BASE's
  count at entry, BASE/ALG/clock agree; on paths whose start pools fit in `Ns` and while the caps hold) is written and
  compiles in my scratch files (~620 lines). It will be a follow-up PR: together it exceeds the 800-line limit.
- **Design choices that the follow-up correspondence needs, not enforced by `MPar`.** No copy enters at round `0` (`E ≥ 1`):
  the initial state is deterministic and the sampling bits of round `u + 1`'s entries come from round `u`'s update coin.
  The data weights are integers: `S·Lw u x = mw u x`. Caps: `TT ≥ (u+1)·max mw`, `TB ≥ u`, `Tc ≥ u` on the horizon.
  P0104's regime (`0 < D`, `0 < Lv`, `lev + 1 < Lv`, `lev ≤ Lf`). Capacity: if more than `Ns` copies are present,
  P0104's `validate` resets the pool data (so the correspondence holds only on fitting paths).
- **Polylog only for polylog parameters.** The bound is polylog when `Ns, D, Lv, log|ι|, log TT, log TB, log Tc,
  log|σA|, log S, log N` are. No parameters are chosen here. ALG's state type `σA` is P0181's abstract one (its finite
  instance is P0102/P0177's business).
- P0104's Hedge component is unused: `pp m` sets its single Hedge level's data to (retired flag, BASE count).

**Why.** P0166 (merged roadmap) lists C10: a homogeneous `CoinAlg` with polylog state running P0181's process, so
that P0173's `StepAtIn CoinCls` can be discharged. P0181 (merged) defines the process.

**Definitions (`Pool/P0190/Machine.lean`).**
- `Pool.P0190.MPar`: P0181's `Par` and the machine parameters listed in the title.
- `Pool.P0190.pp`: P0104 parameters; `Pool.P0190.retF`, `Pool.P0190.kE`: the decoded code of a copy.
- `Pool.P0190.memb` (stored start-pool members), `Pool.P0190.retS`, `Pool.P0190.actv`.
- State `Pool.P0190.St`, action coin `Pool.P0190.Yc`, update coin `Pool.P0190.Zc`.
- `Pool.P0190.playM` (via `bA`, `armM`, `occM`, `chM`): P0181's play rule on the stored data.
- `Pool.P0190.βM` (increments), `Pool.P0190.kBn` (BASE count after the round), `Pool.P0190.rhM` (rule (b″): the clock
  `u` has `Bmin ∣ u+1` and `Λ x u ≤ (table x x + βM x) − (cB·kBn − cB·kE x)`), `Pool.P0190.retN`,
  `Pool.P0190.poolUpd` (P0104's `unitEnd` with these codes), `Pool.P0190.updM`.
- Coin laws `Pool.P0190.μM` (uniform position, uniform draw coin, BASE's `μ`) and `Pool.P0190.νM` (BASE's `ν` and
  P0104's `bernVec (qd ps q)`).
- **`Pool.P0190.mach`**: the `Pool.P0050.CoinAlg n`.

**Proved.**
- **`Pool.P0190.mach_hom`**: `Pool.P0173.CoinHom (mach m)` (the rules ignore the round index; the clock is in the state).
- `Pool.P0190.poolUpd_valid`, `Pool.P0190.validate_poolUpd`: the raw update vanishes off its own pool, so P0104's
  `validate` keeps it as soon as it has at most `Ns` copies.
- `Pool.P0190.poolUpd_code`: the codes after the round (continuing member: new retired flag `retN`, unchanged BASE
  count at entry; new member: not retired, BASE's count after the round).
- `Pool.P0190.card_state`, `Pool.P0190.card_base`, **`Pool.P0190.memBits_mach`** (exact decomposition of
  `(mach m).toMachine.memBits` as BASE's `toMachine.memBits` plus the added terms) and **`Pool.P0190.memBits_mach_le`**
  (with P0078's `card_PState_le`).

**Tests (`Pool/P0190/Tests.lean`).** Instance `mp lam`: one copy (arm `0`, entering at round `1`), one slot position
holding it when it is a member, constant BASE on arm `1`, `Bmin = 1`, retirement margin `lam`.
- `hom`, `mem`: the two theorems on the instance.
- `empty_slot_plays_base` (negative control): at the initial state the slot plays BASE's arm `1`, not the copy's `0`.
- `sampled_in` (positive control): if round `0`'s update coin samples the copy, it is in the stored pool after round
  `0`; `not_sampled` (negative control): otherwise the stored pool is empty.
- `new_code` (positive control): the sampled copy enters NOT retired, with BASE count `0` at entry.
- `rule_fires` (positive control, margin `−1`) and `rule_quiet` (negative control, margin `100` above every count
  `≤ TB = 10`): rule (b″) at the initial state.
- `no_member_no_retire` (negative control): with an empty pool nobody retires even when the rule fires.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
