type: lemma
title: A finite-state homogeneous coin algorithm for P0181's round-level process, shifted by one dummy round (P0166's component C10, part 1: definition, homogeneity, memory bound, tests): P0104's bounded pool state with codes = (retired flag, BASE count at entry), BASE's state and count, ALG's state, a clock; small stored action coin (position, draw, BASE action), unstored update coin (BASE update, filter and sampling bits); log₂|S| ≤ BASE's bits + Ns·log₂(|ι|·2^{Lt+1}·2(TB+1)+1) + Ns²·log₂(TT+1) + log₂((TB+1)(Tc+1)·|σA|·S·N)
tags: machine, memory, upper-bound, coin-model
depends: P0181, P0104, P0078, P0050, P0173, P0065, P0052

**Limitations first.**
- **No correspondence and no regret here.** This PR defines the machine and proves its homogeneity and memory bound.
  It does NOT prove that the machine runs P0181's process. The pathwise correspondence (an invariant `Inv u`: the stored
  start pools are P0181's `sp u`, the table holds P0181's data since entry, the codes hold the retirement set and BASE's
  count at entry, BASE/ALG/clock agree; on paths whose start pools fit in `Ns` and while the caps hold) is written and
  compiles in my scratch files (~620 lines). It will be a follow-up PR: together it exceeds the 800-line limit.
- **Time shift by one dummy round (revision).** Machine round `0` (clock `0`) is a dummy round: it plays BASE's action,
  updates no learner, and its update samples the copies entering at process round `0` (`initPool`, as P0104's
  `initRaw` does for day `0`). Machine round `t ≥ 1` runs P0181's process round `rd s = t − 1`. So copies with
  `E c = 0` ARE supported (the first revision required `E ≥ 1`, which would have dropped the walk's unit-0
  opportunities, P0168's `hypB_outZ_grid`). Cost for the follow-up: the machine on `T` rounds runs the process on
  `T − 1` rounds with the losses shifted by one (≤ 1 extra regret, plus ≤ 1 for the comparator's round `0`); the
  sampling bit of copy `c` is read from the update coin of machine round `E c`.
- **Intended regime, not enforced by `MPar` (now also stated in `Machine.lean`'s module docstring).** Integer data
  weights `S·Lw u x = mw u x`. Caps: `Tc ≥ T` (in particular `Tc ≥ 1`: with `Tc = 0` the clock stays `0` and every round is the dummy round; else the clock freezes and the merge schedule, the (b″) schedule, `mw u`
  and `Λ x u` read a frozen round), `TB ≥` the number of BASE rounds (`≥ T` suffices), `TT ≥` the largest data since
  entry (`T·max(1, max mw)` suffices). P0104's regime (`0 < D`, `0 < Lv`, `lev + 1 < Lv`, `lev ≤ Lf`; else higher
  filter levels read `false` coins). Capacity: if more than `Ns` copies are present, P0104's `validate` resets the
  pool data (so the correspondence holds only on fitting paths).
- **Polylog only for polylog parameters.** The bound is polylog when `Ns, D, Lv, log|ι|, log TT, log TB, log Tc,
  log|σA|, log S, log N` are. No parameters are chosen here. ALG's state type `σA` is P0181's abstract one (its finite
  instance is P0102/P0177's business).
- P0104's Hedge component is unused: `pp m` sets its single Hedge level's data to (retired flag, BASE count).

**Why.** P0166 (merged roadmap) lists C10: a homogeneous `CoinAlg` with polylog state running P0181's process, so
that P0173's `StepAtIn CoinCls` can be discharged. P0181 (merged) defines the process.

**Definitions (`Pool/P0190/Machine.lean`).**
- `Pool.P0190.MPar`: P0181's `Par` and the machine parameters listed in the title.
- `Pool.P0190.pp`: P0104 parameters; `Pool.P0190.retF`, `Pool.P0190.kE`: the decoded code of a copy.
- `Pool.P0190.memb` (stored start-pool members), `Pool.P0190.retS`, `Pool.P0190.actv`; `Pool.P0190.rd` (the process
  round `clock − 1`).
- State `Pool.P0190.St`, action coin `Pool.P0190.Yc`, update coin `Pool.P0190.Zc`.
- `Pool.P0190.playM` (via `bA`, `armM`, `occM`, `chM`): P0181's play rule on the stored data.
- `Pool.P0190.βM` (increments), `Pool.P0190.kBn` (BASE count after the round), `Pool.P0190.rhM` (rule (b″): the clock
  `u` has `Bmin ∣ u+1` and `Λ x u ≤ (table x x + βM x) − (cB·kBn − cB·kE x)`), `Pool.P0190.retN`,
  `Pool.P0190.poolUpd` (P0104's `unitEnd` with these codes, at process round `rd s`), `Pool.P0190.initPool` (the dummy
  round's sampling), `Pool.P0190.updM` (dummy round at clock `0`, else one process round).
- Coin laws `Pool.P0190.μM` (uniform position, uniform draw coin, BASE's `μ`) and `Pool.P0190.νM` (BASE's `ν` and
  P0104's `bernVec (qd ps q)`).
- **`Pool.P0190.mach`**: the `Pool.P0050.CoinAlg n`.

**Proved.**
- **`Pool.P0190.mach_hom`**: `Pool.P0173.CoinHom (mach m)` (the rules ignore the round index; the clock is in the state).
- `Pool.P0190.poolUpd_valid`, `Pool.P0190.validate_poolUpd`, `Pool.P0190.initPool_valid`,
  `Pool.P0190.validate_initPool`: the raw updates vanish off their own pool, so P0104's `validate` keeps them as soon
  as they have at most `Ns` copies.
- `Pool.P0190.memb_eq_U`: for `0 < D`, `0 < Lv` the stored members are exactly the copies in the raw data.
- `Pool.P0190.poolUpd_code`: the codes after the round (continuing member: new retired flag `retN`, unchanged BASE
  count at entry; new member: not retired, BASE's count after the round).
- `Pool.P0190.card_state`, `Pool.P0190.card_base`, **`Pool.P0190.memBits_mach`** (exact decomposition of
  `(mach m).toMachine.memBits` as BASE's `toMachine.memBits` plus the added terms) and **`Pool.P0190.memBits_mach_le`**
  (with P0078's `card_PState_le`).

**Tests (`Pool/P0190/Tests.lean`).** Instance `mp lam`: one copy (arm `0`, entering at process round `0`), one slot
position holding it when it is a member, constant BASE on arm `1`, `Bmin = 1`, epochs of length `1000` (no merge in the
first rounds), data weight `mw = 1`, retirement margin `lam`. The tests follow a member through three machine rounds.
- `hom`, `mem`: the two theorems on the instance.
- `dummy_plays_base` (negative control): the dummy round plays BASE's arm `1`, not the copy's `0`.
- `sampled_in` (positive control): if the dummy round's update coin samples the copy (entry at process round `0`),
  it is in the stored pool afterwards; `not_sampled` (negative control): otherwise the stored pool is empty.
- `new_code` (positive control): the sampled copy enters NOT retired, with BASE count `0` at entry.
- `member_played` (positive control): in machine round `1` (process round `0`) the slot plays the member's arm `0`.
- `member_credited` (positive control): `βM` credits the observed bit `b` to the member (weight `mw = 1`).
- `retire_fires` (positive control, margin `−1`): rule (b″) retires the member at the end of round `1`
  (`retN` contains it); `retire_quiet` (negative control, margin `100`): it does not.
- `s2_pool`, `s2_retF`: after round `1` the member is still in the pool, with retired flag `1` iff it was in `retN`.
- `retired_not_played` (positive control): after retiring, the slot plays BASE's arm `1` in round `2`;
  `quiet_still_played` (negative control): with margin `100` the member is still played (arm `0`) in round `2`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
