type: lemma
title: A finite-state homogeneous coin algorithm for P0194's PER-THREAD round-level process (P0166's C10 for dzRun, part 1: definition, homogeneity, memory bound, tests): P0190's machine with round kinds (BASE / exploitation / slot ⟨j,k⟩) in the stored action coin, P0176's per-thread layouts on the stored pools, integer increments kx_j·ℓ for observed members (x_j = 1/kx_j), one dummy round; log₂|S| ≤ BASE's bits + Ns·log₂(|ι|·2^{Lt+1}·2(TB+1)+1) + Ns²·log₂(TT+1) + log₂((TB+1)(Tc+1)·|σA|·|Kd|·N)
tags: machine, memory, threads, upper-bound, coin-model
depends: P0194, P0190, P0176, P0104, P0078, P0050, P0173

**Why.** P0194 (merged) is the round-level process of the one-level step on P0176's per-thread process `dzRun`. It is
the version where P0150's thread-dependent probe rates can be expressed. P0190 (merged) is C10's machine for P0181's
constant-rate process. This PR is the same machine for P0194's process. Its pathwise correspondence (`Inv`,
`inv_zero`, `inv_step`, `run_inv`, `act_run`, ~720 lines, analogous to P0199) compiles in my scratch. It will be the
follow-up, because the two together exceed the 800-line limit.

**Limitations first.**
- **No correspondence and no regret here.** This PR defines the machine and proves homogeneity, the memory bound and
  behaviour tests. It does not prove that the machine runs P0194's process (follow-up).
- **The machine is P0194's process only in the intended regime, which `MPar` does not enforce.** It is exported as
  `Pool.P0201.MPar.Intended m T` (for `T` process rounds): `kx j > 0` and `kx j·xr j = 1`; `κl κ = wK κ` (P0194's
  round-kind weights `wB`, `wE`, `x_j`); P0104's regime (`0 < D`, `0 < Lv`, `lev + 1 < Lv`, `lev ≤ Lf`); caps
  `T ≤ Tc`, `T ≤ TB`, `T·(kx j + 1) ≤ TT`. The follow-up correspondence assumes it, plus start pools fitting in `Ns`
  (a path property). Any statement about "P0194's process" means: under these links.
- **Beyond the caps the machine stops following the process** (no claim there). The clock saturates at `Tc`: later
  rounds re-run process round `Tc − 1`, re-merging and re-sampling the copies of round `Tc` from fresh bits, so evicted
  copies can re-enter. With `Tc = 0` every round is a dummy round (reviewer B's `Ev.clock_stuck_Tc0`). BASE's count
  saturates at `TB` and table entries at `TT`. When more than `Ns` copies are present, P0104's `validate` empties the
  pool data.
- **Rule (b″) has no entry gate.** `rhM` omits P0194's `E x ≤ u` gate. It agrees with `rhD` only on stored members that
  have already entered (`E c ≤ rd`). That invariant is a proof obligation of the follow-up's `Inv`.
- **One dummy round** (as in P0190). Machine round `0` plays BASE's action and samples the copies of process round
  `0`. Machine round `t ≥ 1` runs process round `t − 1` while `t ≤ Tc`.
- **Polylog only for polylog parameters**, as in P0190. `|Kd| = 2 + Σ_j sl_j`, the round kinds (P0194's `Kd`), is
  stored with the action coin.
- **Code shared with P0190.** The definitions repeat P0190's pool plumbing (`pp`, `Raw`, `memb`, `retF`, `kE`, `retS`,
  `actv`, `poolUpd`, `initPool`, the memory proof), with `m.P : P0194.ParD` instead of `P0181.Par`. P0190's
  definitions take its own `MPar`, whose `P` is a `P0181.Par`, so they cannot be reused directly.

**Definitions (`Pool/P0201/Machine.lean`).**
- `Pool.P0201.MPar`: `P : Pool.P0194.ParD n ι`, `kx`, `κl : PMF (Pool.P0194.Kd P)`, `Lf`, `Ns`, `TT`, `TB`, `Tc`,
  `ps`, `q` and their bounds. `Pool.P0201.MPar.Intended m T`: the intended regime (a `Prop`, used by no theorem here).
- `Pool.P0201.pp`, `Raw`, `memb`, `retF`, `kE`, `retS`, `actv`, `St`, `Yc` (= `Kd × Fin N × AB.Y`), `Zc`, `rd`, `blk`
  (= P0176's `blockMem` of the stored pools).
- `Pool.P0201.playM` (via `bA`, `armM`, `occM`, `chM`; clock `0` ⟹ BASE's action), `βM`, `kBn`, `rhM`, `retN`,
  `poolUpd`, `initPool`, `updM`, `μM` (`κl`, uniform draw coin, BASE's `μ`), `νM` (BASE's `ν` and P0104's
  `bernVec (qd ps q)`), **`Pool.P0201.mach`**.

**Proved.**
- **`Pool.P0201.mach_hom`**: `Pool.P0173.CoinHom (mach m)`.
- `memb_eq_U`, `poolUpd_valid`, `validate_poolUpd`, `poolUpd_code`, `initPool_valid`, `validate_initPool`;
  `playM_of_ne` and `updM_of_ne` unfold the play and the update after the dummy round.
- `card_state`, `card_base`, **`Pool.P0201.memBits_mach`** (exact) and **`Pool.P0201.memBits_mach_le`**.

**Tests (`Pool/P0201/Tests.lean`).** Instance `mp lam`: one copy (arm `0`, entering at process round `0`), one thread
with one slot holding it when it is a member, `x = 1/2` (`kx = 2`), constant BASE on arm `1`, `Bmin = 1`, margin `lam`.
- `hom`, `mem`: the two theorems on the instance.
- `dummy_plays_base` (negative control): machine round `0` plays BASE's arm `1`, not the copy's arm `0`.
- `sampled_in` / `not_sampled` (positive / negative control): the dummy round's sampling bit decides whether the copy
  is in the stored pool.
- `new_code` (positive control): the sampled copy enters not retired, with BASE count `0` at entry.
- `member_played` (positive control): in machine round `1`, a slot round plays the member's arm `0`.
- `member_credited` (positive control): a slot round credits the observed bit `b` with weight `kx = 2`, i.e. `ℓ/x`;
  `exploit_not_credited` (negative control): an exploitation round credits nothing.
- `not_intended` (negative control): the instance's point-mass round-kind law is not P0194's `wK`, so
  `¬ (mp lam).Intended 1`. `intended_ok` (positive control): with `κl = κI` (P0194's weights) the regime holds for
  `T = 3` (`κI`, `mpI`).
- `retire_fires` (margin `−1`, positive) / `retire_quiet` (margin `100`, negative): rule (b″) on the member.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
