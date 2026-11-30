type: lemma
title: Multi-slot layouts and the in-law step for slot-driven generic processes (P0150's open step N1, core; CONDITIONAL on multi-compatibility of the layout rules): layouts in which every content fills equally many slots (MCompat) differ by a slot permutation, so P0070's slot-order coupling and P0111's law step hold for ANY two layout rules shown MCompat at every unit and member set (e.g. occupants holding several slots), for any P0156 generic process whose update reads the slot draw only through the observed content; instances for P0156's retirement process: P0111's one-slot capped layouts and their k-fold blow-up (every member holds k slots); thread-dependent holdings (P0150's N1 proper) are NOT instantiated
tags: coupling, rates, threads, upper-bound
depends: P0070, P0111, P0156, P0150, P0105, P0095

**Why.** P0150 (merged note) makes Design Z's probe rate depend on a member's current thread. Its open step N1 asks for
the copy-last coupling and the in-law step (P0095/P0111) "with per-thread slot sets and rates". Under one uniform slot
draw per round, a member of thread `j` observed with probability `x_j` holds `k_j ∝ x_j` slots. P0070's coupling
(`Compat`) needs **injective** layouts (one slot per occupant), and P0111 is stated for P0095's process with a fixed
layout rule. This PR removes both restrictions.

**Proved (kernel-checked).**

`Pool/P0163/MultiSlot.lean` (abstract):
- `Pool.P0163.MCompat oA oB`: every slot content (an occupant, or empty) fills equally many slots in both layouts.
- **`Pool.P0163.exists_perm_m`**: multi-compatible layouts differ by a permutation `τ` of the slots,
  `oA (τ y) = oB y`. This uses fiberwise bijections (`Fintype.equivOfCardEq`, `Equiv.ofFiberEquiv`).
- `Pool.P0163.mcompat_of_compat` (bridge): P0070's one-slot `Compat` implies `MCompat`.
- `Pool.P0163.mcompat_of_some`: it suffices that every occupant holds equally many slots; the empty fiber then has equal
  size too.
- `Pool.P0163.mcompat_of_perm`: layouts related by a slot permutation are multi-compatible. (Remark, not proved here:
  entry order vs copy last within each thread's block of slots would be such a pair; no block layout is defined.)
- `Pool.P0163.blowup k o` and **`Pool.P0163.mcompat_blowup`**: splitting every slot into `k` slots (each occupant
  then holds `k` times as many) preserves multi-compatibility; the slot permutation lifts through `finProdFinEquiv`.
- **`Pool.P0163.sum_run_slots_m`**: P0070's `sum_run_slots` with `MCompat` in place of `Compat`.

`Pool/P0163/SlotLaw.lean` (P0111 for P0156's generic process):
- `Pool.P0163.sUpd U occ y`: an update for P0156's `gRun` that reads the slot draw only through the observed content
  `occ a (members) (y a)`. The layout rule `occ` may depend on the unit `a`, e.g. on the members' current threads.
- `Pool.P0163.gRun_succ_obs` and `Pool.P0163.gRun_congr_y`: one unit given the observed content, and causality in the
  slot draws.
- `Pool.P0163.trStepG`, `Pool.P0163.tr0G` and `Pool.P0163.run_trStepG`: the trajectory up to `T` is a P0070 `run`.
- **`Pool.P0163.traj_law_m`** and **`Pool.P0163.law_traj_m`**: suppose two layout rules are multi-compatible at every
  unit and member set. Then, under i.i.d. uniform slots, every function `f` of the trajectory up to `T` has the same
  expectation under both rules.
- Instance:
  - `Pool.P0163.zU` and `Pool.P0163.zUpd_eq_sUpd`: P0156's retirement update is slot-driven (`rfl`).
  - **`Pool.P0163.z_law_cap`**: with P0111's capped layouts, the entry-order and copy-last trajectories of P0156's
    retirement process have the same law. This is P0111's law step for `zRun`, before the cap is removed.
  - **`Pool.P0163.z_law_blowup`** (genuinely multi-slot): the same with P0111's capped layouts blown up so that every
    member holds `k` of `s·k` slots (observation probability `1/s`, so `zU`'s weight `s` is the right importance weight).
    For `k ≥ 2` these layouts are not injective, so P0070's `Compat` does not apply.
  - `zU`'s docstring: its weight `s` is unbiased only when every member is observed w.p. `1/s`. Designs with
    member-dependent holdings must use the weight `1/P(observed)` of each member.

**Tests (`Pool/P0163/Tests.lean`).** Three layouts on 3 slots: `oA = [x, x, y]`, `oB = [y, x, x]` and
`oC = [x, y, y]`.
- `Pool.P0163.Tests.mcompat_AB`: `oA` and `oB` are multi-compatible, via an explicit slot permutation. The following
  example derives the permutation from `exists_perm_m`.
- **`Pool.P0163.Tests.not_compat_AA`**: P0070's `Compat` cannot express this setting. A layout with a two-slot
  occupant is not even compatible with itself.
- Negative control `Pool.P0163.Tests.not_mcompat_AC`: different holdings (`x` holds 2 slots vs 1) are not
  multi-compatible.
- **`Pool.P0163.Tests.law_multislot`**: `sum_run_slots_m` instantiated with the multi-slot pair `oA, oB` (a process that
  records the observed contents): the law identity itself, not only `MCompat`.
- `Pool.P0163.Tests.blowup_not_compat`: the blow-up of `[x, y]` by 2 is not P0070-`Compat` with itself.

**Limitations.**
- **What is NOT done (P0150's N1 proper).** No layout rule in which members hold **thread-dependent** numbers of slots
  (`k_j` for thread `j`, per-thread blocks, the copy last within its thread's block, a cap for overflow) is defined, and
  `MCompat` of its entry-order and copy-last versions is not proved. With a cap, overflow can drop different members in
  the two orders, so that case needs care. The only multi-slot instance is the uniform blow-up (`z_law_blowup`), where
  every member holds the same `k`. So the theorems are conditional on `MCompat` for P0150's thread-rate layouts.
- Removing the cap (P0111's `foRun_cap_eq`/`traj_cap`, i.e. "no overflow ⇒ the capped run is the run") is not redone
  for the generic process. Designs with per-thread blocks must define their own capped layouts and show `MCompat`
  for them, e.g. by `mcompat_of_perm` within each thread's block.
- A concrete per-thread block layout and P0150's process (rates following `curT`) are not defined here. This PR gives
  the law transfer once those layouts are shown multi-compatible.
- The pathwise copy-last coupling with retirement is P0156's `z_forced_erase`, which uses the one-slot copy-last rule.
  Its per-thread multi-slot version is not here.
- No probability bound, no bad-point count (P0119's analogue).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
