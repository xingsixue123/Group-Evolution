type: lemma
title: P0190's machine runs P0181's process (P0166's component C10, part 2: the pathwise correspondence): on every machine coin path whose process start pools fit in Ns and while the caps hold, the machine's state before machine round u+1 (after machine rounds 0, …, u) holds P0181's start pools sp u, the data since entry, the retirement flags, BASE's count at entry, BASE's state and count, ALG's state (Inv u, run_inv), and its arm at machine round u+1 is P0181's play at process round u (act_run), with the process driven by explicit maps of the machine's coins (round coin of machine round u+1, sampling bit of copy c at machine round E c, filter bits at machine round a+1, losses ℓ(·+1))
tags: machine, correspondence, upper-bound, coin-model
depends: P0190, P0181, P0156, P0104, P0078, P0065, P0050

**Limitations first.**
- **Pathwise and deterministic.** No probability and no coin-law statement. Linking the machine's coin law (P0050's
  `CoinAlg.W`) to P0187/P0188's round-coin expectation and P0091's Bernoulli law of the sampling/filter bits is the next
  step (C10 part 3, not done here).
- **Good paths only.** `run_inv`/`act_run` assume that every process start pool up to the round has at most `Ns` members
  (otherwise P0104's `validate` resets the machine's pool data), and the caps `u·W ≤ TT`, `u ≤ TB`, `u+1 ≤ Tc`, where
  `W ≥ 1` bounds the integer data weights `mw`.
- **Regime `Hyp`**: `0 < D`, `0 < Lv`, `lev r a + 1 < Lv`, and `S·Lw u x = mw u x` (P0190's integer weights; this pins
  P0181's real `Lw`).
- **One round of offset.** Machine round `0` is P0190's dummy round, and machine round `u + 1` runs process round `u`.
  The process therefore sees the losses `sh ℓ u = ℓ (u + 1)`. Its coins are the explicit maps `ωR`, `ωsM`, `φM` of the
  machine's coins. They are not P0181's own coins. Whoever uses this must account for the extra round and for these maps.
- P0181's process has no thread-dependent probe rates (its PR.md says so). P0194 (submitted) gives the per-thread
  version. Its machine and correspondence are written in my scratch and wait for P0194.

**What is proved (`Pool/P0199/Corr.lean`).** Notation: machine coin path `ω : ℕ → Yc m × Zc m`, machine losses `ℓ`.
- Coin maps (definitions):
  - `Pool.P0199.ωR u` is the round coin of machine round `u + 1`.
  - `Pool.P0199.ωsM c` is copy `c`'s sampling bit in the update coin of machine round `E c` (the dummy round when
    `E c = 0`).
  - `Pool.P0199.φM r a` is P0104's `φz` of the update coin of machine round `a + 1`.
  - `Pool.P0199.sh ℓ` is the shifted loss sequence.
- `Pool.P0199.Zr`/`SPu` (P0181's `pool`/`sp` under these maps), `Pool.P0199.kBc` (BASE's loss count),
  `Pool.P0199.Bh_eq` (`Bh = cB·kBc`), `Pool.P0199.kBc_le`.
- `Pool.P0199.Hyp`; process facts `SPu_ok`, `SPu_inRange`, `SPu_E_le`, `mem_members_SPu`, `E_lt_of_aux` (retired copies
  were members), `E_of_new` (a new start-pool member entered at that round), `est_eq_sum` (data = sum of increments).
- **`Pool.P0199.Inv u s`**:
  - the stored sub-pools are `mkP (sp u)`;
  - for stored `c, d` with `E c ≤ E d`, `table c d = est c u − est c (E d)`;
  - stored codes: retired flag `= [c ∈ aux u]` and BASE count at entry `= kBc (E c)`;
  - BASE's state `= sB u`, BASE's count `= kBc u`, ALG's state `= sA u`, clock `= u + 1`.
- Identification under `Inv`:
  - `U_of_inv`, `memb_of_inv`, `retS_of_inv`, `actv_of_inv`, `bA_of_inv`, `occM_of_inv`, `chM_of_inv`;
  - **`Pool.P0199.playM_of_inv`**: the machine's play rule gives P0181's `play`;
  - `βM_eq`: the machine's increments are P0156's `zIncr` increments on members;
  - `agree_Cm`: the cover data rebuilt from the table agree with the process data on every interval a merge reads;
  - **`Pool.P0199.pools_step`**: merges, inheritance and sampling give `sp (u + 1)`;
  - `retN_iff`: the machine's rule (b″) is P0181's `rhZ`;
  - `incZ_bounds`, `data_le` and `capF_val` handle the caps; `rawN_*` and `tab_step` unfold the update;
  - `clock_ne`, `rd_of_inv`, `playM_of_ne`, `updM_of_ne` cover the dummy-round branch.
- **`Pool.P0199.inv_zero`**: after the dummy round, `Inv 0` holds (`Tc ≥ 1`, `sp 0` fits).
- **`Pool.P0199.inv_step`**: `Inv u s` with caps `(u+1)·W ≤ TT`, `u+1 ≤ TB`, `u+2 ≤ Tc` and `sp (u+1)` fitting give
  `Inv (u+1)` for the machine's update with machine round `u+1`'s coins and observed bit.
- **`Pool.P0199.run_inv`**: `Inv u (run ℓ ω (u+1))` under the caps at `u` and fits up to `u`.
- **`Pool.P0199.act_run`**: under the same hypotheses,
  `(mach m).act (u+1) (run ℓ ω (u+1)) (ω (u+1)).1 = P0181.play m.P (sh ℓ) (ωR m ω) (ωsM m ω) (φM m ω) u`.

**Tests (`Pool/P0199/Tests.lean`).**
- On P0190's instance `mp lam`:
  - `hyp_instance`: `Hyp` holds.
  - `fit_instance`: every start pool fits.
  - `act_run_instance`: the conclusion of `act_run` for every loss sequence, every coin path and every `u ≤ 9`.

  This instance is degenerate: one copy, one always-slot position, no BASE position, no ALG draw, and no merge within
  the caps (`Bt = 1000`).
- On a richer instance `mp2 lam`:
  - two copies, copy `c` entering at process round `c` with arm `c`;
  - one thread with two levels and `Bt = 1`, so P0052's merge with filter bits `φM` runs at the end of every round
    (`merge_every_round`) on cover data rebuilt from the table between both copies;
  - three positions: a slot (copy `0` if it is a member, else copy `1`), a BASE position and an exploitation position;
  - a two-state BASE (`bit`: state = last observed bit, pulls arm `1` iff it is `true`);
  - an ALG that draws copy `1` when it is active and stores the last observed bit;
  - `Lw = 1/3`, `mw = 1`.

  It has `hyp_instance2` and `fit_instance2`. **`run_inv_instance2`** gives the full invariant `Inv u` for every loss
  sequence, every coin path and every `u ≤ 9`, which covers the pool, table, code, BASE state/count and ALG-state
  clauses. **`act_run_instance2`** gives the play identification on the same instance.
- **What the tests do not do.** No test evaluates a concrete coin path, e.g. one where both copies are sampled and a merge
  evicts one of them. The instances show that the hypotheses of `run_inv`/`act_run` hold where every branch of the
  update is live (merges each round, BASE and exploitation rounds, two copies). The correctness of those branches rests
  on the general kernel-checked theorems.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
