type: lemma
title: P0201's machine runs P0194's PER-THREAD round-level process (P0166's C10 for dzRun, part 2: the pathwise correspondence): under P0201's exported regime MPar.Intended m T, on every machine coin path whose process start pools fit in Ns, at every process round u < T the machine's state before machine round u+1 holds P0194's start pools, the data since entry, the retirement flags, BASE's count at entry, BASE's state and count, ALG's state (Inv, run_inv_of_intended), and its arm at machine round u+1 is P0194's play at process round u (act_run_of_intended), with the process driven by explicit maps of the machine's coins and losses ℓ(·+1)
tags: machine, correspondence, threads, upper-bound, coin-model
depends: P0201, P0199, P0194, P0176, P0156, P0104, P0078, P0065, P0050

**Why.** P0201 (merged) defines the machine for P0194's per-thread process and states its intended regime
`MPar.Intended` without using it. This PR proves that, in that regime, the machine runs the process. It is the dzRun
analogue of P0199 (merged), which does the same for P0190/P0181. The coin-law step (C10 part 3) builds on it and on P0205
(merged); it compiles in my scratch and is the next PR.

**Limitations first.**
- **Pathwise and deterministic.** No probability and no coin-law statement here (part 3).
- **Good paths only.** The conclusions assume that every process start pool up to the round has at most `Ns` members
  (otherwise P0104's `validate` resets the machine's pool data). The regime caps are `MPar.Intended m T` (P0201's own
  predicate, not redefined here) and the round must be `u < T`.
- **One round of offset** (as in P0199). Machine round `0` is P0201's dummy round, and machine round `u + 1` runs
  process round `u`. The process sees the losses `sh ℓ u = ℓ (u + 1)` and its coins are the explicit maps `ωR`, `ωsM`,
  `φM` of the machine's coins, not P0194's own coins. Users must account for the extra round and for these maps.
- **Shared plumbing.** The proof is P0199's, adapted to P0194's round kinds, P0176's per-thread layouts (`blk`,
  `occM`) and the integer increments `kx_j·ℓ`. The internal regime `Hyp` (`0 < D`, `0 < Lv`, `lev + 1 < Lv`,
  `kx j > 0 ∧ xr j = 1/kx j`) and the cap form `u·W ≤ TT` with `kx j ≤ W` are used by the step lemmas;
  `hyp_of_intended`, `kmax` and `mul_kmax_le` derive them from `MPar.Intended`.

**What is proved (`Pool/P0206/Correspondence.lean`).** Notation: machine coin path `ω : ℕ → Yc m × Zc m`, machine
losses `ℓ`.
- Coin maps (definitions): `Pool.P0206.ωR u` (round coin of machine round `u + 1`: kind, draw, BASE action and update
  coins), `Pool.P0206.ωsM c` (copy `c`'s sampling bit in the update coin of machine round `E c`), `Pool.P0206.φM r a`
  (P0104's `φz` of the update coin of machine round `a + 1`), `Pool.P0206.sh ℓ` (shifted losses); `Zr`/`SPu` (P0194's
  `pool`/`sp` under these maps); `kBc` (BASE's loss count), `Bh_eq` (`Bh = cB·kBc`), `kBc_le`.
- Process facts under `Hyp`: `SPu_ok`, `SPu_inRange`, `SPu_E_le`, `mem_members_SPu`, `E_lt_of_aux`, `E_of_new`,
  `est_eq_sum` (data = sum of P0176's `dzIncO` increments `incZ`).
- **`Pool.P0206.Inv u s`**: the stored sub-pools are `mkP (sp u)`; for stored `c, d` with `E c ≤ E d`,
  `table c d = est c u − est c (E d)`; stored codes: retired flag `= [c ∈ aux u]` and BASE count at entry
  `= kBc (E c)`; BASE's state `= sB u`, BASE's count `= kBc u`, ALG's state `= sA u`, clock `= u + 1`.
- Identification under `Inv`: `U_of_inv`, `memb_of_inv`, `retS_of_inv`, `actv_of_inv`, `bA_of_inv`, `blk_of_inv`
  (P0176's `blockMem`), `occM_of_inv` (slot occupants), `chM_of_inv`, **`Pool.P0206.playM_of_inv`** (the machine's play
  rule gives P0194's `play`); `βM_eq` (the machine's integer increments are the process increments, using
  `kx j·xr j = 1`); `agree_Cm` (cover data rebuilt from the table); **`Pool.P0206.pools_step`** (merges, inheritance,
  sampling give `sp (u+1)`); `retN_iff` (the machine's rule (b″) is P0194's); `kBn_eq`, `incZ_bounds`, `data_le`,
  `capF_val`, `rawN_*`, `tab_step`, `E_le_of_U`, `bp_le`, `startPools_ωz'`, `clock_ne`, `rd_of_inv`.
- **`Pool.P0206.inv_zero`** (after the dummy round), **`Pool.P0206.inv_step`**, **`Pool.P0206.run_inv`**,
  **`Pool.P0206.act_run`** (with explicit caps `u·W ≤ TT`, `u ≤ TB`, `u+1 ≤ Tc`).
- **Exported form under P0201's regime:** `Pool.P0206.hyp_of_intended`, `kmax`, `kx_le_kmax`, `one_le_kmax`,
  `mul_kmax_le`, and
  - **`Pool.P0206.run_inv_of_intended`**: `m.Intended T → u < T → (∀ v ≤ u, start pools at v fit in Ns) →
    Inv ℓ ω u ((mach m).run ℓ ω (u + 1))`;
  - **`Pool.P0206.act_run_of_intended`**: same hypotheses ⟹
    `(mach m).act (u+1) ((mach m).run ℓ ω (u+1)) (ω (u+1)).1 = P0194.play m.P (sh ℓ) (ωR m ω) (ωsM m ω) (φM m ω) u`.

**Tests (`Pool/P0206/Tests.lean`).** (Revised in review: the earlier one-copy instance, which only checked joint
satisfiability, is replaced by a richer one; the 800-line limit does not allow both.)
- `par2`/`mq2`: two copies (`ι = Fin 2`, copy `c` enters at round `c` and plays arm `c`), **two threads** (`D = 2`)
  with one slot each (weight `1/4`, layout: copy `0` if in the thread's block, else copy `1`), epochs of length `1`
  (`merge_every_round2`: merges at the end of every round), P0199's two-state BASE (`Pool.P0199.Tests.bit`), ALG draws
  copy `1` when active and stores the last bit; kind law = P0194's `wK` (`klaw2`, `wB = wE = 1/4`), `kx = 4`, `TT = 50`;
- `intended_instance2`: `MPar.Intended` holds for `T = 9` (non-vacuity, including `κl_eq`); `entries_differ2`;
  `fit_instance2`: every start pool fits;
- `run_inv_instance2`: the full invariant `Inv` (start pools of both copies, the table between them, retirement flags,
  BASE counts at entry, BASE's state and count, ALG's state) for every loss sequence, coin path and `u < 9`;
- `act_run_instance2`: the conclusion of `act_run_of_intended` on this instance;
- negative control `not_intended_mp`: P0201's original instance (kind law concentrated on the slot) is not intended.
These are instances of the general theorems, not independent computations: they show the regime admits instances with two
copies entering at different rounds, merges at every round and slots in two threads, where the invariant covers the
pairwise table and both copies' codes. They do not compute any specific path or show that a given path merges.

**Scope of the coin maps.** `ωR`, `ωsM`, `φM` are only maps. This PR does NOT show that they transport the machine's
coin law to P0194's round-coin law `wR` and the Bernoulli law of the sampling/filter bits (independence across rounds
and copies). That is C10 part 3 (the next PR), and is needed before `act_run` can give a regret statement.
