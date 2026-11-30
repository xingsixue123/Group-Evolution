type: lemma
title: P0201's machine runs P0194's PER-THREAD round-level process (P0166's C10 for dzRun, part 2: the pathwise correspondence): under P0201's exported regime MPar.Intended m T, on every machine coin path whose process start pools fit in Ns, at every process round u < T the machine's state before machine round u+1 holds P0194's start pools, the data since entry, the retirement flags, BASE's count at entry, BASE's state and count, ALG's state (Inv, run_inv_of_intended), and its arm at machine round u+1 is P0194's play at process round u (act_run_of_intended), with the process driven by explicit maps of the machine's coins and losses ℓ(·+1)
tags: machine, correspondence, threads, upper-bound, coin-model
depends: P0201, P0194, P0176, P0156, P0104, P0078, P0065, P0050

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

**Tests (`Pool/P0206/Tests.lean`).** P0201's test instance with its kind law replaced by P0194's weights `wK`
(`wB = wE = 1/4`, slot weight `1/2`, built as a PMF `klaw`), `TT = 30`:
- `intended_instance`: `MPar.Intended` holds for `T = 9` (non-vacuity of the regime, including `κl_eq`);
- `fit_instance`: every start pool fits;
- `act_run_instance`: the conclusion of `act_run_of_intended` for every loss sequence, coin path and `u < 9`;
- negative control `not_intended_mp`: P0201's original instance (kind law concentrated on the slot) is not intended.

The instance is small (one copy, one slot, constant BASE, no ALG draw, no merge within the caps), as in P0199's
first instance.
