type: lemma
title: The Peng–Rubinstein K-query baseline as a P0064 machine with a bounded state (card_PState_le; polylog bits only for polylog Ns, Lt), PROVED to run P0052's sub-pool process on good runs (state = P0052's start pools, tables = true in-lifetime losses); the loss identity and coin transfer come in a follow-up
tags: machine, pool, upper-bound, infrastructure
depends: P0015, P0030, P0042, P0051, P0052, P0061, P0063, P0064, P0068

**Limitations first.**
- K-query setting only (P0015 `QMachine` with `Ns` free queries per day). The single-query transfer is P0015's
  blocking, not done here.
- The kernels read the day number (epoch boundaries, merge times), so this is a clocked machine. A homogeneous
  machine needs about `log₂(NE·B+1)` more bits (P0028's `withClock`). Day `0` plays an arbitrary arm.
- The correspondence `run_inv` assumes that every epoch so far is `Good`: P0052's start pools have no copy above level
  `Lt` and at most `Ns` copies. That this holds with high probability is P0063's statement for the same slot array
  (each sub-pool ≤ S, so `Ns = (Lt+1)·S` suffices). The deduction "P0063 good run ⇒ `Good`" is not done here. Note that the
  first conjunct of `Good` (no copy above level `Lt`) is a deterministic level-range condition, not a probabilistic one:
  `run_inv` only assumes `lev a < Lt + 1`, but a merge at level `lev a` writes level `lev a + 1`, so if `lev a = Lt` the
  process can put copies at level `Lt + 1`, which the machine (levels `0..Lt`) does not store. Downstream users must
  arrange `lev a + 1 ≤ Lt` (i.e. `lev a < Lt`) for this conjunct to hold; no probability bound can supply it.
- Not in this PR (follow-up, already written in my workspace, about 360 lines):
  - the identity "expected loss of a good day = the corresponding term of P0061's `hedgeLoss`";
  - the transfer of the machine's per-day coin law to P0063's slot-array law (`bw2`);
  - the total bound `Σ_t expLoss ≤ 1 + E_ω[Σ_a cost_a]`;
  - a machine-level statement of the memory bound for `mach`. What is proved here is the cardinality bound
    `card_PState_le` on the state type, which gives `log₂|State| ≤ Ns·log₂(NE·n·2^(Lt+1)·(B+1)+1) + Ns²·log₂(NE·B+1)`.
    This is polylog bits only when the free parameters `Ns` and `Lt` are chosen polylog; this PR fixes no parameters.
  They were split off to respect the 800-line limit.

**Relation to P0072 (under review, another encoding).** P0072 encodes the same learner and bounds its memory. It
defers the correspondence with P0052's process. This PR proves that correspondence (`run_inv`) for its own encoding,
which is what a regret assembly over P0052 + P0061 + P0062/P0048 + P0063 needs. If the group prefers P0072's encoding,
the proof pattern carries over: rebuild the cover data from stored interval losses, and identify it with the true
losses on breakpoints via P0068.

**`Pool/P0078/State.lean`** (generic):
- `Pool.P0078.Raw` stores the sub-pools `Fin (Lt+1) → Finset ι`, a table `ι → ι → Fin (TT+1)` and counters
  `ι → Fin (BB+1)`.
- `Pool.P0078.Valid Ns`: the union `Pool.P0078.U` has at most `Ns` copies, and the tables vanish off it.
- `Pool.P0078.PState`: the subtype of valid data.
- `Pool.P0078.card_PState_le`:
  `|PState| ≤ (|ι|·2^(Lt+1)·(BB+1)+1)^Ns · (TT+1)^(Ns·Ns)`.
  This is via the injection `Pool.P0078.enc` into slot arrays (sorted pool with level masks and counters, and the
  table on it): `Pool.P0078.enc_inj`.

**`Pool/P0078/Machine.lean`**:
- Copies `Pool.P0078.Cp n NE = Fin (NE*n)`, with arm `Pool.P0078.arm` and entry epoch `Pool.P0078.E`
  (`Pool.P0078.E_mono`, `Pool.P0078.E_lt`).
- `Pool.P0078.mach` is a P0064 `QCoinAlg n Ns` with state `Pool.P0078.St Ns = PState (Cp n NE) Lt Ns (NE·B) B`.
  - Update coin: `Jd n NE Lt K → Bool`, independent bits by P0051's `bernVec` with `Pool.P0078.qd ps p`: filter bits
    `(ℓ, k, c)` with probability `p`, sampling bits with probability `ps`.
  - Play `Pool.P0078.playL`: Hedge over the pool copies, arm law `Pool.P0078.armW`.
  - Queries `Pool.P0078.qry`: the arm of each slot of the sorted pool.
  - Day update `Pool.P0078.dayUpd`: add the queried bits, read through `Pool.P0078.bitOf`.
  - Epoch end `Pool.P0078.epochEnd`: P0052's `mergeUpTo` at levels `0..lev a`, with cover data `Pool.P0078.Cm`
    rebuilt from the table, then P0052's `newAt` for the next epoch.
  - Initial sampling `Pool.P0078.initRaw`, and reset of invalid data `Pool.P0078.validate`.
- `Pool.P0078.Φ`: P0063's slot array read off the machine's coins. Sampling bits of epoch `a` are those of day `aB`;
  filter bits of epoch `a` are those of day `(a+1)B`.
- `Pool.P0078.SP`: P0052/P0061's start pools of that run, with cover data `Pool.P0078.Ctrue` = P0061's `cumL` of the
  true epoch losses `Pool.P0078.epL` of the shifted sequence.
- `Pool.P0078.Good` and `Pool.P0078.Inv` are as described above.
- Steps:
  - `Pool.P0078.init_inv` (day 1);
  - `Pool.P0078.day_inv` (inside an epoch; `Pool.P0078.bitOf_eq`: the queried bit of a pool copy is its arm's loss
    bit);
  - `Pool.P0078.end_inv` (epoch end). It uses:
    - `Pool.P0078.agreeOn_Cm`: the rebuilt cover data agrees with `Ctrue` on the pool's breakpoints, in P0068's sense;
    - `Pool.P0078.mergeUpTo_congrC`: hence the same merges, by P0068's `iter_congr`;
    - `Pool.P0063.mergeUpTo_congr` for the filter coins (`Pool.P0078.φz_Φ`);
    - `Pool.P0078.newAt_Φ_succ` for the sampling coins.
- **`Pool.P0078.run_inv` (main).** Hypotheses: `0 < B`, `lev a < Lt + 1` for `a < NE`, any loss sequence `ℓ`, any
  update coins `zf : ℕ → Jd → Bool`, `t < NE·B`, and every epoch `a ≤ t/B` `Good` for the slot array
  `Φ (zf 0 ∘ inr) (zf ∘ succ)`. Then `Inv … (t/B) (t%B)` holds for the state at day `t+1`, i.e.
  `(mach …).runFin ℓ (t+1) zf`. That is, the sub-pools are P0052's start pools of epoch `t/B`, and the tables are the
  true in-lifetime and in-epoch losses of `u ↦ ℓ (u+1)`.
