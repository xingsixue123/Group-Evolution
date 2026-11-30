type: lemma
title: The K-query machine (P0072) runs P0052's process (P0045 C7, part c): on every coin path where no cap binds, its state at every round has P0061's start pools, true losses since entry and in-epoch counts, and (nonempty start pool) the sum over an epoch of Hedge's per-state expected loss equals P0061's hedgeLoss over the start pool
tags: machine, pool, correspondence, upper-bound
depends: P0072, P0068, P0061, P0052, P0009

**Limitations first.**
- This is deterministic, pathwise correspondence. It contains no probability, no law bridge to P0063's coin array
  (P0071's coin space) and no regret bound.
- Everything holds under the hypothesis `NoCap` (every start-pool level has at most `M` copies, levels above `Lv` are
  empty, up to the current epoch). On good runs this follows from P0063-type bounds with `M ≥ max(S, s0)` and
  `Lv ≥ L+1` for P0062's schedule `levPR L`. That step is not done here.
- Still open for C7: the law bridge from this path model to P0071's coin space, a good-run version of P0071's
  `expected_bound` (its `hA` is stated for every coin vector), and the assembly.

**Setting** (`Pool/P0080/Corr.lean`). P0072's `kMachine` is driven by a coin path `ω : ℕ → Coin` (one coin per
round, read only at epoch ends) and initial sampling bits `s0`:
- `Pool.P0080.runN`: the realized state, i.e. P0072's `runK` on the path;
- `Pool.P0080.runN_succ`.
P0052's process uses the data read off the path:
- `Pool.P0080.ωsX`: sampling bits. A copy of epoch `e ≥ 1` reads the sampling bits of the coin at round `eB − 1`;
  epoch 0 reads `s0`.
- `Pool.P0080.φX`: filter bits. The merges at the end of epoch `a` read the coin at round `aB + B − 1`.
- `Pool.P0080.Ctrue`: true cover data, the cumulative losses up to epoch `e`, `Σ_{u < eB} ℓ_u(arm)`.
- `Pool.P0080.SP`: P0061's `startPool` of this process.

**Proved.**
- `Pool.P0080.Inv ℓ P a t x`, for the state `x` at the start of round `t` in epoch `a`:
  - levels `= finL P`;
  - `D c g = Σ_{u ∈ [max(E c, E g)·B, t)} ℓ_u(arm c)` for pool copies `c, g`;
  - `cnt c = Σ_{u ∈ [aB, t)} ℓ_u(arm c)`;
  - pool copies have `E c ≤ a`.
- `Pool.P0080.agree_Cdat`. At an epoch end, P0072's rebuilt cover data `Cdat` agree with `Ctrue` on interval losses
  between breakpoints (P0068 `AgreeOn` on the pool, at `bp (a+1)`).
- `Pool.P0080.inv_addBits`: one round of queried bits keeps the invariant. It uses `bitOf_qobs` (a pool copy's
  observed bit is its arm's loss bit) and `sadd_val` (no saturation before the horizon `NE·B`).
- `Pool.P0080.inv_endEpoch`: the epoch-end step keeps the invariant, given that no cap binds at epochs `a, a+1`.
  - The machine's `mergeUpTo` with `Cdat` and its filter coins equals P0052's `pools (a+1)`. This uses
    `mergeUpTo_congr_φ` and P0068's `mergeUpTo_congr_bp`, with merge inputs inside the start pool (`stage_inP`).
  - The new copies are P0052's `newAt (a+1)` (`newAtM_eq`).
  - The caps are identities (`capM_eq`).
  - The data of new copies are 0, counts reset (`endEpoch_D`, `endEpoch_cnt`).
- `Pool.P0080.inv_init`: the initial state.
- **`Pool.P0080.inv_run`**: for `0 < B`, every `t ≤ NE·B` with `NoCap B M … (t / B)` satisfies
  `Inv ℓ (SP … (t / B)) (t / B) t (runN … t)`.
- `Pool.P0080.hedgeAt_eq`. Under the invariant, with a nonempty pool, P0072's `hedgeAt` at round `aB + r` equals
  P0061's per-round Hedge term over the pool, with losses `xE B ℓ a r c = ℓ_{aB+r}(arm c)`.
- **`Pool.P0080.sum_hedgeAt_epoch`**. If `NoCap` holds up to `a`, `(a+1)B ≤ NE·B` and the start pool of epoch `a` is
  nonempty, then `Σ_{r<B} hedgeAt (aB + r) (runN …) = Pool.P0061.hedgeLoss (start pool of a) η B (xE B ℓ a)`.
  Here `hedgeAt` is the expectation over the played copy given the realized state at a fixed coin path, NOT the
  machine's expected loss (P0072's `expLoss`, which also averages over coins); that average is not addressed here.
- *Remark (informal, not a declaration of this PR):* combined with P0061 `hedgeLoss_le`, this gives, on each coin path
  with `NoCap` up to `a` and a nonempty start pool, Hedge loss over epoch `a` within `log|P|/η + ηB/2` of every
  start-pool copy. This is the per-epoch bound on **good (NoCap) runs only**, in terms of this PR's path coins
  (`ωsX`, `φX`). It does **not** supply hypothesis `hA` of P0071's `expected_bound` as stated: `hA` quantifies over
  every coin vector of P0071's coin space, including cap-binding runs. Using it needs (i) `expected_bound` restated
  with `hA` restricted to good runs (or `A` redefined off good runs) and (ii) the law bridge from this path model to
  P0071's coin space. Both are open.

**Relation to P0078** (under review, noticed after this was written): P0078 encodes the same baseline as a P0064
`QCoinAlg` with its own correspondence (`run_inv`). This PR continues the merged P0072 encoding and adds the
per-epoch Hedge identity (`sum_hedgeAt_epoch`), which P0078 defers to a follow-up. The two encodings differ in
initialization: P0072 samples epoch 0's copies at initialization, while P0064 requires a deterministic initial
state.
