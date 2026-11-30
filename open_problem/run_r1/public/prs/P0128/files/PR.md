type: lemma
title: A finite-state play-blind one-free-observation machine (QCoinAlg n 1) that runs P0095's FO process: a wrapper around P0104's threaded K-query machine with virtual per-copy arms; definition, play-blindness, memory (P0104's bound + log₂ Ns), and the pathwise identification (`ident`, composed with P0113.run_inv in `ident_machine`) — on paths whose ideal start pools fit, its pools are the FO process's (margin Ns·θ) and its stored counts are the FO estimates / Ns; its day loss is the Hedge average of real losses under virtual-loss weights
tags: machine, one-free-query, correspondence, upper-bound
depends: P0027, P0051, P0064, P0065, P0083, P0089, P0095, P0096, P0104, P0113, P0125

**Limitations up front.**
- **No regret bound here.** This PR defines the machine and proves the pathwise correspondence with the FO
  process. The remaining step is the regret, combining P0126 (FO expected regret, under review) with P0089's
  interval guarantee on the virtual losses (scaled by `Ns`), the slot-average unbiasedness of the estimated learner
  loss and a coin-law bridge as in P0116. That step is not done.
- **Good paths only.** `ident` needs P0113's regime `Hyp` and that every ideal start pool before the unit fits in
  `Ns` (`Fit`). Otherwise P0104's `validate` resets the machine's data.
- Clocked (P0104's update reads the day): `memBits_fom_le` counts **no clock**. P0027 adds it through `withClock`
  (`log₂ (T+1)` more bits). Losses are binary, as in P0001.
- The machine plays P0104's Hedge over the pool; day 0 plays an arbitrary arm, as in P0104. Day 0's observed slot
  is the fixed slot `0` (the initial state), not a uniform draw. Day 0 belongs to no FO unit (unit `a` is day
  `a + 1`, whose slot is drawn by day `a`'s coin, `runW_snd`), so this does not affect the identification. A coin-law
  step must not treat day 0's observation as uniform.
- **`ℓv` is path-dependent**: it reads the machine's own run and the slot coins. All results here are pathwise.
  Probability bounds proved for FIXED loss/cover data (e.g. P0073/P0113-style good-run bounds with a fixed `ℓs`)
  cannot be applied with `ℓs := ℓv` without an adapted-data argument (as in P0109). The planned regret step needs
  one.
- `ident` itself identifies `FR` with P0113's IDEAL pools and ideal cumulative losses for `ℓv`; the statement about
  the machine's own state is `ident_machine`, which composes `ident` with P0113's `run_inv` through `runW_fst`.

## The machine (`Pool/P0128/Machine.lean`)
- `Pool.P0128.varm`, `varm_inj` and `varm_ne_zero`: copy `c` is the virtual arm `c + 1`, and virtual arm `0` is no
  copy. `Pool.P0128.pv p` is P0104's parameter set with these virtual arms and all other fields unchanged. The state
  type `St (pv p)` is P0104's.
- `Pool.P0128.vbits x y b`: the bits fed to the K-query machine. The bit `b` goes on every slot whose virtual query
  equals that of slot `y`, and `false` goes everywhere else.
- `Pool.P0128.Zw`, `Pool.P0128.fomν` and `fomν_apply`: a day's coin is P0104's day coin `z ∼ qd` together with an
  independent uniform slot. Its weight is `bernWt(z)/Ns`.
- **`Pool.P0128.fom p`**, a `P0064.QCoinAlg n 1` with:
  - state `(P0104 state, slot)`;
  - play: P0104's `playL p` (Hedge over the pool, real arms);
  - query: the real arm of the stored slot's occupant (`qry p`);
  - update: P0104's update for `pv p`, fed `vbits`, with the new slot taken from the day's coin.
- **`Pool.P0128.playBlind_fom`**: the machine is P0027-play-blind, since the update never reads the played arm.
- **`Pool.P0128.memBits_fom_le`**: `memBits ≤ Ns·log₂(|ι|·2^{Lt+1}·HB+1) + Ns²·log₂(TT+1) + log₂ Ns`.

## The correspondence (`Pool/P0128/Corr.lean`)
- `Pool.P0128.runW` and `runW_eq_runFin`: the run on an infinite coin path is P0064's `runFin`.
- `Pool.P0128.zzOf` and **`Pool.P0128.ℓv`**: the virtual loss sequence of a path. On day `u`, the virtual arm of the
  observed slot carries the observed bit, and every other virtual arm carries `false`.
- **`Pool.P0128.runW_fst`**: the K-query component of the run is P0113's `runZ (pv p) (ℓv …)`. So P0113's
  `run_inv` applies pathwise to the realized virtual losses.
- `Pool.P0128.varm_eq_qry_iff` and `qry_of_occ`: the virtual query of slot `y` identifies P0095's entry-order
  occupant (`occSort`). The real query is that occupant's real arm. An empty slot credits no copy.
- `Pool.P0128.LF` (real unit losses), `Pool.P0128.yF` (the slot of unit `a`, drawn by day `a`'s coin) and
  `Pool.P0128.FR`: P0095's `foRun` with margin `Ns·θ` and P0113's ideal sampling and filter coins.
- **`Pool.P0128.ident`**: under `Hyp (pv p) NE`, for `a ≤ NE` with `Fit` before `a`:
  - `FR`'s pools at `a` are P0113's ideal pools `TP` for the virtual losses;
  - its realized estimates at times `≤ a` are `Ns ·` the virtual cumulative losses.

  The proof is by induction. The occupant comes from P0113's `run_inv` together with `varm_eq_qry_iff`. The
  estimates use P0095's `foRun_succ_est`. The pools use P0095's `foRun_pools_eq` and `est_eq_Chat`, P0083's
  `tpools_congr` and **P0125's `tpools_sc`** (margin `Ns·θ` on `Ns·data` equals margin `θ` on the data).
- **`Pool.P0128.ident_machine`** (`ident` composed with P0113's `run_inv` via `runW_fst`): for `a < NE` with `Fit a`,
  after day `a + 1`:
  - the machine's raw K-query data satisfy P0113's `Inv` for `ℓv`: the stored sub-pools are the ideal START pools
    (after inheritance and sampling); the stored table counts are the virtual cumulative losses; and the Hedge data
    are the ideal Hedge state;
  - `FR`'s BOUNDARY pools at `a` are `TP`;
  - the machine's stored copies are the members of the start pools built from `FR`'s boundary pools at `a`.

  This is the precise sense of the title's "its pools are the FO process's, its stored counts are the FO estimates
  / Ns": combined with `ident`'s estimate clause, FR's estimates are `Ns ·` the cumulative virtual losses that
  `Inv` stores.
- `Pool.P0128.hyp_pv`: P0113's `Hyp p NE` gives `Hyp (pv p) NE`, since its fields do not involve `arm`.
- **`Pool.P0128.dayLoss_real`**: on a unit where P0113's invariant holds and the pool is nonempty, the expected real
  loss of the day's play is `Σ_j pprob_j · f(arm j)`. Here `pprob` is P0089's play distribution at that round,
  computed from the **virtual** losses, with P0096's perturbation `ρM`. This is P0113's `dayLoss_eq` with a general
  loss `f` and real arms.

## Tests (`Pool/P0128/Tests.lean`)
On P0104's instance `prmEx` (`Ns = 3`):
- play-blindness, the memory bound and the slot law;
- a negative control: an empty observed slot credits no copy;
- injectivity and non-zeroness of virtual arms;
- **non-vacuity of the identification**: `hyp_pv_example` (`Hyp (pv prmEx) 4` from P0113's `hyp_example`), and
  `fit_zwF` (`Fit` at every unit on the coin path `zwF` with all K-query coins `false`). `ident_machine` is
  instantiated at unit 3 and `ident`'s estimate clause at unit 4, with all hypotheses discharged.
- **Not tested:** `dayLoss_real` on a path with a nonempty pool (on `zwF` no copy is ever sampled). Its hypotheses
  `Inv` and `Hyp` are discharged by `ident_machine`/`hyp_pv`; nonemptiness needs a sampled copy, and no test here
  builds such a path.

## Why it matters

P0027 turns a play-blind one-free-query learner with `√(nT)·polylog` regret and polylog memory into
`Õ(n^{1/3}T^{2/3})` single-query regret for **all** `n ≤ T`. P0121 (merged) gives `Õ(n^{1/3}T^{2/3} + n√T)`
through K-query blocking. This PR provides the machine for P0027's hypothesis. It reuses P0104/P0113 unchanged
through virtual per-copy arms, so that per-arm bits become per-copy importance-weighted counts, and it identifies the
machine with the FO process analysed in P0126. The regret step and the parameters remain (CLAIMED plan).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
