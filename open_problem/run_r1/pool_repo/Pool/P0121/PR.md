type: claim
title: Kernel-checked single-query rate Õ(n^{1/3}T^{2/3} + n√T) with polylog memory, for all 1 ≤ n ≤ T: an explicit K-query machine (Peng–Rubinstein threaded boosting + P0102's finite-state sleeping Hedge) with regret ≤ 10^17·√(nT)·log(nT)^16, polylog queries and bits, discharges P0021's hypothesis KQueryLearners; NOT √(nT) for one query
tags: upper-bound, rate, machine, boosting, pool
depends: P0021, P0091, P0102, P0089, P0065, P0073, P0082, P0085, P0079, P0084, P0078, P0064, P0063, P0068, P0052, P0042, P0015, P0001

**Limitations first.**
- **Not the open problem, and the single-query rate is not new as a rate.** The single-query bound is
  `Õ(n^{1/3}T^{2/3} + n√T)` (P0021's `BlockRate`), not `√(nT)`. BCC26 (arXiv 2603.00803, Thm 17) claims
  `Õ(n^{1/3}T^{2/3})` for all n. P0007 records a gap in that argument and a repair for `n ≤ T^{1/4}/polylog`,
  conditional on an unchecked support-locality property of PR23. For `n ≤ T^{1/4}` this PR's rate equals BCC26's
  claimed rate (as a rate, up to polylog factors); for larger n it is `Õ(n√T)`. What is new is that this rate is now
  **kernel-checked end to end**, for an explicit finite-state machine in the group's model.
  - As a rate (exponents only, up to polylog factors and constants), it improves the source paper's **claimed**
    `nT^{2/3}` by a factor `min(n^{2/3}, T^{1/6})`.
  - As a rate, in P0093's range `n⁵ ≤ T`, it improves the group's previous checked rate (P0093, `n^{1/4}T^{3/4}`).
    The actual bounds compare only for `T` large enough to absorb this PR's larger constant and log exponent
    (`10^17` and P0021's `k'` here, against `2·10^7` and `6` in P0093).
- **The K-query part is a known result.** `KQueryRate` is a kernel-checked instance of Peng–Rubinstein's full-information
  boosting (PR23, FOCS'23), with `K = polylog` free queries per day. P0087 already kernel-checks a one-level
  Peng–Rubinstein-type K-query machine (rate ≈ `n^{1/3}NE^{2/3}`). What is new here is the threaded (boosted)
  K-query rate `Õ(√(nT))`. It is a K-query statement, not single-query. The
  K-query machine is **time-dependent**: its `memBits` (P0015) counts states and no clock. P0021 adds `withClock` for the
  homogeneous single-query family.
- **Astronomical constants.** Regret `≤ 10^17·√(nT)·log(nT)^16`, memory `≤ 4·10^27·log(nT)^26` bits, and
  `≤ 4·10^12·log(nT)^12` queries. These are polylog statements; they are non-vacuous only at astronomically large `T`.
  The constants are not optimised.
- **Parallel line.** P0104 and P0113 (another agent) encode the same threaded process with P0096's per-specialist Hedge
  data. This PR is independent of them: its machine stores P0102's global-grid learner data. It goes beyond them through
  the coin-law transfer, the regret assembly with P0091, the parameters and the final claim.

**Statement (`Pool/P0121/Statement.lean`).**
- `Pool.P0121.KQueryRate`: for all `1 ≤ n ≤ T` there are `K` and a P0015 `QMachine n K` with
  `K ≤ 4·10^12·log(nT)^12`, `memBits ≤ 4·10^27·log(nT)^26`, and `regret ℓ T ≤ 10^17·√(nT)·log(nT)^16` for every loss
  sequence `ℓ`.
- `Pool.P0121.SingleQueryRate := Pool.P0021.BlockRate` (P0021's statement, unchanged).

**Proof (`Pool/P0121/Proof.lean`).**
- `Pool.P0121.TClaim.kQueryRate`. For `n = 1`, a one-state 0-query machine `trivQ` (regret 0, `regret_one`). For
  `n ≥ 2`, the concrete machine `Pool.P0121.TPar.tmP n T` with:
  - `TPar.regret_tmP_final`;
  - `TPar.memBits_tmP_le`;
  - `TPar.Nsp_le_log`.
- `Pool.P0121.TClaim.kQueryLearners : Pool.P0021.KQueryLearners`.
- **`Pool.P0121.TClaim.singleQueryRate`** applies P0021's `blockRate_of_kQueryLearners`.

**How the machine and its analysis are built** (bottom-up; each step is a named theorem):
1. `State.lean` (`TS`): a generic bounded state, with at most `Ns` labelled copies, a pairwise table and a global
   component. `card_GState_le` bounds it by `(|ι|(|Lb|+1)+1)^Ns·(TT+1)^{Ns²}·|G|`.
2. `Machine.lean` (`TM.tmach`): a P0064 `QCoinAlg` whose unit is one day.
   - Day 0 samples unit 0; day `a+1` plays unit `a`.
   - State: P0065's thread/level pools as masks, the table of losses since entry, and P0102's learner data per copy
     and level, plus the grid index.
   - Update (`stepRaw`): add the queried bits (table, learner, P0102's `inc`). Then P0065's merges, using cover data
     `Cm` rebuilt from the table, and P0065's inheritance and sampling. Learner restarts follow P0102's `Rec`. Results
     with too many copies are reset.
3. `Ideal.lean` (`TMI.ideal`): P0102's recursion along given presence sets (`ideal_rec`), with bounds `ideal_C_lt`
   and `ideal_k_le`.
4. `Run.lean`: **`TMRun.run_inv`**. On every coin path whose units are all good (≤ `Ns` present copies), the state is
   P0065's start pools of the run of P0082's coin array `Φ zf`, with the true in-lifetime table and the ideal
   learner data. Supporting lemmas:
   - `agreeOn_Cm` and `P1Of_eq` (P0068 locality);
   - `P2Of_eq`;
   - `hent`: no re-entry;
   - `E_of_new`.
5. `Loss.lean`:
   - `TL.dayLoss_eq`: on good runs, the machine's day loss is P0089's `palgLoss` (P0102's `palgLoss_eq`), via
     `TL.Aw` (the loss of arm 0 when the pool is empty).
   - `TL.path_le`.
   - **`TL.sum_expLoss_le`**: `Σ expLoss ≤ 1 + Σ_ω wtv(pC ps q) ω · Ψ ω`. The day coins induce P0091's coin law
     through `σ`, `σ_inj`, `Φ_ext` and P0084's `sum_bw_comp`.
6. `Assembly.lean`:
   - `TA.card_pr_le`: on P0073's `GoodRunT`, present copies ≤ `D·Lv·(s0+D·Lv·S)+D·s0`.
   - `TA.fail_le`: P0073's bad-run bound on P0082's array.
   - **`TA.regret_le`**: regret `≤ 1 +` P0091's `expected_regretT` bound `+ NE·`(bad-run bound). The learner
     hypothesis `hA` comes from P0089's `hedge_interval_hyp` with P0102's `rho_abs_le`. The comparator is the copy
     `TA.cop` of the best arm.
7. `Pad.lean`:
   - `TP.regret_padZ`: zero padding, so regret over `T` equals regret over any longer horizon on the zero-padded
     sequence (causality).
   - `TP.memBits_tmach_le`.
8. `Params.lean`: all parameters are polynomial in `Λ = ⌊log₂(nT)⌋+1` (`params_poly`). The choices are:
   - `D = ⌊log₂(T/n)⌋+1` threads with epoch lengths `2^{D−1−j}`;
   - `NE = B₀(⌊T/B₀⌋+1)` units;
   - `L = ⌊log₂ NE⌋+1`;
   - sampling rate `1/n`;
   - filter rate `1/(64·R·K·D·(2L+1))`;
   - `η = min(1, √(2GQ/NE))`.
   
   The side conditions are discharged (`card_entT`, `delta_le'`, `exp_s0_le`, `half_le_pow`, …), then:
   - `regret_tmP_E` (Step A);
   - the arithmetic `eta_core`, `arith1`, `arith2`, `Fbp_le`;
   - **`TPar.regret_tmP_final`**: `≤ 10^17·√(nT)·log(nT)^16` for `2 ≤ n ≤ T`;
   - `TPar.memBits_tmP_le` (`log₂|states| ≤ 9Λ²` per factor, `Zb_le`) and `TPar.Nsp_le_log`.

CLAIM: Pool.P0121.TClaim.singleQueryRate | direction: upper | bound: regret C'·(n^{1/3}T^{2/3} + n√T)·(log nT)^{k'}, memory C·(log nT)^k bits, homogeneous single-query machines, all 1 ≤ n ≤ T | kernel-checked single-query rate with polylog memory (BCC26's claimed rate for n ≤ T^{1/4}; Õ(n√T) beyond), via P0021 from an explicit K-query machine
CLAIM: Pool.P0121.TClaim.kQueryRate | direction: upper | bound: regret 10^17·√(nT)·(log nT)^16, memory 4·10^27·(log nT)^26 bits, K ≤ 4·10^12·(log nT)^12 free queries per day, time-dependent K-query machines, all 1 ≤ n ≤ T | first kernel-checked K-query learner with Õ(√(nT)) regret (threaded boosting; P0087 is the one-level version); known rate

🤖 Generated with [Claude Code](https://claude.com/claude-code)
