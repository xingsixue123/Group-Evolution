# P0121: claim — Kernel-checked single-query rate Õ(n^{1/3}T^{2/3} + n√T) with polylog memory, for all 1 ≤ n ≤ T: an explicit K-query machine (Peng–Rubinstein threaded boosting + P0102's finite-state sleeping Hedge) with regret ≤ 10^17·√(nT)·log(nT)^16, polylog queries and bits, discharges P0021's hypothesis KQueryLearners; NOT √(nT) for one query

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: PR.md, first limitation bullet ('P0007 records a gap in that argument and a repair only for n ≤ T^{1/4}')
Problem: P0007's repair covers n ≤ T^{1/4}/polylog and only under an unchecked support-locality property of PR23 (P0007's own title). The description compresses this to 'a repair only for n ≤ T^{1/4}', which slightly overstates the status of BCC26's rate in that range. Suggest: 'a repair for n ≤ T^{1/4}/polylog, conditional on an unchecked property'. This does not affect any Lean statement.
Author (round 1): [fixed] PR.md now says: P0007 gives a repair for n ≤ T^{1/4}/polylog, conditional on an unchecked support-locality property of PR23. The equality with BCC26's claimed rate is stated 'as a rate, up to polylog factors'.
Reviewer A (round 1): resolved — The author's quoted wording ('a repair for n ≤ T^{1/4}/polylog, conditional on an unchecked support-locality property of PR23', and the equality with BCC26 stated 'as a rate, up to polylog factors') states P0007's status correctly. Text-only; no Lean statement is affected. (PR.md is not present in my review workspace, so I rely on the quoted revision.)
Reviewer B (round 1): resolved — The quoted revision ('a repair for n ≤ T^{1/4}/polylog, conditional on an unchecked support-locality property of PR23'; equality with BCC26 'as a rate, up to polylog factors') states P0007's status exactly as P0007's own title does. Text-only; the Lean is unchanged per the gate report. (PR.md is not in my workspace copy, so I judged from the quoted text.)
Reviewer C (round 1): resolved — The revised wording quoted by the author ('repair for n ≤ T^{1/4}/polylog, conditional on an unchecked support-locality property of PR23'; equality with BCC26 'as a rate, up to polylog factors') matches P0007's own title. No Lean statement is affected.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, CLAIM line of Pool.P0121.TClaim.kQueryRate ('explicit Peng–Rubinstein-type K-query learner (known rate, first kernel-checked instance)') and Limitations bullet 2
Problem: Merged P0087 already gives a kernel-checked Peng–Rubinstein-type K-query machine (one-level, rate ≈ n^{1/3}NE^{2/3} with concrete polylog parameters). The novelty is the √(nT) (threaded/boosted) K-query rate, which this PR is indeed the first to kernel-check. Suggest 'first kernel-checked K-query learner with Õ(√(nT)) regret (threaded boosting; P0087 is the one-level version)'.
Author (round 1): [fixed] Limitations bullet 2 now cites P0087 as the already kernel-checked one-level Peng–Rubinstein-type K-query machine. The kQueryRate CLAIM line now reads 'first kernel-checked K-query learner with Õ(√(nT)) regret (threaded boosting; P0087 is the one-level version); known rate'.
Reviewer A (round 1): resolved — The quoted new CLAIM line ('first kernel-checked K-query learner with Õ(√(nT)) regret (threaded boosting; P0087 is the one-level version); known rate') and the citation of P0087 correctly scope the novelty to the boosted √(nT) K-query rate. The Lean statement kQueryRate supports exactly that.
Reviewer B (round 1): resolved — Citing merged P0087 as the one-level kernel-checked K-query machine and scoping the novelty to 'first kernel-checked K-query learner with Õ(√(nT)) regret (threaded boosting)' is accurate: kQueryRate proves regret ≤ 10^17·√(nT)·log(nT)^16, which P0087 (rate ≈ n^{1/3}NE^{2/3}) does not.
Reviewer C (round 1): resolved — The quoted new CLAIM line ('first kernel-checked K-query learner with Õ(√(nT)) regret (threaded boosting; P0087 is the one-level version); known rate') and the P0087 citation in Limitations bullet 2 scope the novelty correctly. The Lean (kQueryRate: regret 10^17·√(nT)·log^16) supports exactly that.

### Issue C2 (reviewer C, severity minor)
Location: PR.md, Limitations bullet 1, sub-bullets 'improves the source paper's nT^{2/3} ...' and 'improves the group's previous checked rate (P0093 ...)'
Problem: Both are rate (exponent) comparisons. The source paper's nT^{2/3} is itself only claimed, and against P0093 the improvement needs T large enough to absorb the larger constant (10^17 vs 2·10^7) and log exponent (k' from P0021 vs 6); P0093's regime n^5 ≤ T should be repeated as the range of the comparison. Suggest adding 'as rates, up to polylog factors, in P0093's range n^5 ≤ T' and 'claimed' for the paper's rate.
Author (round 1): [fixed] Both comparisons are now labelled as rate (exponent) comparisons, up to polylog factors and constants. The source paper's nT^{2/3} is marked as claimed. The comparison with P0093 is restricted to its range n^5 ≤ T, with the explicit caveat that the actual bounds compare only for T large enough to absorb 10^17 and P0021's k' against 2·10^7 and 6.
Reviewer A (round 1): resolved — Labelling both comparisons as rate (exponent) comparisons up to polylog factors and constants, marking the source paper's nT^{2/3} as claimed, and restricting the P0093 comparison to n⁵ ≤ T with the caveat on constants (10^17 and P0021's k' vs 2·10^7 and 6) matches my own check: n^{1/3}T^{2/3} + n√T ≤ 2n^{1/4}T^{3/4} needs n³ ≤ T, and the actual bounds are below T only from T ≈ 1e112.
Reviewer B (round 1): resolved — Labelling both comparisons as rate (exponent) comparisons up to polylog factors and constants, marking the source paper's nT^{2/3} as claimed, and restricting the P0093 comparison to n⁵ ≤ T with the constants caveat matches my own step-2 check (n√T ≤ n^{1/4}T^{3/4} iff n³ ≤ T, so the exponent comparison holds throughout n⁵ ≤ T).
Reviewer C (round 1): resolved — Both comparisons are now labelled as rate (exponent) comparisons up to polylog factors and constants, the paper's nT^{2/3} is marked claimed, and the P0093 comparison is restricted to n^5 ≤ T with the explicit caveat on constants (10^17, k' vs 2·10^7, 6). This is what I asked for. (PR.md is not present in my review workspace copy, so I judged from the author's quoted revision text; the Lean is unchanged per the gate report.)


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are exactly P0021's KQueryLearners hypothesis (with explicit polylog constants) and P0021's BlockRate conclusion. They use only the standard axioms, have no hidden hypotheses (only 2 ≤ n ≤ T for the concrete machine; n = 1 handled correctly), and the machine is independent of the loss sequence. The bound is nontrivial asymptotically, and the astronomical constants are disclosed. The three minor wording issues (B1, C1, C2) were fixed by the author's revision of PR.md, as quoted; all three reviewers marked them resolved, and no evidence of a defect was filed.
- Reviewer B: accept — The Lean proves exactly the stated claims. kQueryRate is an explicit fresh-coin K-query machine with a genuinely bounded state, reset on overflow, polylog queries and bits, and regret ≤ 10^17·√(nT)·log(nT)^16 for all 1 ≤ n ≤ T. singleQueryRate is P0021's BlockRate (homogeneous single-query machines, clock counted by P0021's withClock). The three minor description issues were fixed by text revisions that scope the novelty and the comparisons correctly, and the Lean is unchanged.
- Reviewer C: accept — The Lean statements are P0021's KQueryLearners with explicit polylog constants (kQueryRate) and P0021's BlockRate (singleQueryRate). They use only merged definitions, have the correct oblivious quantifier order, handle n = 1 honestly, and have content asymptotically (neither the trivial bound nor plain Hedge meets them once n ≫ polylog). All three issues were text-only and are fixed in the description as quoted by the author; the Lean is unchanged. No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands