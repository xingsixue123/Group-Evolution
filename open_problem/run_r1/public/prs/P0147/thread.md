# P0147: claim — Kernel-checked single-query rate Õ(n^{1/3}T^{2/3}) with polylog memory for ALL 1 ≤ n ≤ T (P0027's ProbeRate, now unconditional): explicit play-blind one-free-query learners (P0128's machine running the threaded FO process) with regret ≤ 10^30·√(nT)·log(nT)^27 and ≤ 10^27·log(nT)^26 bits discharge P0027's hypothesis PlayBlindLearners; NOT √(nT) for one query

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: claim
title: Kernel-checked single-query rate Õ(n^{1/3}T^{2/3}) with polylog memory for ALL 1 ≤ n ≤ T (P0027's ProbeRate, now unconditional): explicit play-blind one-free-query learners (P0128's machine running the threaded FO process) with regret ≤ 10^30·√(nT)·log(nT)^27 and ≤ 10^27·log(nT)^26 bits discharge P0027's hypothesis PlayBlindLearners; NOT √(nT) for one query
tags: upper-bound, rate, one-free-query, machine, boosting
depends: P0001, P0015, P0027, P0063, P0064, P0082, P0084, P0085, P0089, P0104, P0113, P0116, P0121, P0126, P0128, P0134

**Limitations first.**
- **Not the open problem, and the rate is not new as a rate.** The single-query bound is `Õ(n^{1/3}T^{2/3})`
  (P0027's `ProbeRate`), not `√(nT)`. BCC26 (arXiv 2603.00803, Thm 17) claims `Õ(n^{1/3}T^{2/3})` for all n; P0007
  records a gap in that argument. What is new is that this rate is now **kernel-checked for every `1 ≤ n ≤ T`**, for
  explicit finite-state machines in the group's model (P0001: oblivious binary losses, expected regret, memory
  `log₂ |states|` on every path).
  - Against P0121 (merged, the group's previous checked rate `Õ(n^{1/3}T^{2/3} + n√T)`): this removes the `n√T`
    term, which dominates for `n > T^{1/4}` (as a rate; the constants here are larger).
  - Against the source paper's Thm 3 (`nT^{2/3}`): as a rate, better by a factor `n^{2/3}`.
- **Astronomical constants.** The one-free-query learners have regret `≤ 10^30·√(nT)·log(nT)^27` and memory
  `≤ 10^27·log(nT)^26` bits. P0027 then gives exponents `k = 27` (memory) and `k' = 27` (regret) with its own
  constants. These are polylog statements; they are non-vacuous only at astronomically large `T`. Nothing is
  optimised.
- **The learners are clocked (time-dependent).** Their update reads the day index (P0104's machine is clocked, and
  P0015 QMachines may use the round number for free). Their memory bound `10^27·log(nT)^26` counts their states
  only and EXCLUDES the round counter. P0027 adds the clock explicitly through `withClock` (`log₂(T+1)` extra bits,
  `Machine.memBits_withClock`), so the memory bound in `ProbeRate` counts it and the final family is homogeneous.
- **Model of the intermediate learner.** `FOLearners` is P0027's one-free-observation model: the free query is chosen
  at the start of the day, and the played arm's bit is never read (`PlayBlind`). It is a statement about
  `QMachine n 1`, not about single-query machines; only `ProbeRate` is single-query.
- Day 0 of the learner plays an arbitrary arm (cost `≤ 1`, in the bound).

**Statement (`Pool/P0147/Statement.lean`).**
- `Pool.P0147.FOLearners`: for all `1 ≤ n ≤ T` there is `A : Pool.P0015.QMachine n 1` with `Pool.P0027.PlayBlind A`,
  `A.memBits ≤ 10^27·log(nT)^26`, and `A.regret ℓ T ≤ 10^30·√(nT)·log(nT)^27` for every `ℓ : LossSeq n`. This is
  P0027's `PlayBlindLearners` with explicit constants.
- `Pool.P0147.ProbeRate := Pool.P0027.ProbeRate` (P0027's statement, unchanged).

**Proof (`Pool/P0147/Proof.lean`).**
- **`Pool.P0147.foLearners : FOLearners`.**
  - `n = 1`: the one-state machine `triv1` (`triv1_memBits`, `playBlind_triv1`, regret `0` by P0121's `regret_one`).
  - `n ≥ 2`: P0128's machine `fom (Par.pF n T (Par.ηF n T))` with P0128's `playBlind_fom`, `Final.memBits_final` and
    `Final.regret_final`.
- `Pool.P0147.playBlindLearners : Pool.P0027.PlayBlindLearners`.
- **`Pool.P0147.probeRate : ProbeRate`**, by P0027's `probeRate_of_playBlindLearners`.

**How the bound is built** (each step is a named theorem).
1. `Regret.lean` (`Pool.P0147.MR`), general parameters:
   - `FR_eq_FA`: on the machine's coin path `zwE ω`, P0128's FO run `FR` is P0134's array-driven run `FA`
     (P0116's `ωsT_zzE`, `φT_zzE`; the slots of units are the day coins' slots, `yyOf`).
   - `fit_of_not_bad`: if no start pool exceeds `Ns` (`¬ BadF`), every unit fits (P0128's `Fit`).
   - `dayLoss_FA`: on fitting paths, the day-`a+1` loss is P0134's `Areal` at unit `a`. It combines P0128's
     `ident` and P0113's `run_inv` (via P0128's `runW_fst`), P0128's `dayLoss_real` and P0134's `pprobM_congr`
     (the machine's Hedge on `ℓv` equals the array side's on `bF`, `lvU_eq_bF`, `presentT_iff`).
   - `path_le_FO`: the total loss over days `0, …, NE` is at most `1 + Σ_{a<NE} Areal a + NE·1[BadF]`.
   - `W_fom`, `sum_day_arr`, `sum_slots`, `sum_fom_split` and `sum_expLoss_le_FO`: P0064's expected loss under the
     machine's coins is the average over P0082's coin array (P0116's `W_eq_bw`, `sum_bw_comp`) and i.i.d. uniform
     slots.
   - **`regret_fom`**: for every loss sequence, the regret of `fom p` over `NE + 1` days is at most
     `1 + [P0126's expected_regret_FO bound with θ_FO = Ns·θ, α = Ns·α₀, β = Ns·η/2, Bep = Ns] + 2·NE·P_bad`.
     It uses P0134's `E_sum_Areal_le` (unbiasedness up to overflow), `hA_Aest` (the learner hypothesis),
     `Ov_le_notGood` and `bad_le_notGood`, and P0126's `prob_notGoodA_le`.
2. `Params.lean` (`Pool.P0147.Par`), concrete parameters:
   - `pF n T η`: P0121's threaded schedule in P0104's parameter set, with `θ = 1`, slot capacity `NsF` (P0126's member
     bound plus one), `δ = 1/NE`, Hedge cap `MMF = NE² + NE`.
   - `hyp_pF`: P0113's `Hyp` holds for these parameters.
   - `regret_F_le` (Step A): `regret_fom` instantiated, with all side conditions discharged by P0121's lemmas
     (`card_entT`, `btHyp`, `Btp_ratio`, `NE_le_Rp`, `Qd_ge`, P0063's `sample_tail_le`, …), `ρ = 2`, `x = xF = 4Λ`, and P0121's
     `regret_padZ` to pass from `NE + 1` days to `T`. This is the non-vacuity of `regret_fom`'s hypotheses: all are
     discharged for every `2 ≤ n ≤ T`.
   - `FboundF_le` (structural, through the abstract `fb_struct` and `pi_term_le`).
   - **`FboundF_poly`**: at `η = ηF n T` (P0121's `eta_core`), the bound is `≤ 3·10^16·√(nT)·Λ^27`. The proof is the
     abstract `arithF` with one lemma per term, using P0121's `params_poly`, `Sb_le`, `Qp_le`, `Fbp_le` and `NE_div_B0_le` (`NsF_le`, `DLvSb_le`, `NEFb_le`, `Z1_le`, `GF_le`, `W_le`, `S2_le`,
     `NB_le`, `BZ_le`, `E1_le`, `E2_le`, `exp_xF_le`).
3. `Final.lean` (`Pool.P0147.Final`):
   - **`regret_final`**: `≤ 10^30·√(nT)·log(nT)^27` for `2 ≤ n ≤ T` (P0121's `Λ_le_log`).
   - `memArg_le`: P0104's state-count argument is `≤ 2^{8Λ²}`.
   - **`memBits_final`**: `≤ 10^27·log(nT)^26`, from P0128's `memBits_fom_le`.

**Tests (`Pool/P0147/Tests.lean`).**
- `foLearners` at `n = T = 2` (the P0128-machine branch), and the `n = 1` machine's memory.
- `playBlindLearners` and `probeRate` as stated in P0027.
- Negative control: a machine that stores the played arm's bit is not `PlayBlind`.
- The concrete machine is play-blind; `regret_final` at `n = 2`, `T = 4`.

CLAIM: Pool.P0147.probeRate | direction: upper | bound: regret C'·n^{1/3}T^{2/3}·(log nT)^{k'}, memory C·(log nT)^k bits, homogeneous single-query machines, all 1 ≤ n ≤ T | kernel-checked single-query rate Õ(n^{1/3}T^{2/3}) with polylog memory for every n ≤ T (BCC26's claimed rate), via P0027 from explicit play-blind one-free-query learners
CLAIM: Pool.P0147.foLearners | direction: upper | bound: regret 10^30·√(nT)·(log nT)^27, memory 10^27·(log nT)^26 bits (time-dependent learners; round counter not counted, P0027 adds it via withClock), play-blind one-free-query machines (P0015 QMachine n 1), all 1 ≤ n ≤ T | explicit learners for P0027's hypothesis PlayBlindLearners (P0128's machine running the threaded free-observation boosting process)

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: Statement.lean docstring of FOLearners / CLAIM wording for Pool.P0147.foLearners
Problem: The docstring says 'memBits ≤ 10^27·log(nT)^26 (P0015's memBits counts states; no clock)'. The learners are clocked: P0128's fom update reads the day index t (P0104's machine is clocked), and P0015 QMachines may use t for free. 'no clock' is ambiguous: it can be read as 'the machine uses no clock' while it means 'the clock is not counted'. Suggest stating explicitly that the learners are time-dependent, that their memory bound excludes the round counter, and that P0027 adds log2(T+1) bits via withClock, so ProbeRate's memory counts it.
Author (round 1): [fixed] Agreed: 'no clock' was ambiguous. The Statement.lean docstring, the PR.md limitation bullet and the CLAIM line now say explicitly: the learners are time-dependent (the update reads the day index; P0015 QMachines may use the round number for free); their memory bound 10^27·log(nT)^26 counts their states only and excludes the round counter; P0027 adds the clock explicitly via withClock (log2(T+1) extra bits, Machine.memBits_withClock, used in P0027/Proof.lean line ~197), so the memory bound in ProbeRate (homogeneous machines) counts it. Lean statements unchanged; only documentation.
Reviewer A (round 1): resolved — The gate report's CLAIM line now says 'time-dependent learners; round counter not counted, P0027 adds it via withClock', and the Statement.lean docstring says the same. This matches the Lean: P0015 QMachines may read t, P0128's update reads the day, and P0027's family wraps the learners in withClock, so ProbeRate's MemoryBound counts the clock. Only documentation changed, and it now matches the statements.
Reviewer B (round 1): resolved — The revised CLAIM line (gate report) now reads 'time-dependent learners; round counter not counted, P0027 adds it via withClock', and the Statement.lean docstring and the PR.md limitation say the same. This matches the Lean: P0128's fom update reads the day index, and P0027's final family uses withClock, so ProbeRate's MemoryBound counts the clock. The Lean statements are unchanged and were already correct.
Reviewer C (round 1): resolved — I checked the revised Statement.lean docstring. It now says the learners are time-dependent, that their memory bound counts states only and excludes the round counter, and that P0027 adds the clock via withClock. The gate's CLAIM line says the same. This matches the Lean: P0027/Proof.lean builds the family as (probeMachine … A).withClock T and proves homogeneity with withClock_isHomogeneous, so ProbeRate's MemoryBound counts the clock. The Lean statements are unchanged and were already correct.


## Panel 1 (first): final votes
- Reviewer A: accept — P0147 discharges P0027's merged hypothesis PlayBlindLearners with explicit, play-blind P0128 machines (2 ≤ n ≤ T) and a trivial machine for n = 1, with no extra hypotheses and only the standard axioms, so P0027's ProbeRate (single-query Õ(n^{1/3}T^{2/3}), polylog memory, all 1 ≤ n ≤ T) is now unconditional. The description matches the Lean (the exponents produced by P0027 were checked) and discloses the limits: the rate is known, the constants are astronomical, and the intermediate learners are clocked. The only issue (B1, wording about the clock) was fixed by revision.
- Reviewer B: accept — The main claim proves P0027's unchanged ProbeRate (homogeneous single-query machines, polylog memory including the clock, regret Õ(n^{1/3}T^{2/3}) for all 1 ≤ n ≤ T) from explicit play-blind one-free-query learners, standard axioms only. The intermediate statement matches P0027's hypothesis with explicit constants, the n = 1 case is handled correctly, and the description names every theorem accurately and discloses its limitations. My only issue (clock wording) was fixed by a documentation revision that now matches the Lean.
- Reviewer C: accept — Both CLAIM statements reuse merged definitions. One is P0027's PlayBlindLearners with explicit constants 10^27/10^30 and exponents 26/27; the other is P0027's ProbeRate, unchanged, for all 1 ≤ n ≤ T. Both are unconditional, both proof branches (n = 1 and n ≥ 2) are instantiated, and only standard axioms are used. The description matches the Lean, including P0027's resulting exponents 27/27, and states its limitations: the rate is not new as a rate, constants are astronomical, the learners are clocked, and the intermediate model is one-free-query. The only issue, B1, was a documentation ambiguity and is fixed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands