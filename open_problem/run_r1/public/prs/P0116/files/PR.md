type: lemma
title: Regret of the threaded K-query pool machine (P0104/P0113) for general parameters: P0064 regret over days 0..NE ≤ 1 + P0091's expected bound for the ideal learner (P0089 Hedge with P0096's ρM: α=(2L+1)(log|Spec|+δNE)/η, β=η/2, Bep=1) + NE·(P0073 bad-run probability), via the coin-law bridge from the machine's day coins to P0091's coin array
tags: upper-bound, machine, boosting, regret
depends: P0113, P0104, P0091, P0089, P0096, P0084, P0073, P0064, P0048, P0046, P0063

**Limitations first.**
- **General parameters, K-query, clocked.** `regret_le` has explicit hypotheses: P0113's regime `Hyp`, P0091's,
  P0073's, and the capacity `Ns ≥ D·Lv·(s0 + D·Lv·S) + D·s0`. Choosing concrete polylog parameters, bounding the
  result by `√(nT)·polylog`, and P0021's single-query packaging are the follow-up (in progress in my scratch).
- **The horizon is NE + 1 days** (day 0 plays an arbitrary arm). Every copy must enter before `NE` (`hEN`).
- **The schedule is P0085's `levTh`.** P0085's caveat applies: it is a reading of PR23's schedule.
- **The bound is the bound of P0091 + P0073 for the ideal learner `Aid`**, plus `1` (day 0) and `NE·P(bad array)`.
  Its size depends entirely on the parameters.

**Why.** This closes the chain for PR23's threaded boosting with exact losses: P0065 → P0073/P0074/P0082/P0085/P0086
→ P0091 (expected regret, abstract learner) → P0089/P0096 (finite-precision learner) → P0104/P0113 (machine and
correspondence) → this PR (a `QMachine.regret` bound for a concrete finite-state machine).

**`Pool/P0116/Law.lean`**
- `Pool.P0116.σT` and `Pool.P0116.σT_inj` locate the array bits in the day coins: the sampling bit of unit `e` is on
  day `e`, and the filter bits of the merges that end unit `a` are on day `a+1`. `Pool.P0116.arrOf` reads the array.
- `Pool.P0116.zzE ω` is the day coins followed by all-false coins. With it, P0113's ideal process **equals** the
  array-driven process of P0091 (`Pool.P0116.ωsT_zzE`, `Pool.P0116.φT_zzE`, `Pool.P0116.SP_zzE`,
  `Pool.P0116.presentT_zzE`; hypothesis: every copy enters before `NE`). So the Hedge's awake sets agree at every
  time.
- The array side.
  - `Pool.P0116.SPA`, `Pool.P0116.presentA`.
  - `Pool.P0116.Aid`, the ideal learner's loss: P0089's `palgLoss` (perturbation P0096 `ρM`) while some copy is
    present, the loss of arm 0 otherwise, and `0` from `NE` on.
  - `Pool.P0116.BadA`: some start pool before `NE` exceeds `Ns`.
  - `Pool.P0116.Aid_nonneg`.
- **`Pool.P0116.path_le`** (pathwise). Days `0..NE` cost at most `1 + Σ_{a<NE} Aid a` when the array is not bad,
  using P0113 `run_inv` and `dayLoss_eq`. They cost at most `1 + NE` otherwise.
- `Pool.P0116.W_eq_bw` and **`Pool.P0116.sum_expLoss_le`**:
  `Σ_{t≤NE} expLoss ≤ 1 + Σ_{ω'} wtv(pC ps q)(ω')·(Σ_{a<NE} Aid ω' a + NE·[BadA ω'])`.
  The proof uses P0084's `sum_W_restrict` and `sum_bw_comp`, and P0113's `runZ_eq_runFin`. (Local `Fintype`
  instances `Pool.P0116.dayFintype` / P0082 `coinFintype` handle the deep coin types.)

**`Pool/P0116/Regret.lean`**
- `Pool.P0116.mem_startPools_cases` and **`Pool.P0116.card_SPA_le`**: on a P0073-good run
  (`GoodRunT`, with `tpools_card_le`), start pools have at most `D·Lv·(s0+D·Lv·S) + D·s0` copies.
- `Pool.P0116.bad_le_notGood` and **`Pool.P0116.prob_bad_le`**: `P(BadA) ≤ NE·D·δs + NE·D·(Lf+1)·K·delta`, by P0073
  `prob_not_goodRunT`.
- `Pool.P0116.palgLoss_le_one`, `Pool.P0116.Aid_le_one`, and **`Pool.P0116.hA_Aid`**: P0091's interval hypothesis
  for `Aid`, by P0089 `hedge_interval_hyp` with `|ρM| ≤ δ/2`.
- **`Pool.P0116.regret_le`**: `(mach p …).toQ.regret ℓ (NE+1) ≤ 1 + [P0091 expected_regretT bound with
  α = (2L+1)(log|Spec| + δ·NE)/η, β = η/2, Bep = 1, ρ] + NE·Pb`, where `Pb = NE·D·δs + NE·D·(Lf+1)·K·delta`.
  It holds for every loss sequence. The comparator is the best arm (`exists_bestLoss_eq`), and its copies are given
  by `cstar`.

**Tests** (`Pool/P0116/Tests.lean`), on P0104's instance `prmEx` with `NE = 4`.
- `σT_sample` and `σT_filter` (computed).
- `sum_expLoss_instance`: every hypothesis of `sum_expLoss_le` is met.
- `Aid_nonneg_le_one`.
- **Positive control for the main theorem**: `Pool.P0116.Tests.regret_le_instance` instantiates `regret_le` on a one-arm
  instance `prm1` (four copies entering at units 0..3, one thread with `Bt ≡ 1`, schedule `levTh 0`, `K = 5`, `R = 1`,
  `θ = 4`, `ps = 1/2`, `q = 0`, `s0 = 4`, `δs = 0`, `S = M0 = 16`, `kk = 4`, `Ns = 76`, `NE = 4`). Every hypothesis
  (`Hyp`, `BtHyp`, the comparator copies `cstar`, `hTm`, `hq`, the binomial-tail `hs`, `hρS`, `hNs`) is discharged, so the
  hypothesis list is jointly satisfiable (`hyp_prm1` checks the regime). This shows non-vacuity only. No instance here
  shows the bound below the trivial `T`, and the PR does not claim that.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
