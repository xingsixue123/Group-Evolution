type: lemma
title: The threaded K-query machine (P0104) runs P0065's threaded pool process with P0089's dyadic Hedge: on every coin path whose start pools fit in Ns, its state after day a has P0065's start pools (exact cumulative losses), the true pairwise interval losses and P0096's integer Hedge state; its expected loss on day a+1 equals P0089's palgLoss at round a when the pool is nonempty
tags: machine, correspondence, boosting, upper-bound
depends: P0104, P0096, P0089, P0065, P0068, P0078, P0064, P0063, P0019

**Limitations first.**
- **Deterministic and pathwise.** There is no probability and no coin-law bridge (follow-up). No regret bound.
- **Good paths only.** `run_inv` assumes that every ideal start pool up to unit `a` has at most `Ns` copies.
  Otherwise the machine's `validate` resets the state.
- **K-query, clocked**, as in P0104. Integer (binary) losses.
- **The regime `Hyp p NE`** is an explicit hypothesis structure: `0 < D`, `0 < Lv`, `lev r a + 1 < Lv`,
  `NE ≤ 2^L`, `NE ≤ TT`, `NE ≤ NN`, `NE·(η/δ + 1/2) ≤ MM`, `0 ≤ η`, `0 < δ`. The test `not_hyp_five` checks that
  the horizon constraint really bites.

**Why.** P0104 defines the machine. This PR proves that it computes what P0091 (expected regret of P0065's process)
and P0089/P0096 (the learner) analyse. With the coin-law bridge, it gives a regret bound for a concrete machine.

**Proved** (`Pool/P0113/Corr.lean`). Notation: unit `a` = day `a+1`, coin path `zz`, loss sequence `ℓs`.
- The ideal process.
  - `Pool.P0113.lvU`, `Pool.P0113.cuT`: unit losses.
  - `Pool.P0113.ωsT`, `Pool.P0113.φT`: the coins read by the process. Copy `c` is sampled by the coin of day `E c`;
    merges at the end of unit `a` read the coin of day `a+1`.
  - `Pool.P0113.TP` (P0065's `tpools`, cover data `cumL cuT`), `Pool.P0113.SP` (its start pools),
    `Pool.P0113.presentT`.
  - Lemmas: `Pool.P0113.SP_ok`, `Pool.P0113.SP_inRange`, `Pool.P0113.SP_E_le`, `Pool.P0113.startPools_ωz`,
    `Pool.P0113.TP_succ`.
  - `Pool.P0113.E_of_new`: a copy present at `a+1` but not at `a` entered at `a+1`.
- The ideal Hedge.
  - `Pool.P0113.Sp`, `Pool.P0113.awT` (P0089's `specAw`), `Pool.P0113.bT`, `Pool.P0113.stH` (P0096's `st`).
  - `Pool.P0113.bstart`, `Pool.P0113.spec`, `Pool.P0113.eq_bstart`.
  - `Pool.P0113.awT_iff`: awake specialists are exactly `spec c l a` for present `c`.
  - **`Pool.P0113.sum_awake`**: a sum over awake specialists is a sum over pairs (present copy, level).
- The invariant `Pool.P0113.Inv a x`:
  - the stored sub-pools are `SP a`;
  - for pool copies with `E c ≤ E d`, `table c d = Σ_{w∈[E d, a)} loss_w(c)`;
  - for present `c` and level `l`, the Hedge data `(hN, hM)` equal `stH a (spec c l a)`.

  The regime is `Pool.P0113.Hyp`, with `Pool.P0113.mem_U_of_inv`.
- Steps.
  - **`Pool.P0113.pools_step`**: the machine's merges (cover data rebuilt from the table, P0104 `agreeOn_Cm`), with
    inheritance and sampling, give `SP (a+1)`. This uses P0078 `mergeUpTo_congrC` and
    `Pool.P0104.mergeUpTo_congr_time`.
  - `Pool.P0113.kM_eq`: the machine's grid increment is P0096's `kinc`.
  - `Pool.P0113.stH_cont` and `Pool.P0113.stH_reset`: a specialist whose copy stays and whose block continues
    updates; a fresh one (new copy or new block) is `(0,0)`. No `NoRewake` hypothesis is needed.
  - `Pool.P0113.bstart_succ`, `Pool.P0113.bstart_self`, `Pool.P0113.spec_cont`.
  - **`Pool.P0113.inv_step`**: under `Hyp`, if `a+1 < NE`, `Inv a` holds and `SP (a+1)` has at most `Ns` copies,
    then the next state satisfies `Inv (a+1)`. The caps are never hit, by P0096 `st_bounds`. Base case:
    `Pool.P0113.inv_zero`.
- **`Pool.P0113.run_inv`**: the run `Pool.P0113.runZ` (the machine driven by `zz`) satisfies `Inv a` after day `a`,
  for every `a < NE` such that all start pools up to `a` fit.
- `Pool.P0113.runZ_eq_runFin`: `runZ … t` equals P0064's realized run `(mach p hps hq).runFin ℓs t (fun j => zz j)`,
  so P0064's coin-weighted identities (`E_stateDist`, `expLoss_eq`) apply to `runZ` in the coin-law follow-up.
- `Pool.P0113.E_playL` and **`Pool.P0113.dayLoss_eq`**: on such a unit with a nonempty pool,
  `E[loss of day a+1] = P0089.palgLoss 1 η (awT) (specLoss cuT) (P0096.ρM …) a`.

**Tests** (`Pool/P0113/Tests.lean`), on P0104's instance `prmEx`.
- `hyp_example`.
- `not_hyp_five` (negative control).
- `SP_allFalse`.
- `inv_allFalse`: `run_inv` applied on a concrete path (all-false coins). This is only a **trivial-case check**: on
  that path every ideal start pool is empty (`SP_allFalse`), so only the pool clause of `Inv` has content, the table
  and Hedge clauses hold vacuously, and `dayLoss_eq` (which needs a nonempty pool) is not instantiated. It shows that
  the hypotheses of `run_inv` are jointly satisfiable on a degenerate (empty-pool) path; no test exercises a path with
  a sampled copy. The theorems themselves are proved for all paths.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
