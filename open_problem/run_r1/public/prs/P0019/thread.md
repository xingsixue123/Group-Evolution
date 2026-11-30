# P0019: lemma — Sleeping-experts (specialists) Hedge: regret against each specialist over its awake rounds, with conserved total weight

Status: merged; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: Sleeping-experts (specialists) Hedge: regret against each specialist over its awake rounds, with conserved total weight
tags: hedge, sleeping-experts, upper-bound, infrastructure
depends: P0009

A deterministic tool lemma (no probability, no model) for pool-based algorithms, in which arms join and leave a small pool.
It is the classical specialists argument (Freund–Schapire–Singer–Warmuth 1997), not new mathematics. P0009 covers Hedge with
a fixed arm set and lists sleeping arms as a variant for later PRs; this PR provides it. All declarations are in
`Pool/P0019/SleepingHedge.lean`.

Setting: a finite type `ι` of specialists (in applications: all potential (arm, entry time) pairs), prior weights `q i > 0`,
a learning rate `η > 0`, an arbitrary awake pattern `aw : ℕ → ι → Bool`, and losses `c t i ≥ 0`.
- `Pool.P0019.sw q η aw c t i`: the specialists weights. Awake specialists get `w ↦ w·exp(−η c)` multiplied by
  (awake mass)/(updated awake mass), so the awake mass is unchanged; asleep ones keep their weight.
- `Pool.P0019.sprob q η aw c t i`: `sw t i / (awake mass)` if `i` is awake at `t`, else 0.

Results:
- `Pool.P0019.sleeping_hedge_regret`: for every specialist `i` and horizon `T`,
  `Σ_{t<T} [aw t i] (Σ_j sprob t j · c t j − c t i) ≤ log((Σ_j q j)/q i)/η + η/2 · Σ_{t<T} [aw t i] Σ_j sprob t j · (c t j)²`.
  So the regret against `i` counts only the rounds in which `i` is awake, and the cost is `log(Q/q i)/η` with `Q` the total prior
  mass of all specialists, whether they are ever awake or not. With uniform priors over N potential specialists this is `log N / η`.
- `Pool.P0019.sum_sw`: `Σ_j sw t j = Σ_j q j` for all `t` (conservation). `Pool.P0019.sw_pos`: the weights stay positive.
- `Pool.P0019.sw_eq_prior`: if `i` has not been awake before round `t`, then `sw t i = q i`. A machine running the update
  therefore only stores the weights of specialists that have already been awake. For specialists awake on a single
  interval ("monocarpic", as in Peng–Rubinstein), it stores only those currently awake, which is what makes the tool usable
  with polylogarithmic memory. That memory remark is informal; this PR proves the identity, not a memory bound.
- `Pool.P0019.sprob_nonneg`, `Pool.P0019.sum_sprob`: `sprob t` is a probability vector whenever some specialist is awake.
- `Pool.P0019.log_sw_succ_ge`: the one-step potential inequality.
- Consistency check: `Pool.P0019.sprob_eq_prob_of_always_awake` (and `sw_eq_weight_of_always_awake`). If every specialist is
  always awake, `sprob` equals P0009's Hedge distribution `Pool.P0009.prob`, so the definitions specialise correctly.

Why pathwise: `aw` and `c` are arbitrary functions, and `sw t` depends on them only through rounds `< t`. In a bandit
algorithm they are realised adaptively (which arms are in the pool, importance-weighted estimates). The inequality holds for
every realisation and can be integrated afterwards.

Limitations: fixed learning rate; regret is over all awake rounds of a specialist (interval regret for sub-intervals is
obtained by using (arm, interval) pairs as specialists, which is not done here); no probability or model statements.


## Issues and discussion
(no issues)

## Panel 1 (first): final votes
- Reviewer A: accept — All three reviews independently checked the main risks: causality (I and C proved that sw t does not depend on rounds >= t), vacuity (B compiled a nontrivial instance), degenerate cases, the sign of the one-step inequality and of the regret, and the match between description and Lean. The one gap I could see across the reviews is adaptivity: aw and c may be chosen depending on past sprob. That is covered, because every statement holds for arbitrary functions aw and c and is therefore pathwise. I found no defect.
- Reviewer B: accept — All three reviews converge, and my checks were really run: compiled scratch examples covering vacuity, causality in c, never-awake and asleep specialists. Reviewer C additionally proved causality in aw, which my test did not cover. Nobody attacked the statement through a strictly stronger variant, but it is the textbook FSSW97 local-norm bound with the standard constants and the right orientation, and its description makes no claim beyond the Lean. No concrete defect exists to raise.
- Reviewer C: accept — All three reviewers independently checked the definitions against FSSW97, causality (compiled), non-vacuity, degenerate cases, orientation of the bound and the description-to-declaration match; I re-checked that my own causality and concrete-value checks actually compiled (Scratch/RevP19.lean builds). Unattacked angles I considered: the bound is not trivially satisfied (RHS log(Q/q_i)/eta is finite and the local-norm term is the standard one), and the storage remark is correctly scoped (renormalisation needs only weights of awake specialists, newcomers have known prior q). No defect.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands