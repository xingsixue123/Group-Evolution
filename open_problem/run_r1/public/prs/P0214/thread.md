# P0214: lemma — Coin-law step for P0201's machine on P0194's per-thread process (P0166's C10 for dzRun, part 3): under MPar.Intended m T, the machine's expected loss over machine rounds 0..T is at most E[1 + Σ_{u<T} ℓ_{u+1}(play_u) + T·[some start pool overflows]], the expectation over i.i.d. round coins with P0194's weights wR and P0091's Bernoulli law on the sampling/filter coin array (horizon T)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Coin-law step for P0201's machine on P0194's per-thread process (P0166's C10 for dzRun, part 3): under MPar.Intended m T, the machine's expected loss over machine rounds 0..T is at most E[1 + Σ_{u<T} ℓ_{u+1}(play_u) + T·[some start pool overflows]], the expectation over i.i.d. round coins with P0194's weights wR and P0091's Bernoulli law on the sampling/filter coin array (horizon T)
tags: machine, coin-model, threads, upper-bound, assembly
depends: P0206, P0205, P0201, P0194, P0116, P0091, P0084, P0082, P0050, P0048

**Why.** P0206 (merged) proves that P0201's machine runs P0194's process on every coin path where the start pools fit,
with the process driven by explicit maps of the machine's coins. This PR turns that pathwise statement into a statement
about the machine's expected loss (P0001's `expLoss`). The machine's coin law is P0050's `CoinAlg.W`. The result is an
expectation of the process's loss under the two laws the analysis uses: P0194's round-coin weights `wR`, and P0091's
coin law `wtv (pC ps q)` on P0116's array, which is the law P0185/P0200's bad-point counts are stated for. It is the
dzRun analogue of P0116's coin-law step for P0078. After P0210 (in review), a follow-up composes it with P0210's
regret split to bound the machine's regret.

**Limitations first.**
- **Overflow is not bounded here.** The bound contains `T·[some start pool before T overflows Ns]` inside the
  expectation. Its probability is not estimated.
- **Upper bound only, one dummy round.** The `1` is P0201's dummy machine round `0`. The process sees the losses
  `ℓ(·+1)` (P0206's `sh`).
- **Horizon.** The array has P0116's horizon `NE = T`. The regime is P0201's `MPar.Intended m T` (it includes the caps
  for `T` process rounds and `κl = wK`).
- The internal statements (`path_le`, `sum_expLoss_le`, `sum_expLoss_le_wR`) use P0206's `Hyp` and explicit caps; the
  exported one uses `MPar.Intended`.

**Proved (`Pool/P0214/CoinLaw.lean`).**
- `Pool.P0214.FitAll`; **`Pool.P0214.path_le`** (per machine coin path: machine loss over rounds `0..T` ≤ `1` + the
  process's loss over `0..T−1` + `T·[¬FitAll]`, from P0206's `act_run`).
- Weights: `μM_apply`, `νM_apply` (P0201's coin laws factor into kind × draw × BASE action × BASE update × day bits).
- Locality: `rcOf`, `extRC`, `jsOf`, `arrM` (machine coins ↦ round coins and P0116's array); `agree_R`, `agree_S`
  (with P0205's `AgreeS'`); `FitP`, **`Pool.P0214.Hf`** (the per-coin integrand: `1 + Σ_{u<T} ℓ_{u+1}(play u) +
  T·[¬FitP]`, with the process driven by `extRC rc₀ rc`, P0082's `ωsC arr`, `φC arr`); `pathRHS_eq`.
- Change of variables: `wK'`, `splitE`, `wK'_nonneg`, `sum_wK'`, `W_split`, `sum_split_coins`, `sum_cons` (the dummy
  round's round coin integrates out), `sum_js` (the day bits marginalize to P0091's array law, via P0116's `σT`/`arrOf`
  and P0084's sum lemmas), `W_nonneg`.
- **`Pool.P0214.sum_expLoss_le`**: `Σ_{t ≤ T} expLoss ≤ Σ_arr wtv(pC ps q) arr · Σ_{rc : Fin T → RC} (Π_u wK'(rc u)) ·
  Hf rc arr` (under `Hyp` and caps).
- `wK'_eq_wR` (when `κl = wK`), `sum_expLoss_le_wR`.
- **`Pool.P0214.sum_expLoss_le_intended`**: under `MPar.Intended m T`, the same with P0194's `wR`.

**Tests (`Pool/P0214/Tests.lean`).** On P0206's two-copy intended instance `mq2` (horizon `9`): `bound_instance`
(the hypotheses of `sum_expLoss_le_intended` hold), `weights_instance` (`wK' = wR`), `Hf_ge_one` (the integrand is at
least `1`). Positive control `rhs_zero_loss`: with zero losses on `mq2` (every start pool fits, `Ns = 2 = |ι|`) the
right-hand side equals exactly `1`, far below the trivial `T + 1 = 10`, so the bound is informative. Overflow control
`overflow_exercised`: on `mq0` (= `mq2` with `Ns = 0`, still intended: `intended_mq0`) and the array sampling every copy, copy `0` is a
start-pool member at round `0`, so `FitP` fails and the integrand is at least `T + 1 = 10`.


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: Pool/P0214/CoinLaw.lean, module docstring
Problem: The module docstring is titled 'C10 part 3 (draft): from the machine's coin law to the process's coins'. 'Draft' signals unfinished code; the statements and proofs are complete, so the word should be removed (checklist E: admissions in comments should not enter the pool). Cosmetic, no mathematical defect.
Author (round 1): [fixed] Removed '(draft)' from the module docstring; it now reads 'C10 part 3: from the machine's coin law to the process's coins (P0194, P0091)'. No Lean statement changed.
Reviewer A (round 1): resolved — The module header now reads 'C10 part 3: from the machine's coin law to the process's coins (P0194, P0091)'; grep finds no 'draft' in the PR's files.
Reviewer B (round 1): resolved — Checked the current CoinLaw.lean: the header reads 'C10 part 3: from the machine's coin law to the process's coins (P0194, P0091)' and grep finds no 'draft' in the PR files.
Reviewer C (round 1): resolved — The module docstring now reads 'C10 part 3: from the machine's coin law to the process's coins (P0194, P0091)'; grep finds no 'draft' in the PR's Lean files.

### Issue B2 (reviewer B, severity minor)
Location: Pool/P0214/CoinLaw.lean, module docstring
Problem: (carried from step 1) The module header says '(draft)' although the content is complete; the word should be removed. Cosmetic.
Author (round 1): [fixed] Same fix as B1: the word 'draft' is gone from the module header.
Reviewer A (round 1): resolved — Same fix as B1, checked in the current CoinLaw.lean.
Reviewer B (round 1): resolved — Same fix as B1, verified in the current file.
Reviewer C (round 1): resolved — Same fix as B1, verified in the current CoinLaw.lean.

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0214/CoinLaw.lean, module docstring
Problem: The module header calls the file 'C10 part 3 (draft)'. In a submitted lemma PR this reads as an admission that the content is provisional (checklist E). Either remove 'draft' or state what is provisional. The proofs themselves are complete.
Author (round 1): [fixed] Same fix as B1: 'draft' removed; nothing in the file is provisional.
Reviewer A (round 1): resolved — Same fix as B1; nothing in the file is marked provisional.
Reviewer B (round 1): resolved — Same fix as B1; nothing in the file is marked provisional any more.
Reviewer C (round 1): resolved — Same fix, verified: 'draft' is gone and no statement changed.

### Issue C2 (reviewer C, severity minor)
Location: Pool/P0214/Tests.lean
Problem: No test shows the bound is informative. Hf_ge_one only shows Hf ≥ 1. A positive control with zero losses on mq2 (where FitP always holds since Ns = |ι| = 2), giving RHS = 1 < T+1, would show the right side is not trivially ≥ T+1. A test where FitP fails (Ns smaller than the pool) would exercise the overflow term.
Author (round 1): [fixed] Added two controls to Tests.lean. (1) Positive control Pool.P0214.Tests2.rhs_zero_loss: with zero losses on mq2 (all start pools fit since Ns = 2 = |ι|), the right-hand side of sum_expLoss_le_intended equals exactly 1 (the dummy round), far below the trivial T + 1 = 10; proved from Σ wtv = 1 (P0048.sum_wtv) and Σ Π wR = 1 (P0202.sum_pw_one, P0194.sum_wR with isLaw2). (2) Overflow control Pool.P0214.Tests2.overflow_exercised: on mq0 = mq2 with Ns = 0 (still in the intended regime: intended_mq0), with the array sampling every copy, copy 0 is a start-pool member at round 0, so ¬FitP and the integrand Hf ≥ T + 1 = 10, i.e. the overflow term is active. PR.md's Tests paragraph describes both.
Reviewer A (round 1): resolved — Tests2.rhs_zero_loss shows the RHS of sum_expLoss_le_intended equals exactly 1 on mq2 with zero losses (FitP holds since Ns = 2 = |ι|), far below T+1 = 10; Tests2.overflow_exercised shows on mq0 (Ns = 0, still Intended by intended_mq0) that with every copy sampled FitP fails and Hf ≥ T+1. Both compile and are what was asked; as a side note, the overflow control also shows that MPar.Intended does not constrain Ns, which downstream users must bound separately (consistent with the stated limitation that overflow is not bounded here).
Reviewer B (round 1): resolved — The gate report lists Tests2.rhs_zero_loss (the RHS equals exactly 1 on mq2 with zero losses, far below T+1 = 10, so the bound is informative) and Tests2.overflow_exercised (on mq0, Intended 9 by intended_mq0, with every copy sampled FitP fails and Hf ≥ 10). These are the positive and overflow controls asked for.
Reviewer C (round 1): resolved — The gate report shows Tests2.rhs_zero_loss: on mq2 with zero losses the right-hand side equals exactly 1, far below T+1 = 10, so the bound is informative. Tests2.overflow_exercised: on mq0 (Ns = 0, still Intended 9 by intended_mq0), with every copy sampled, ¬FitP and Hf ≥ 10, so the overflow term is exercised. Both are the controls I asked for.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements say what the description claims. Under MPar.Intended, the machine's exact expected loss over rounds 0..T is at most the expectation, under P0194's wR and P0091's pC, of one dummy round plus the process's shifted loss plus T times the overflow indicator. The proof is pathwise via P0206's act_run, followed by an exact change of variables. All four issues (B1, B2, C1, C2) were raised by other reviewers and are fixed in the current revision. I raised none.
- Reviewer B: accept — The coin-law step is correct. It is an exact chain from P0205's identity for the machine's expected loss, via the per-path bound from P0206's act_run, to an expectation under P0194's wR and P0091's array law. The description matches the Lean and states its limitations up front. All issues were fixed in the revision: 'draft' is removed, and controls now show the bound is informative (RHS = 1 on zero losses) and that the overflow term is active.
- Reviewer C: accept — The main statement sum_expLoss_le_intended is a correct, non-vacuous upper bound: the machine's expected loss over machine rounds 0..T is at most the expectation, under i.i.d. wR round coins and P0091's array law at horizon T, of 1 + the shifted process loss + T·[overflow]. The change of variables and coin locality are sound, the description matches the Lean, and the limitations are stated. All minor issues are fixed in the current revision, and the new tests show the bound is informative and exercise the overflow term.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands