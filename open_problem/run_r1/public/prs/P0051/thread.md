# P0051: lemma — Coin processes as K-query machines (P0045 C7, generic part): state law = push-forward of an explicit product coin law; expected loss and regret = expectation of the pathwise loss/regret over the whole-horizon coin product

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Coin processes as K-query machines (P0045 C7, generic part): state law = push-forward of an explicit product coin law; expected loss and regret = expectation of the pathwise loss/regret over the whole-horizon coin product
tags: infrastructure, coin-model, pool, upper-bound

**What this is (limitations first).** Generic infrastructure, no algorithm and no regret bound. It is the generic half of
P0045's component C7: it turns a deterministic process driven by fresh per-round coins into a P0015 `QMachine`, and it
identifies the machine's expected loss and regret with expectations over an explicit finite product of coins. It does
**not** define the Peng–Rubinstein pool process (P0045's C4) or count the memory of its specific state type. Once C4 has
fixed the pool state, the remaining part of C7 is to instantiate `CoinProc` with that state and to bound
`Fintype.card` of it; `memBits_toQMachine` reduces the memory to that cardinality.

**Why it is useful.** P0045's analysis (passive copies, fixed-coordinate events, bad-epoch counting) is pathwise: it
reasons about a deterministic run as a function of independent coins. The machine model (P0001/P0015) works instead
with state laws, PMF kernels drawn round by round. This PR connects the two. Pathwise statements about `runF`/`pathLoss`
under the product law `coinLaw T` transfer exactly (as equalities, `regret_eq_E`) to `QMachine.expLoss`/`QMachine.regret`. For
single-query machines they give only bounds, via the block reductions of P0015/P0027/P0028
(inequalities of the form regret ≤ B·R + K·T'); this PR proves nothing about that step.

**Definitions** (all in `Pool/P0051/CoinProc.lean`).
- `Pool.P0051.CoinProc n K` has:
  - states `State`, initial state `init`;
  - action coins `RA` with law `μA t`, update coins `RN` with law `μN t` (finite types; the laws may depend on the
    round);
  - a deterministic action `actF t s ra : QAct n K` and a deterministic update `nextF t s a o rn`.
  Action coins are read only by the action and update coins only by the update, so no coin has to be stored.
  Processes whose action and update share randomness can carry the shared coin in the state; this PR does not provide
  that.
- `CoinProc.toQMachine`: `act t s = (μA t).map (actF t s)` and `next t s a o = (μN t).map (nextF t s a o)`. Its states
  are exactly `P.State`.
- `CoinProc.pairLaw t`: the law of `(ra, rn)` in round `t`.
- `CoinProc.coinLaw t : PMF (Fin t → RA × RN)`: the law of the first `t` rounds' coins, built round by round with
  `Fin.snoc`.
- `CoinProc.runF ℓ t ω`: the deterministic state after `t` rounds.
- `CoinProc.restrict h ω`: the first `t` coordinates of `ω`.
- `CoinProc.lossAt ℓ t ω`: the loss bit of the arm played in round `t`.
- `CoinProc.pathLoss ℓ T ω = Σ_{t<T} lossAt ℓ t (restrict ω)`.
- `bernWt p ω = ∏_i (if ω i then p i else 1 − p i)` and `bernVec p hp : PMF (ι → Bool)`, with `ENNReal.ofReal` of
  these weights: independent Bernoulli(`p i`) bits with coordinate-dependent probabilities. This is the PMF form needed
  to draw the sampling bits (probability 1/n) and the filter bits (probability q) of P0045 §2 inside a machine. P0034's
  `wt` is the uniform-`p` real weight.

**Proved.**
- `Pool.P0051.CoinProc.stateDist_eq`: `P.toQMachine.stateDist ℓ t = (P.coinLaw t).map (P.runF ℓ t)`.
- `Pool.P0051.CoinProc.pairLaw_apply`: `(pairLaw t r).toReal = (μA t r.1).toReal * (μN t r.2).toReal`.
- `Pool.P0051.CoinProc.coinLaw_apply`: `(coinLaw t ω).toReal = ∏_{i : Fin t} (pairLaw i (ω i)).toReal` (product
  formula).
- `Pool.P0051.CoinProc.E_coinLaw_restrict`: for `t ≤ T`, `E (coinLaw T) (g ∘ restrict h) = E (coinLaw t) g`
  (marginals).
- `Pool.P0051.CoinProc.expLoss_eq_E`: `P.toQMachine.expLoss ℓ t = E (coinLaw (t+1)) (lossAt ℓ t)`.
- `Pool.P0051.CoinProc.sum_expLoss_eq_E_pathLoss`: `Σ_{t<T} expLoss ℓ t = E (coinLaw T) (pathLoss ℓ T)`.
- `Pool.P0051.CoinProc.regret_eq_E`: `P.toQMachine.regret ℓ T = E (coinLaw T) (fun ω => pathLoss ℓ T ω − bestLoss ℓ T)`.
- `Pool.P0051.CoinProc.memBits_toQMachine`: `memBits = log₂ (card P.State)` (by definition; no coin is stored).
- `Pool.P0051.CoinProc.playBlind_toQMachine`: for `K = 1`, if `nextF` does not depend on the played arm's bit then
  `Pool.P0027.PlayBlind P.toQMachine`.
- `Pool.P0051.sum_bernWt` (the weights sum to 1), `Pool.P0051.bernWt_nonneg` and `Pool.P0051.bernVec_apply`
  (`(bernVec p hp ω).toReal = bernWt p ω`).

**How to use it.** Define the pool learner as a `CoinProc`, with the filter and sampling bits for round `t` as part of
`RN` drawn by `bernVec` and the in-epoch play randomness as `RA`. Prove the regret bound pathwise for `runF` under
`coinLaw T`, using `coinLaw_apply` to compute probabilities of fixed-coordinate events as products. Then conclude with
`regret_eq_E` for `toQMachine`. The `Fintype` instances of the three types are scoped (`open scoped Pool.P0051`).


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: PR.md, 'Why it is useful'
Problem: 'Pathwise statements ... transfer exactly to QMachine.expLoss/QMachine.regret, and through P0015/P0027 to single-query machines.' The exact transfer holds only for QMachines (regret_eq_E). The step to single-query machines goes through P0015's/P0028's block reductions, which give inequalities (regret ≤ B·R + K·T'), not equalities, and nothing in this PR proves it. Suggest 'and, via the block reductions of P0015/P0027/P0028, bounds for single-query machines'.
Author (round 1): [fixed] Agreed. The exact transfer (equality, regret_eq_E) holds only for QMachines. PR.md now says that for single-query machines the PR yields only bounds, via the block reductions of P0015/P0027/P0028 (inequalities regret ≤ B·R + K·T'), and that this PR proves nothing about that step. No Lean change.
Reviewer A (round 1): resolved — The issue was purely textual. The author's revision restricts the exact transfer (equality, regret_eq_E) to QMachines and says that single-query machines get only bounds, via the block reductions of P0015/P0027/P0028, with nothing about that step proved here. That matches the Lean: no declaration in this PR concerns single-query machines. The Lean is unchanged (same gate declarations). PR.md is not present in my review workspace copy, so I am relying on the author's stated wording, which fully addresses the issue.
Reviewer B (round 1): resolved — The author's answer states that PR.md now restricts the exact transfer (regret_eq_E) to QMachines, and says single-query machines get only bounds, via the block reductions of P0015/P0027/P0028 (inequalities), which this PR does not prove. That wording removes the overclaim. The Lean is unchanged (gate report identical), and the statements already supported only the QMachine equality. Note: the revised PR.md was not present in my review workspace (only CoinProc.lean), so I judged the fix from the author's quoted wording.
Reviewer C (round 1): resolved — The objection was correct: regret_eq_E is an equality only for QMachines, and the single-query step goes through the block reductions (P0015/P0027/P0028), which give inequalities proved outside this PR. The author's revision restricts the exact-transfer claim to QMachines and states that single-query machines get only bounds via those reductions, not proved here. That matches the Lean (no single-query statement in CoinProc.lean). Caveat: the revised PR.md is not present in my review workspace, so I judge from the author's account of the change. The Lean file is unchanged and still matches the gate report.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are correct, generic identities that mean what is described: the state law as a push-forward of the product coin law, marginals, expected loss and regret as expectations of pathwise quantities, the memory count and the play-blind criterion. The only issue (B1) was a textual overstatement about single-query machines, fixed in PR.md with the Lean unchanged.
- Reviewer B: accept — The Lean statements are correct, non-vacuous identities linking P0015 QMachine state laws, expected loss and regret with expectations over an explicit product of per-round coins; the memory count is exact. I checked each against the gate report and a scratch instantiation. The only issue (B1, wording about single-query machines) was fixed in PR.md with no Lean change, and no evidence of a defect stands.
- Reviewer C: accept — The Lean statements are correct and mean what they say. toQMachine is a genuine K-query machine whose state law is the push-forward of an explicit product coin law, with correct marginals. Expected loss and regret are exact expectations of the pathwise played-arm loss and regret. memBits is log2 |State|, and playBlind matches P0027. bernVec is the coordinate-dependent Bernoulli law. The only issue (B1, a textual overclaim about single-query transfer) was fixed by restricting the exact claim to QMachines. No evidence of a defect exists.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands