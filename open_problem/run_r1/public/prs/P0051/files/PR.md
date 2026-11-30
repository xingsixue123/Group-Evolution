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
