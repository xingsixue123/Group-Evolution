type: lemma
title: K-query algorithms with state-dependent play laws (e.g. exact Hedge over the pool) and action-oblivious coin-driven updates, as P0015 QMachines: state law = coin-weighted realized run, expected loss and regret = coin-weighted play-law losses (complements P0051, whose action law is fixed per round)
tags: infrastructure, coin-model, machine, upper-bound
depends: P0015, P0051

**Limitations first.** Infrastructure only, with no algorithm and no regret bound. The update must ignore the played
arm and its loss bit; it reads only the queried bits and a fresh update coin. The queried arms must be a function of
the state. The memory statement is the trivial `log₂ |S|`.
- The update-coin law `ν` is one PMF on `Z`, the same for every day and every state. Only `upd` may depend on the day
  and the state. A state-dependent sampling rate must therefore be encoded through a common coin type and `upd`.
- The queries are a deterministic function of the day and the state. A learner whose free query is random (e.g.
  uniform over its current pool, as in P0022 §2 or P0029) fits only after storing the pre-drawn query in the state.
  That costs about log₂(pool size) extra bits, and the query coin must be drawn in the previous day's update. So
  Peng–Rubinstein-type learners with a random free query are instances only through this encoding.

**Why it is needed next to P0051.** In P0051's `CoinProc` the action is `actF t s ra` with `ra ∼ μA t`, a law that
depends on the round but **not on the state**. A K-query pool learner plays Hedge over the current pool, with
probabilities `∝ exp(−η·count)` that depend on the state and are irrational in general. These cannot be produced
exactly from a fixed finite coin law. One would have to discretize and pay an approximation term. This PR covers that
case exactly. The play law is any state-dependent `PMF (Fin n)`, and nothing about it is stored. This is possible
because in a K-query pool learner the next state does not depend on the played arm: the pool's information comes
from the free queries.

**`Pool/P0064/QCoin.lean`**:
- `Pool.P0064.QCoinAlg n K` has:
  - a finite state set `S` and a finite update-coin set `Z` with law `ν`;
  - an initial state `s0`;
  - a play law `play t s : PMF (Fin n)`;
  - queries `query t s : Fin K → Fin n`;
  - an update `upd t s bits z`, where `bits : Fin K → Bool` are the queried loss bits.
- `Pool.P0064.QCoinAlg.toQ : Pool.P0015.QMachine n K` sets `init = pure s0`,
  `act t s = (play t s).map (i ↦ (i, query t s))` and `next t s _ o = ν.map (upd t s o.2)`.
  `Pool.P0064.memBits_toQ`: memory `log₂ |S|`.
- `Pool.P0064.QCoinAlg.runFin ℓ t ω` is the realized state after `t` days with update coins `ω : Fin t → Z`.
  `Pool.P0064.QCoinAlg.W ω = Π_j ν(ω j)`, and `Pool.P0064.sum_W` shows the total mass is 1.
- **`Pool.P0064.E_stateDist`**: `E (toQ.stateDist ℓ t) f = Σ_ω W ω · f (runFin ℓ t ω)` for every `f`.
- **`Pool.P0064.expLoss_eq`**: `toQ.expLoss ℓ t = Σ_ω W ω · E (play t (runFin ℓ t ω)) (loss bit of day t)`.
- **`Pool.P0064.regret_eq`**: the regret is the coin-weighted sum of these expected losses minus `bestLoss ℓ T`.
- Helpers: `Pool.P0064.E_map'` and `Pool.P0064.E_pure'` (P0015's `E` lemmas without `DecidableEq`, robust to the
  machine's instance path), `Pool.P0064.sum_split`, `Pool.P0064.W_snoc`.

**Tests (`Pool/P0064/Tests.lean`).** A concrete 2-arm, 1-query machine: a counter of arm-0 losses that a fair update
coin may reset.
- Its realized runs are computed exactly. A negative control shows that two coin sequences give different states, so
  the update really is random.
- Every coin sequence of length 2 has weight `1/4` (`W_ctr`), and its memory is `log₂ 3`. `expLoss_eq` computes the
  day-0 expected loss as 0 (trivial: the initial state) and the day-2 expected loss as `1/2`
  (`Pool.P0064.Tests.expLoss_ctr_two`). The latter is nontrivial: it is the coin-weighted average over the four coin
  sequences, two of which leave the counter nonzero.

**Use (CLAIMED).** The K-query one-level baseline is such an algorithm. Its state holds the clock, the P0052 sub-pools
and the cumulative interval losses, and its update coins are the sampling and filter bits. Its play law is Hedge over
the start pool (P0061 `hedgeLoss`). Then `regret_eq` turns the machine's regret into the pathwise quantity analysed by
P0048, P0052, P0061 and P0062. P0062 is under review, not merged.
