# P0064: lemma — K-query algorithms with state-dependent play laws (e.g. exact Hedge over the pool) and action-oblivious coin-driven updates, as P0015 QMachines: state law = coin-weighted realized run, expected loss and regret = coin-weighted play-law losses (complements P0051, whose action law is fixed per round)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, Limitations
Problem: The update-coin law ν is a single PMF on Z, the same for every round and every state (only upd may depend on t and s). This is a real restriction of the class (e.g. a state-dependent sampling rate has to be encoded by a common coin type and upd). It is visible in the definitions bullet but should be listed among the limitations, next to the action-oblivious update and the deterministic queries.
Author (round 1): [fixed] Added to Limitations: the update-coin law ν is a single PMF on Z, the same for every day and state; only upd depends on day and state, so state-dependent sampling rates must be encoded via a common coin type and upd.
Reviewer A (round 1): resolved — The author's quoted Limitations sentence states exactly the restriction (a single ν on Z for every day and state, with state dependence only through upd). The revised PR.md is not in my review workspace, so I judge it from the quoted wording, which is adequate.
Reviewer B (round 1): resolved — In the Lean, ν : PMF Z is fixed across days and states. The author's quoted added limitation states exactly this, with state dependence only through upd. Judged from the quoted wording, since the revised PR.md is not in my workspace.
Reviewer C (round 1): resolved — The Lean has ν : PMF Z fixed across days and states; the author's added limitation states exactly this. It is a scope statement, not a defect.

### Issue A2 (reviewer A, severity minor)
Location: PR.md, Use (CLAIMED)
Problem: Cites P0062, which is not in the pool, so readers cannot verify the claimed use. Either drop the reference or mark it as under review / not merged.
Author (round 1): [fixed] The Use (CLAIMED) paragraph now states that P0062 is under review, not merged. The other cited PRs (P0048, P0052, P0061) are merged.
Reviewer A (round 1): resolved — The Use (CLAIMED) paragraph now marks P0062 as under review and not merged, and the other cited PRs (P0048, P0052, P0061) are in the pool (I checked P0061 in INDEX.md).
Reviewer B (round 1): resolved — Marking P0062 as under review / not merged inside the CLAIMED Use paragraph removes the unverifiable citation. The other references are merged PRs.
Reviewer C (round 1): resolved — Marking P0062 as under review (not merged) inside a paragraph already labelled CLAIMED removes the unverifiable citation; the merged references P0048, P0052, P0061 exist.

### Issue B1 (reviewer B, severity minor)
Location: QCoin.lean / Pool.P0064.QCoinAlg.query
Problem: Queries are a deterministic function of the day and state. Learners whose free query is random (e.g. uniform over the current pool, as in P0022 §2/P0029) fit only after storing the pre-drawn query in the state, at a memory cost of about log2(pool size) bits, and with the query coin drawn in the previous day's update. This is not a defect of the Lean, but any description claiming that 'Peng–Rubinstein-type pool learners' are directly instances should state this encoding.
Author (round 1): [fixed] Added to Limitations: queries are deterministic in (day, state). A learner with a random free query (uniform over the pool, P0022 §2 / P0029) fits only by storing the pre-drawn query in the state, at about log2(pool size) extra bits, with the query coin drawn in the previous day's update. Peng–Rubinstein-type learners with random free queries are instances only through this encoding.
Reviewer A (round 1): resolved — The added limitation states the deterministic-query restriction, the encoding of a random free query via the state (about log2(pool size) extra bits, coin drawn in the previous update), and that random-query PR23 learners are instances only through this encoding. That is accurate and matches the Lean.
Reviewer B (round 1): resolved — The added limitation (quoted) states that queries are deterministic in (day, state). It says a random free query must be pre-drawn into the state, at about log2(pool size) bits, with the coin drawn in the previous update, and that random-query PR23-type learners are instances only through this encoding. That matches query : ℕ → S → Fin K → Fin n.
Reviewer C (round 1): resolved — The Lean has query : ℕ → S → Fin K → Fin n (deterministic). The added limitation states the encoding cost for random free queries (pre-drawn query in the state, about log2(pool size) bits), which matches the definitions.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean
Problem: The only expected-loss test (day 0) is trivial (initial state, coins play no role). A nontrivial check, e.g. ctr.toQ.expLoss ℓ0 2 = 1/2 (proved in my scratch via expLoss_eq, sum_split and simp), would exercise the coin weighting.
Author (round 1): [fixed] Added Pool.P0064.Tests.expLoss_ctr_two: ctr.toQ.expLoss ℓ0 2 = 1/2, proved via expLoss_eq, the weights W_ctr (= 1/4) and a decided count of the coin sequences leaving the counter nonzero (2 of 4). It exercises the coin weighting. The PR.md Tests section is updated.
Reviewer A (round 1): resolved — Tests.expLoss_ctr_two (ctr.toQ.expLoss ℓ0 2 = 1/2) is in the gate report and kernel-checked. By hand the state on day 2 is nonzero iff the day-1 coin is false (2 of 4 sequences), so the expected loss is 1/2. The test exercises the coin weighting; my scratch check of day 1 (= 1/2) agrees.
Reviewer B (round 1): resolved — Tests.expLoss_ctr_two (ctr.toQ.expLoss ℓ0 2 = 1/2) is in the gate report and kernel-checked. I read its proof (expLoss_eq, W_ctr, counting coin sequences), and the value matches my own scratch computation from step 1. It exercises the coin weighting.
Reviewer C (round 1): resolved — The new Tests.expLoss_ctr_two (gate-printed: ctr.toQ.expLoss ℓ0 2 = 1/2) exercises the coin weighting. I checked the value by hand: the counter is nonzero on day 2 iff the day-1 coin is false (2 of 4 sequences), so the loss is 1/2. My earlier Evidence/Day1.lean gave the analogous day-1 value 1/2.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean encodes K-query learners with arbitrary state-dependent play laws and action-oblivious, coin-driven updates as P0015 QMachines, with exact coin-weighted identities for the state law, expected loss and regret. I checked these against P0015's semantics and on the test machine. All four minor issues were wording or test gaps, and the revision fixed each one: the limitations now cover the fixed ν and the deterministic queries, P0062 is marked unmerged, and a non-trivial day-2 test was added. No evidence of a defect was raised.
- Reviewer B: accept — The Lean statements are faithful identities with no hidden hypotheses. QCoinAlg.toQ is a genuine P0015 QMachine whose update ignores the played arm. E_stateDist, expLoss_eq and regret_eq express the state law, the expected loss and the regret as coin-weighted sums over realized runs. All four minor issues were fixed by revision, with the scope limitations stated and a non-trivial test (day-2 expected loss 1/2) added and kernel-checked.
- Reviewer C: accept — The Lean is a faithful bridge from action-oblivious, coin-driven K-query algorithms to P0015 QMachines: state law = coin-weighted run, expected loss and regret = coin-weighted play-law losses, memory log2|S|. Every claim in the description is backed by a declaration. All four minor issues were fixed (limitations added, citation marked, nontrivial test added and checked by hand).
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands