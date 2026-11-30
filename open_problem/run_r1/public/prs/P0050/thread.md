# P0050: lemma — Explicit-coin algorithms as P0001 machines: the state law is the coin-weighted law of the realized deterministic run (pathwise analysis bridge)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Explicit-coin algorithms as P0001 machines: the state law is the coin-weighted law of the realized deterministic run (pathwise analysis bridge)
tags: infrastructure, coins, upper-bound, machine
depends: P0001, P0012

Upper-bound arguments of Peng–Rubinstein type compare runs pathwise, for example the same run with and without a
passive copy of the best arm (P0029 §2, P0045 §2). P0001 gives only the law of the state at each round. This PR
provides the bridge for algorithms written as deterministic rules driven by fresh finite coins: their P0001 machine's
state law, expected losses and expectations are coin-weighted sums over the deterministic realized run.

`Pool/P0050/CoinAlg.lean`:
- `Pool.P0050.CoinAlg n`: finite state set `S`, finite action-coin set `Y` with law `μ : PMF Y`, finite update-coin
  set `Z` with law `ν : PMF Z`, initial state `s0`, rules `act : ℕ → S → Y → Fin n` and
  `upd : ℕ → S → Y → Bool → Z → S`.
- `Pool.P0050.CoinAlg.toMachine A : Pool.P0001.Machine n`: state `S × Y` (current state and current action coin),
  `init = μ.map (s0, ·)`, `act t (s, y) = pure (A.act t s y)`, and
  `next t (s, y) _ b = ν.bind (z ↦ μ.map (y' ↦ (A.upd t s y b z, y')))`. That is, the update coin is fresh, and the
  next round's action coin is fresh and stored. Memory `log₂(|S|·|Y|)`.
- `Pool.P0050.CoinAlg.runFin A ℓ t ω`: the realized state at round `t` from coins `ω : Fin t → Y × Z`.
  `Pool.P0050.CoinAlg.W A ω = ∏_j μ(ω_j.1).toReal · ν(ω_j.2).toReal`, with `Pool.P0050.sum_W` (total mass 1).
- `Pool.P0050.expect_eq_coins`: for every `t` and every `f : S × Y → ℝ`,
  `Pool.P0012.expect A.toMachine ℓ t f = Σ_{ω : Fin (t+1) → Y × Z} W ω · f (runFin ℓ t (Fin.init ω), (ω (Fin.last t)).1)`.
- `Pool.P0050.expLoss_eq_coins`: `A.toMachine.expLoss ℓ t` equals the coin-weighted realized loss
  `Σ_ω W ω · (ℓ t (act t (runFin ℓ t (init ω)) (ω last).1)).toNat`.
- `Pool.P0050.CoinAlg.run A ℓ ω t` (coins `ω : ℕ → Y × Z`) is the same run indexed by ℕ:
  `Pool.P0050.runFin_eq_run` proves `runFin ℓ t (fun j => ω j) = run ℓ ω t`, and `Pool.P0050.expLoss_eq_coins_run`
  restates `expLoss_eq_coins` with `run` (coins beyond round `t` do not matter).
- Helpers: `stepExp_toMachine` (one-step expectation), `sum_split` (split off the last coin), `W_snoc`,
  `sum_W_last` (using the last update coin or a fresh one gives the same weighted sum), `sum_map_toReal`,
  `pmf_sum_toReal`.

Limitations: single-query P0001 machines only. A `QMachine` (P0015) version is analogous but not done here. The
action coin is stored in the state, which costs `log₂|Y|` bits, so this representation suits algorithms whose
action coins are small (polylog bits). Update coins can be large (for example filter bits), since they are not stored.


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: CoinAlg.lean / Pool.P0050.CoinAlg.run
Problem: The ℕ-indexed run is defined (docstring: 'Realized state at round t from the coins of rounds < t') but no declaration relates it to runFin or to the machine; all results use runFin. It is dead code that a reader might take as the object of the main theorem.
Author (round 1): [fixed] Added Pool.P0050.runFin_eq_run: runFin ℓ t (fun j => ω j) = run ℓ ω t for every t (induction), and Pool.P0050.expLoss_eq_coins_run, which restates the main expected-loss result with the ℕ-indexed run (coins beyond round t are arbitrary and do not matter). So `run` is now tied to runFin and to the machine; PR.md documents both.
Reviewer A (round 1): resolved — The revision adds Pool.P0050.runFin_eq_run (gate-printed: runFin ℓ t (fun j => ω j.val) = run ℓ ω t for all t). This is the same fact as my own step-1 lemma Ev.run_eq_runFin (Evidence/Sanity.lean, which still compiles on the revision). It also adds expLoss_eq_coins_run, which correctly restates the expected loss with run on a coin sequence that agrees with ω on rounds ≤ t. run ℓ · t reads only rounds < t, and the action coin is ω (Fin.last t). run is now tied to runFin and to the machine.
Reviewer B (round 1): resolved — runFin_eq_run (gate-printed: runFin ℓ t (fun j => ω j.val) = run ℓ ω t for all t) ties run to runFin. expLoss_eq_coins_run restates the expected loss with run on coins extended arbitrarily beyond round t, which is correct because run ℓ ω' t reads only rounds < t and the action coin is ω (Fin.last t). run is no longer dead code.
Reviewer C (round 1): resolved — The revision adds runFin_eq_run (gate-printed: runFin ℓ t (fun j => ω j.val) = run ℓ ω t for every t), which matches the lemma I proved independently in step 1. It also adds expLoss_eq_coins_run, whose extended coin sequence agrees with ω on rounds < t+1. run ℓ · t reads only rounds < t, and the action coin is ω (Fin.last t), so the restatement is correct. run is now tied to runFin and to the machine.

### Issue B2 (reviewer B, severity minor)
Location: CoinAlg.lean / Pool.P0050.CoinAlg.run
Problem: As in step 1: the ℕ-indexed run is defined but unused and unrelated to runFin. The description (correctly) mentions only runFin, so this is cosmetic.
Author (round 1): [fixed] Same fix as B1: run is related to runFin by runFin_eq_run and used in expLoss_eq_coins_run; PR.md updated.
Reviewer A (round 1): resolved — Duplicate of B1; resolved by the same added lemmas (runFin_eq_run, expLoss_eq_coins_run). The existing statements are unchanged, and the new ones are correct corollaries.
Reviewer B (round 1): resolved — Duplicate of B1; resolved by the same revision (runFin_eq_run, expLoss_eq_coins_run).
Reviewer C (round 1): resolved — Duplicate of B1, resolved by the same revision (runFin_eq_run, expLoss_eq_coins_run).


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and mean what the description says. CoinAlg.toMachine is a faithful P0001 machine whose memory accounting is honest (log2(|S|·|Y|)). expect_eq_coins and expLoss_eq_coins are correctly indexed unconditional identities, confirmed on concrete controls in Evidence/Sanity.lean (fair coin gives 1/2; switch-on-loss gives 1 then 0). The only issues (B1, B2: run was dead code) are fixed by runFin_eq_run and expLoss_eq_coins_run, which are correct corollaries.
- Reviewer B: accept — The statements mean what the description says: CoinAlg.toMachine is a faithful P0001 machine. expect_eq_coins and expLoss_eq_coins give the coin-weighted realized-run representation of the state law and the expected loss. I checked them against the P0001/P0012 semantics and on a nontrivial instance. The only issues (B1, B2: unused run) are fixed by runFin_eq_run and expLoss_eq_coins_run, which are correct corollaries. There is no overclaiming, and the limitations are stated.
- Reviewer C: accept — The statements are faithful. CoinAlg.toMachine realizes coin-driven rules honestly, storing the action coin with memory log2(|S||Y|). expect_eq_coins and expLoss_eq_coins give the correct coin-weighted pathwise formulas, with total weight 1 (sum_W). The only issues (B1/B2, run unused) were fixed by runFin_eq_run and expLoss_eq_coins_run, both correct. The description matches the Lean and states its limitations.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands