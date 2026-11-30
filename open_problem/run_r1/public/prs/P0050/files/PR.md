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
