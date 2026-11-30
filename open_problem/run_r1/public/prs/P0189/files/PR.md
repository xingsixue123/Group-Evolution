type: lemma
title: Design Z's BASE term (P0166's C2) for P0181's process: at each round u, the law of BASE's state under P0181's round-coin weights is the state law of P0055's subsampled machine Sub (hom AB) qB (qB = #BASE positions/S), so E[bPol_u] = its expected loss and E[Σ_{u<T}(bPol_u − ℓ_u(i))] ≤ regret(Sub) (base_term_le_regret) ≤ (1/qB)(ρ + T(1+qB)^T/2^{H+1}) by P0067 when BASE's (homogeneous) regret is ≤ ρ on prefixes ≤ min(T,H); plus prefix marginalization for P0181's coins
tags: upper-bound, subsampling, coin-model, base
depends: P0181, P0055, P0067, P0050, P0173, P0166

**Limitations first.**
- C2 only. This is the BASE term of P0166's identity
  `E[loss_u | past] − ℓ_u(i*) = (1−q−q_B)(aPol − i*) + Σ_slots … + (q+q_B)(bPol − i*)`.
- It is NOT the expectation assembly (C9). It does not sum P0181's `condLoss` over prefixes. It gives the prefix
  calculus (`W`, `ext`, `sum_W_one`, `sum_W_marg`) that C9 can use for that.
- BASE is run with its round-0 rules, as in P0181, so the bound is about `hom AB`. For P0173's homogeneous coin
  algorithms, `hom AB = AB` (`hom_eq_of_coinHom`).
- Hypotheses: `0 < S`, `0 < N`, and for the bound `0 < qB` (at least one BASE position).

**Why.** P0166's roadmap lists C2 as open: "bridge BASE component ↔ Sub (toMachine BASE) q_B (§1.2 (ii))". P0181
defined the process and its per-round identity (C1) but left this bridge out ("the link bPol ↔ P0055's subsampled
machine (P0166's C2 bridge) is not done").

**Proved** (`Pool/P0189/BaseSub.lean`).
- `Pool.P0189.hom A`: A with act/upd at round 0 for every round. `Pool.P0189.hom_isHomogeneous`: its machine is
  homogeneous. `Pool.P0189.hom_eq_of_coinHom`: `hom A = A` for P0173's `CoinHom A`.
- `Pool.P0189.qB`: `#{y | isBase y}/S`, in [0,1] (`qB_nonneg`, `qB_le_one`).
- Prefix calculus: `Pool.P0189.W ω = Π_j wR (ω j)` and `Pool.P0189.ext d ω` (the prefix extended by a default
  sequence).
  - `Pool.P0189.sum_wR_base`: averaging a round coin; a BASE round has probability qB.
  - `Pool.P0189.sum_wR_one`, `Pool.P0189.sum_W_one`: the weights sum to 1.
  - `Pool.P0189.sum_W_marg`: if g reads only the coins of rounds < u (P0181's `Agree`), its expectation over
    prefixes of any length T ≥ u equals that over length u.
- `Pool.P0189.law` (a per-round marginal statement, at each round u separately): for every `f : AB.S × AB.Y → ℝ` and every u,
  `Σ_p Sub(hom AB, qB).stateDist ℓ u p · f p = Σ_{ω : Fin u → RC} W ω · Σ_y μ(y)·f(sB(ext d ω) u, y)`.
  The machine's state also stores the current action coin, which is fresh: its law is μ, independent of sB.
  - Only the marginals at each round agree. Sub keeps its stored action coin on non-update rounds, while P0181
    redraws BASE's coin every round, so the TRAJECTORY laws differ. Do not use `law` for path-level arguments.
  - The proof is by induction. P0055's `subK_toReal` and P0050's `stepExp_toMachine` handle the machine side.
  - P0181's `sB_congr` and `sum_wR_base` handle the coin side.
- `Pool.P0189.expLoss_eq`: `(Sub (hom AB).toMachine qB).expLoss ℓ u = Σ_{ω : Fin u → RC} W ω · bPol(ext d ω) u`.
- `Pool.P0189.bPol_congr`: bPol at round u reads only coins < u.
- `Pool.P0189.base_term_le_regret` (`0 < qB`): the reusable bridge. For every arm i,
  `Σ_{ω : Fin T → RC} W ω · Σ_{u<T} (bPol(ext d ω) u − ℓ_u(i)) ≤ regret (Sub (hom AB).toMachine qB) ℓ T`.
  Any bound on Sub's regret applies: P0067's fixed-horizon form below, or P0055's anytime form.
  - Proof: `sum_W_marg` and `expLoss_eq` per round, then `bestLoss ≤ cumLoss i`.
- `Pool.P0189.base_term_le` (`[NeZero n]`, `0 < qB`, `0 ≤ ρ`): if `regret (hom AB).toMachine ℓ' m ≤ ρ` for all ℓ' and all
  `m ≤ T`, `m ≤ H`, then for every arm i,
  `Σ_{ω : Fin T → RC} W ω · Σ_{u<T} (bPol(ext d ω) u − ℓ_u(i)) ≤ (1/qB)·(ρ + T·((1+qB)^T/2^{H+1}))`.
  - Proof: `base_term_le_regret` composed with P0067's `regret_Sub_le_fixed`.

**Tests** (`Pool/P0189/Tests.lean`).
- `expLoss_flip` (informative): a BASE that flips its state at each update, with one BASE position out of two
  (`qB_parF : qB = 1/2`). The subsampled machine's expected loss at round 1 is `ℓ_1(0)/2 + ℓ_1(1)/2`, computed from
  the coin side through `expLoss_eq`.
- Negative control `qB_noBase`: with no BASE position, qB = 0, so `base_term_le` does not apply.
- `base_term_flip`: `base_term_le` instantiated, with ρ = H from the trivial regret bound.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
