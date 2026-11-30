type: lemma
title: The BASE term of P0181's process is P0055's subsampled machine (P0166's component C2): E[Σ_{t<T}(bPol_t − ℓ_t(i))] ≤ regret(Sub(toMachine AB, γB)) ≤ (1/γB)(ρ + T(1+γB)^T/2^(H+1)) with γB = #BASE positions/S, for a homogeneous (CoinHom) BASE with prefix regret ≤ ρ; plus the generic bridge (any coin model where a coin algorithm updates only on flagged rounds with independent flag and coins)
tags: upper-bound, boosting, coin-model, subsampling
depends: P0181, P0055, P0067, P0050, P0173, P0129, P0092

**Limitations up front.** This is the BASE term only (C2 of the P0166 roadmap). It bounds the BASE term of P0181's
process, i.e. `Σ_t E[bPol_t − ℓ_t(i)]` as it appears in a regret split such as the one in P0187 (under review). It
does not bound the ALG or probing terms. It needs at least one BASE position (`hB`), `0 < S`, `0 < N`, a BASE with
P0173's `CoinHom` (P0181 runs BASE's rules at round index 0), and a prefix-regret bound `ρ` for `P.AB.toMachine` on
horizons `m ≤ min(T, H)`. The bound is P0067's, with its binomial-tail term `T(1+γ)^T/2^(H+1)`. No concentration
is involved; everything is an exact law identity plus P0067.

## What is proved

**Generic bridge (`Pool.P0192.SubBridge`).** Round coins `w : Ω` carry real weights `w0` (`pw w0 ω = Π_j w0(ω_j)`).
A P0050 coin algorithm `A` is updated (rules at round 0) only on rounds whose coin is flagged, with the action and
update coins of that round and the loss of the arm it pulls (`Pool.P0192.baseRun`). `Pool.P0192.ProdLaw` is the
hypothesis that flag, action coin and update coin are independent with laws `γ`-coin, `A.μ`, `A.ν`.
- `Pool.P0192.expect_Sub_eq`: P0055's `Sub (A.toMachine) γ` has, at round `t`, the state law of `(baseRun t ω, y)`
  with a fresh `y ∼ A.μ`. So Sub's stored action coin is independent of the core state.
- `Pool.P0192.expLoss_Sub_eq_coins`: `(Sub A.toMachine γ).expLoss ℓ t` equals the weighted average of BASE's policy
  loss `pol A ℓ t s = Σ_y μ(y)·ℓ_t(act 0 s y)` at `baseRun t ω`.
- `Pool.P0192.sum_pol_eq_cumLoss`, `Pool.P0192.sum_pol_sub_le_regret`, `Pool.P0192.sum_pol_sub_le_fixed`: the same
  identity in horizon form (coins `Fin T → Ω`, prefixes `pre`), the bound `≤ regret (Sub …) ℓ T` against any fixed
  arm, and P0067's bound for `CoinHom` BASEs.
- Helpers: `Pool.P0192.sum_pw_prefix` (coins after a prefix integrate out), `Pool.P0192.sum_pw_one`,
  `Pool.P0192.ProdLaw.sum_one`, `Pool.P0192.stepExp_Sub` (one step of `Sub`).

**Instance for P0181 (`Pool.P0192.Proc181`).** `γB P = #{y | isBase y}/S`.
- `Pool.P0192.prodLaw_wR`: under P0181's round-coin weight `wR` (uniform position, uniform draw coin, BASE's coin
  laws), the flag `isBase y` and BASE's coins satisfy `ProdLaw` with `γ = γB`. `Pool.P0192.prodLaw_of_eq` covers any
  weight equal to `wR`.
- `Pool.P0192.sB_eq_baseRun`, `Pool.P0192.bPol_eq_pol`: P0181's `sB` / `bPol` on any coin sequence `ω : ℕ → RC P`
  that agrees with a prefix `ω'` below `t` are the generic `baseRun` / `pol` on `ω'`. This works for any extension
  rule, e.g. P0187's.
- `Pool.P0192.expect_bPol_eq_expLoss`: `Σ_{ω'} pw w0 ω' · bPol P ℓ (E ω') t = (Sub P.AB.toMachine γB).expLoss ℓ t`.
- `Pool.P0192.sum_expect_bPol_sub_le_regret`: `Σ_{t<T} E_{<t}[bPol_t − ℓ_t(i)] ≤ regret (Sub P.AB.toMachine γB) ℓ T`.
- `Pool.P0192.sum_expect_bPol_sub_le_fixed` and `Pool.P0192.sum_expect_bPol_sub_le_fixed'` (the second is in P0129's
  `expect ν` notation, for any PMF `ν` with real weights `wR`): `≤ (1/γB)(ρ + T(1+γB)^T/2^(H+1))`.

Use in C9: P0187's regret split has the BASE term `(nSB/S)·Σ_t E[bPol_t − ℓ_t(i)]`. With
`sum_expect_bPol_sub_le_fixed'`, this term is at most `(nSB/S)/γB · (ρ + tail) = (nSB/#BASE)·(ρ + tail)`. With the
roadmap's choice (q_B = q), that is the `(RB + T·tail)/q_B` row of P0166's table (C2).

## Tests (`Pool.P0192.Tests`)
- `γB_half` (positive): two positions, one of them BASE, give `γB = 1/2`.
- `γB_zero` (negative control): with no BASE position, `γB = 0`, so `hB` cannot be dropped.
- `bound_instance`: every hypothesis of `sum_expect_bPol_sub_le_fixed'` is met on P0181's one-position BASE test
  instance with its constant BASE (`ρ = H` via P0001's `regret_le`, `cst_hom`).
- `expect_bPol_cst`: on that instance, `expect_bPol_eq_expLoss` gives `Sub`'s expected loss as exactly `ℓ_t(1)`. This
  is a degenerate BASE whose policy does not depend on its state. The generic identity is proved for every BASE.
