type: lemma
title: C2 (BASE term) for P0194's per-thread process on dzRun: with a law of round kinds and a homogeneous BASE, Σ_{t<T} E[bPol_t − ℓ_t(i)] ≤ regret(Sub(toMachine AB, wB)) ≤ (1/wB)(ρ + T(1+wB)^T/2^(H+1)); via a GENERIC bridge (any i.i.d. round-coin model where a coin algorithm updates only on flagged rounds, flag independent of its coins ⇒ its policy loss is P0055's Sub's expected loss)
tags: upper-bound, boosting, coin-model, subsampling
depends: P0194, P0189, P0055, P0067, P0050, P0173, P0129

**Limitations up front.** This covers the BASE term only (P0166's C2), and only for P0194's process (dzRun,
thread-dependent rates). P0189 is the same component for P0181's process and is merged. Its `law` is specific to
P0181's coins and cannot be applied to P0194's weighted round kinds, hence this PR. Hypotheses: P0194's
`ParD.IsLaw` (`ParD.Intended` for the final bound), `0 < N`, `0 < wB`, and a prefix-regret bound `ρ` for
`P.AB.toMachine` on horizons `m ≤ min(T, H)`. The bound is P0067's, with its tail `T(1+wB)^T/2^(H+1)`. Any other
bound on `Sub`'s regret (e.g. P0055's `regret_Sub_le_sqrt`) can be used through
`sum_expect_bPol_sub_le_regret`. There is no concentration here, only exact law identities plus P0067.

## Generic bridge (`Pool.P0202.SubBridge`; not specific to any process)

Round coins `w : Ω` carry real weights `w0`, and `pw w0 ω = Π_j w0(ω_j)`. A P0050 coin algorithm `A` is updated,
with rules at round 0, only on flagged rounds. It uses the round's action and update coins and the loss of the arm
it pulls (`Pool.P0202.baseRun`). `Pool.P0202.ProdLaw`: flag, action coin and update coin are independent with laws
`γ`-coin, `A.μ`, `A.ν`.
- `Pool.P0202.expect_Sub_eq`: the state law of `Sub (A.toMachine) γ` at round `t` is the weighted law of
  `(baseRun t ω, y)` with a fresh `y ∼ A.μ` (Sub's stored action coin is independent of the core state).
- `Pool.P0202.expLoss_Sub_eq_coins`: `(Sub A.toMachine γ).expLoss ℓ t` is the weighted average of BASE's policy loss
  `pol A ℓ t s = Σ_y μ(y)·ℓ_t(act 0 s y)` at `baseRun t ω`.
- `Pool.P0202.sum_pol_eq_cumLoss`, `Pool.P0202.sum_pol_sub_le_regret`, `Pool.P0202.sum_pol_sub_le_fixed`: the horizon
  form, the bound `≤ regret (Sub …) ℓ T` against any fixed arm, and P0067's bound for P0173-`CoinHom` BASEs.
- Helpers: `Pool.P0202.sum_pw_prefix` (coins after a prefix integrate out), `Pool.P0202.sum_pw_one`,
  `Pool.P0202.ProdLaw.sum_one`, `Pool.P0202.stepExp_Sub`.

It applies to every process in which BASE is driven this way. P0181's and P0194's processes both are, and so is any
later variant.

## Instance for P0194 (`Pool.P0202.Proc194`)
- `Pool.P0202.prodLaw_wR`: when the round kinds form a law (`ParD.IsLaw`) and `0 < N`, P0194's round-coin weight `wR`
  satisfies `ProdLaw` with flag `isB` (BASE round) and `γ = wB`. `Pool.P0202.wB_le_one` gives `wB ≤ 1`.
- `Pool.P0202.sB_eq_baseRun`, `Pool.P0202.bPol_eq_pol`: P0194's `sB` / `bPol` on any `ω : ℕ → RC P` agreeing with a
  prefix `ω'` below `t` are `baseRun` / `pol` on `ω'`. Any extension rule works, e.g. the default-coin extension
  of P0187/P0188.
- `Pool.P0202.expect_bPol_eq_expLoss`: `Σ_{ω'} pw w0 ω' · bPol P ℓ (E ω') t = (Sub P.AB.toMachine wB).expLoss ℓ t`
  for any weight `w0 = wR`.
- `Pool.P0202.sum_expect_bPol_sub_le_regret`: `Σ_{t<T} E_{<t}[bPol_t − ℓ_t(i)] ≤ regret (Sub P.AB.toMachine wB) ℓ T`.
- `Pool.P0202.sum_expect_bPol_sub_le_fixed`: in P0129's `expect ν` notation (any PMF `ν` with real weights `wR`),
  under `ParD.Intended` and `0 < wB`, the same sum is `≤ (1/wB)(ρ + T(1+wB)^T/2^(H+1))`.

In a C9 assembly for P0194's process, the BASE part of the regret split is `wB·Σ_t E[bPol_t − ℓ_t(i)]` from C1, plus
`Σ_slots x_j·(…)` for empty or retired slots. This bounds it by `ρ + tail`. With q_B = wB, that is P0166's
`(RB + T·tail)/q_B` row multiplied by `q_B`.

## Tests (`Pool.P0202.Tests`, on P0194's test instance: `wB = wE = 1/4`, one slot of rate `1/2`)
- `prodLaw_test`: `ProdLaw` holds with `γ = 1/4` (satisfiability).
- `bound_instance`: every hypothesis of `sum_expect_bPol_sub_le_fixed` holds, with its constant BASE and `ρ = H`
  (P0001's `regret_le`).
- `expLoss_cst`: `expect_bPol_eq_expLoss` gives `Sub`'s expected loss at round `t` as exactly `ℓ_t(1)`. This is a
  degenerate BASE whose policy ignores its state; the generic identity is proved for every BASE.
- `not_prodLaw` (negative control): with P0194's non-law weights (`wB = 2`), `ProdLaw` fails for every `γ` (the
  weights sum to 11/4). So `IsLaw` cannot be dropped.
