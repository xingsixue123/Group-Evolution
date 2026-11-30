type: lemma
title: ALG's interval guarantees for P0223's credit term (hint: ALG vs BASE on every interval; hA: ALG vs every copy on its active windows) from P0186's ActHyp by chaining htrue, hLB/hL, hIXB/hIX and hDr: ρ₀ = Ψ + α + Γ, v = V, r x t = (Ψ + α + Γ) + V[E x, t); instance for P0194 with P0212's ALG (P0226's truncated sequences, P0208's PresAct bridge), and P0223's pathwise probing bound with both hypotheses discharged from such an ActHyp (pathwise; v and r are path-dependent, so P0228's expectation form with fixed v, r does not apply directly); WD ≤ 0 only; the rate of the resulting bound (Ψ, α, ε trade-offs) is NOT evaluated
tags: alg-term, probing, threads, upper-bound
depends: P0186, P0226, P0223, P0208, P0232

**What it is.** P0223's `credit_D`/`probe_credit_pathD` take ALG's interval guarantees `hint` and `hA` as hypotheses.
P0186's per-run hypotheses `ActHyp` imply both. `ActHyp` is instantiated for P0194/P0212 by P0226 (`actHyp_alg`,
with horizon-scale `Ψ = widV(T·Rm, Rm, Lc) + T·bmax`) and by P0232 (`actHyp_alg_shift`, with
`Ψ' = Lc·Rm/ε + 2Rm·Lc` for a free `ε > 0`, at the price of `ε + biasT` per round in `V`). **This PR does not
evaluate the rate:** the bound charges `ρ₀ = Ψ + α + Γ` per credit window and `V` summed over windows and over
`[0,T)`, so with P0226's instance `ρ₀` is horizon-scale, with P0232's shift `Σ V` contains `ε·T`, and in both cases
`α = αT = (2L+1)(log|Spec| + 2δT)/η` keeps the horizon term `2δT(2L+1)/η` unless δ is chosen small. Whether the
probing term is informative at the √(nT) rate depends on these parameter choices, which are not made here.

**Declarations.**
- `Pool.P0241.alg_vs_base` (generic): `Σ_{[s,s')} Atrue ≤ Σ bpol + (Ψ + α + Γ) + WD(s'−s) + Σ V`
  (`htrue`, `hLB`, `hIXB`, `hDr`).
- `Pool.P0241.alg_vs_copy` (generic): on `PresAct f s s'`, `Σ Atrue ≤ Σ ℓ f + (Ψ + α + Γ) + Σ V` (`htrue`, `hL`, `hIX`).
- `Pool.P0241.ActHypD`: P0186's `ActHyp` with P0226's sequences for P0194's process with P0212's ALG (truncated
  `ℓt`, `aPt`, `bPt`; any `cI, A, V, cB, drawn, Bhat, α, Γ, Ψ, W, WD, WB`, so it covers P0226's `actHyp_alg` and
  P0232's `actHyp_alg_shift`).
- `Pool.P0241.psi_nonneg` (generic): `0 ≤ Ψ + α + Γ` for any `ActHyp` (empty interval), so it is not a hypothesis.
- `Pool.P0241.hint_of_actHyp`: with `WD ≤ 0`, P0223's `hint` with `ρ₀ = Ψ + α + Γ`, `v = V`, `c = 0` on `[a,b) ⊆ [0,T)`.
  **Scope:** a positive draw width `WD` is not handled (it could go into `c·√(b−a)` or `ρ₀`); P0226's and P0232's
  instances have `WD = 0`.
- `Pool.P0241.hA_of_actHyp`: P0223's `hA` with `r x t = (Ψ + α + Γ) + V[E x, t)` (P0208's `presAct_iff`).
- `Pool.P0241.probe_credit_actHyp`: P0223's `probe_credit_pathD` for P0194/P0212 with `hint` and `hA` discharged from
  an `ActHypD` (plus `V ≥ 0` and `WD ≤ 0`; `Ψ + α + Γ ≥ 0` is derived by `psi_nonneg`).
- Tests: `hWD_zero`, an `example` of `alg_vs_base` with `WD = 0`, and an `example` on P0226's test instance (`parL`,
  good events assumed as in P0226's own test) where the conclusion of `Pool.P0226.actHyp_alg` is fed to
  `hint_of_actHyp`, `hA_of_actHyp` and `psi_nonneg` (the bridge applies to the merged `ActHyp`).

**Limitations.** Pathwise; a correct bound whose rate is not evaluated (see above). `V` and `r` depend on the coin path, while P0228's `AlgOK`/`slot_expect` take them as fixed
functions; an expectation version needs P0228's generic `slot_expect_of` with a path-dependent rest (not done). The
`ActHyp` itself holds only on the good events of P0226 (their probabilities: P0203, P0216, P0220, P0224; not combined
here). With P0232's shift, `V = η/2·VR + ε + biasT` (`V ≥ 0` needs `VR ≥ 0`, `biasT ≥ 0`; hypotheses here).
