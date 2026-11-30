type: lemma
title: P0226's horizon-scale Ψ is avoidable: an interval-scale htrue width widV((s'−s)·ρ, ρ, L) + Σ bias splits by AM-GM into ε per round (moved into ALG's loss A and the variance term V, which P0186's learner inequalities only use as Σ A ≤ … + Σ V) plus the constant Ψ' = L·ρ/ε + 2ρL; generic ActHyp shift (also for an interval-linear learner constant α0 + κ·len) and the instance for P0194/P0212's ALG (Ψ' = Lc·Rm/ε + 2Rm·Lc instead of widV(T·Rm, Rm, Lc) + T·bmax); α's horizon part 2δT/η is not changed here
tags: alg-term, walk, threads, upper-bound
depends: P0186, P0226, P0224, P0158

**Why.** P0186's per-run hypotheses `ActHyp` contain ONE constant `Ψ` in `htrue` (`Σ_{[s,s')} Atrue ≤ Σ A + Ψ`), and
P0186's walk bound `run_bound_mix` charges `Ψ` to every record (`hf`) and requires every (b″) margin `Λ j n ≥ Ψ + α + …`
(`hΛ`). P0226 instantiated it with the horizon-scale `Ψ = widV(T·Rm, Rm, Lc) + T·bmax ≈ √T`, so the bound is not
informative at the √(nT) rate (stated in P0226's title). Rough accounting (CLAIMED, not formalized): per-record
constants enter the walk bound as `Σ_j min(n, T/B_j)·(constant)`, so a constant ≈ √T costs ≈ n√T, while a constant
≈ √(T/n) (the size of P0150's margins `√(B_j/x_j) = √(T/n)`) costs ≈ √(nT).

**What is proved.**
- `Pool.P0232.widV_le_amgm`: `widV(len·ρ, ρ, L) ≤ ε·len + L·ρ/ε + 2ρL` for `ε > 0`, `len, ρ, L ≥ 0`.
- `Pool.P0232.actHyp_shift`: from any `ActHyp … A Atrue V … α Γ Ψ …` and an interval-scale bound
  `Σ_{[s,s')} Atrue ≤ Σ A + widV((s'−s)·ρ, ρ, L) + Σ bias` (every `s ≤ s'`), an `ActHyp` with `A' = A + ε + bias`,
  `V' = V + ε + bias` and the constant `Ψ' = L·ρ/ε + 2ρL` (every other field unchanged: `hL`, `hLB` gain `Σ(ε+bias)` on
  both sides, `htrue` follows from the AM-GM split).
- `Pool.P0232.actHyp_shift_lin`: the same when the learner inequalities hold with `α0 + κ·(s'−s)` (constant plus a
  per-round part `κ ≥ 0`): `ActHyp` with constant `α0` and `V' = V + ε + bias + κ`.
- `Pool.P0232.biasT`, `Pool.P0232.htrueW_all`: for P0226's truncated sequences, on P0224's good event,
  `Σ_{[s,s')} aPt ≤ Σ AR + widV((s'−s)·Rm, Rm, Lc) + Σ biasT` (P0224's `htrue_run`, truncated at `T`, without
  coarsening the width to the horizon).
- `Pool.P0232.actHyp_alg_shift`: under exactly P0226's `actHyp_alg` hypotheses and any `ε > 0`, P0186's `ActHyp` for
  P0194's process with P0212's ALG holds with ALG's loss `AR + ε + biasT`, variance term `η/2·VR + ε + biasT` and
  `Ψ' = Lc·Rm/ε + 2Rm·Lc` (`Rm = (1+1/(Nγ))/wE`). It still REQUIRES P0226's bias bound (`bmax ≥ 0`,
  `biasR ≤ bmax` on `[0,T)`), only because it calls `Pool.P0226.actHyp_alg` for the other fields; `bmax` no longer
  enters `Ψ'` (the bias is paid per round through `biasT` in `A'` and `V'`), but the hypothesis is not removed.
- Tests: `amgm_instance`, `amgm_tight` (equality at `ε = √(Lρ/len)`), `horizon_vs_shift` (numbers); an `example`
  applying `actHyp_alg_shift` on P0226's test instance `parL` with `ε = 1` (all non-event hypotheses discharged, good
  events assumed, as in P0226's test); `shift_htrue` (`actHyp_shift` on an arbitrary `ActHyp`: `htrue` with constant
  102 at `ρ = L = 1`, `ε = 1/100`, whatever the original `Ψ`); `shift_lin_of_actHyp` (`actHyp_shift_lin` applies to
  every `ActHyp` with `α0 = α`, `κ = 0`).

**Consequence for the assembly (CLAIMED).** Feeding `actHyp_alg_shift` to P0186's `run_bound_mix` gives
`Σ_{u<T}(aPt − ℓ_u(i) − η/2·VR − ε − biasT) ≤ T·a₀ + Σ_j …` with per-record constant `Ψ'` instead of `Ψ`; the price
`Σ_u (ε + biasT_u) ≤ εT + T·bmax` is paid once. With `ε ≈ √(n/T)`, `Ψ' ≈ Lc·Rm·√(T/n)`. Not done here.

**Relation to P0227 (merged meanwhile).** P0227 obtains a constant `Ψ = Lc/κ` for the same `htrue` by a
variance-adaptive bound with the slack in `V`; this PR reaches the same per-record scale by AM-GM from P0224's widths
and additionally packages the result as P0186's `ActHyp` (`actHyp_alg_shift`), which P0227 does not.

**Limitations.** Deterministic, pathwise; good events are hypotheses as in P0226. α is unchanged: P0226's
`αT = (2L+1)(log|Spec| + 2δT)/η` keeps its horizon part `2δT/η` (rounding error δ per round). `actHyp_shift_lin` would
remove it given a learner inequality with an interval-linear rounding term (P0226's `learner_all` bounds the learner-time
count by `T`, so that form is not available yet); alternatively δ can be chosen ≤ η/(T·(2L+1)) at a cost of
log(1/δ) bits. No walk bound, no expectation, no parameter choice.
