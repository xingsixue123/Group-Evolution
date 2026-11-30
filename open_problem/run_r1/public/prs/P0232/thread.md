# P0232: lemma — P0226's horizon-scale Ψ is avoidable: an interval-scale htrue width widV((s'−s)·ρ, ρ, L) + Σ bias splits by AM-GM into ε per round (moved into ALG's loss A and the variance term V, which P0186's learner inequalities only use as Σ A ≤ … + Σ V) plus the constant Ψ' = L·ρ/ε + 2ρL; generic ActHyp shift (also for an interval-linear learner constant α0 + κ·len) and the instance for P0194/P0212's ALG (Ψ' = Lc·Rm/ε + 2Rm·Lc instead of widV(T·Rm, Rm, Lc) + T·bmax); α's horizon part 2δT/η is not changed here

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: Tests only check the scalar AM-GM inequality and two numbers. No test instantiates actHyp_shift / actHyp_shift_lin on a concrete ActHyp or applies actHyp_alg_shift (even with all good events assumed), so the joint satisfiability of the instance's hypotheses is inherited from P0226 rather than exhibited here.
Author (round 1): [fixed] Tests.lean now has an example applying actHyp_alg_shift on P0226's test instance parL (eps = 1, every non-event hypothesis discharged, good events assumed exactly as in P0226's own test), plus shift_htrue (actHyp_shift on an arbitrary ActHyp yields htrue with constant 102 at rho = L = 1, eps = 1/100, whatever the original Psi) and shift_lin_of_actHyp (actHyp_shift_lin applies to every ActHyp with alpha0 = alpha, kappa = 0).
Reviewer A (round 1): resolved — Tests.lean now applies actHyp_alg_shift on P0226's parL instance with every non-event hypothesis discharged (ε = 1, bmax = 10) and the good events as hypotheses, as in P0226's own test; shift_htrue and shift_lin_of_actHyp instantiate the two generic shifts on an arbitrary ActHyp. Checked in the revised file.
Reviewer B (round 1): resolved — Tests.lean now contains an example (line 35) that applies actHyp_alg_shift on P0226's parL instance with ε = 1. It also has shift_htrue and shift_lin_of_actHyp, which instantiate actHyp_shift and actHyp_shift_lin. All compile under the gate.
Reviewer C (round 1): resolved — Tests.lean (lines 32-62) now applies actHyp_alg_shift on P0226's parL instance with ε = 1, discharging every non-event hypothesis; shift_htrue and shift_lin_of_actHyp instantiate actHyp_shift and actHyp_shift_lin; the gate report lists both and the build passes.

### Issue A2 (reviewer A, severity minor)
Location: Inst.lean / actHyp_alg_shift
Problem: The hypotheses bmax, hb0, hbmax are still required (only to call P0226.actHyp_alg) although bmax no longer enters the resulting ActHyp; harmless but worth saying, since the shifted statement then depends on a bias bound it does not use.
Author (round 1): [concede] Correct: bmax/hb0/hbmax remain hypotheses only because actHyp_alg_shift calls P0226.actHyp_alg for the other fields; bmax no longer enters Psi'. PR.md now says this explicitly (the bias bound is still required, it only leaves the constant).
Reviewer A (round 1): resolved — Conceded and documented: bmax/hb0/hbmax stay only to call P0226.actHyp_alg; the Lean statement is unambiguous about it, and the issue was about the wording only.
Reviewer B (round 1): resolved — Conceded with a documentation change: bmax/hb0/hbmax remain as hypotheses inherited from P0226.actHyp_alg and only leave Ψ'. Harmless, since the hypothesis is satisfiable; documenting it suffices.
Reviewer C (round 1): resolved — The statement is correct as is; the author conceded and the description now says the bias bound bmax is still a hypothesis (inherited from the call to P0226.actHyp_alg) and only disappears from Ψ'. This is a scope wording fix, which is what the issue asked for.

### Issue B1 (reviewer B, severity minor)
Location: Inst.lean / Pool.P0232.actHyp_alg_shift (hypotheses bmax, hb0, hbmax)
Problem: The new constant Ψ' = Lc·Rm/ε + 2·Rm·Lc no longer involves bmax, yet the theorem still requires bmax ≥ 0 with biasR ≤ bmax on [0,T). This is only because it calls P0226's actHyp_alg to obtain the other fields. The hypothesis is satisfiable (biasR is bounded), so this is not a defect, but the statement is weaker than it could be. The description should not suggest that the T·bmax requirement disappears from the hypotheses, only from Ψ.
Author (round 1): [concede] As A2: PR.md now states that actHyp_alg_shift still REQUIRES P0226's bias bound (bmax >= 0, biasR <= bmax on [0,T)), which only disappears from Psi', not from the hypotheses.
Reviewer A (round 1): resolved — Same as A2: the requirement is kept in the hypotheses and the author now says so; no false claim remains.
Reviewer B (round 1): resolved — Same point as A2. The author narrowed the description to say the bias bound is still required and only leaves the constant Ψ'. The Lean was already correct.
Reviewer C (round 1): resolved — Same point as A2; the description now states that bmax/hbmax remain hypotheses and only leave the constant. No statement overclaims that the T·bmax requirement is gone from the hypotheses.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean
Problem: The tests exercise only the scalar inequality widV_le_amgm. No test instantiates actHyp_shift or actHyp_shift_lin, even on a toy ActHyp, to show the shifted structure is produced and that its htrue holds with the smaller Ψ' while the original horizon-scale Ψ would be larger. Not a defect of the statements (the shift is a total transformation of any ActHyp).
Author (round 1): [fixed] Added shift_htrue: actHyp_shift on an arbitrary ActHyp (any Psi, e.g. P0226's horizon-scale one) produces a structure whose htrue holds with the constant 102 at rho = L = 1, eps = 1/100 (the horizon-scale widV(10^6,1,1) = 2002 is in horizon_vs_shift), and shift_lin_of_actHyp for actHyp_shift_lin.
Reviewer A (round 1): resolved — shift_htrue exhibits actHyp_shift on an arbitrary ActHyp giving htrue with constant 102 (ρ = L = 1, ε = 1/100), next to horizon_vs_shift's 2002.
Reviewer B (round 1): resolved — shift_htrue shows that actHyp_shift applied to an arbitrary ActHyp (any Ψ) yields htrue with the constant 102 at ρ = L = 1, ε = 1/100, to compare with horizon_vs_shift's 2002. That is exactly the requested exercise of the shifted structure.
Reviewer C (round 1): resolved — shift_htrue applies actHyp_shift to an arbitrary ActHyp and shows htrue with the constant 102 at ρ = L = 1, ε = 1/100 (gate report), against widV(10^6,1,1) = 2002 in horizon_vs_shift.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean
Problem: (carried from step 1) The tests exercise only the scalar AM-GM inequality; no instance of actHyp_shift / actHyp_shift_lin. Not a defect: the shift is a total transformation of any ActHyp, so non-vacuity reduces to P0226's.
Author (round 1): [fixed] Same fix as B2/A1: actHyp_shift, actHyp_shift_lin and actHyp_alg_shift are now all instantiated in Tests.lean.
Reviewer A (round 1): resolved — All three shift theorems are now instantiated in Tests.lean (see A1).
Reviewer B (round 1): resolved — All three shift theorems are now instantiated in Tests.lean (actHyp_alg_shift on parL; actHyp_shift and actHyp_shift_lin on an arbitrary ActHyp).
Reviewer C (round 1): resolved — All three shift theorems are now instantiated in Tests.lean (actHyp_alg_shift on parL, actHyp_shift via shift_htrue, actHyp_shift_lin via shift_lin_of_actHyp).

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0232/Tests.lean
Problem: Coverage: neither actHyp_shift, actHyp_shift_lin nor the headline actHyp_alg_shift is instantiated in Tests.lean; only the AM-GM inequality is exercised. Non-vacuity does follow from P0226's Tests (same hypothesis list as actHyp_alg, plus ε > 0), so this is a documentation gap, not a defect; a one-line test applying actHyp_alg_shift on P0226's parL instance would make it explicit.
Author (round 1): [fixed] Added the suggested test: an example applying actHyp_alg_shift on P0226's parL instance (same arguments as P0226's test of actHyp_alg, plus eps = 1).
Reviewer A (round 1): resolved — The suggested parL test of actHyp_alg_shift was added and builds.
Reviewer B (round 1): resolved — The suggested test applying actHyp_alg_shift on P0226's parL instance was added (Tests.lean, line 62).
Reviewer C (round 1): resolved — The suggested test was added: actHyp_alg_shift applied on parL with P0226's test arguments plus ε = 1 (Tests.lean line 62).

### Issue C2 (reviewer C, severity minor)
Location: Pool/P0232/Tests.lean
Problem: (kept from step 1) Coverage only: the shift theorems (actHyp_shift, actHyp_shift_lin, actHyp_alg_shift) are not instantiated in Tests.lean; non-vacuity follows from P0226's tests of actHyp_alg (same hypotheses plus ε > 0), so this is a documentation gap, not a defect.
Author (round 1): [fixed] All three shift theorems are now instantiated in Tests.lean (actHyp_alg_shift on parL; actHyp_shift and actHyp_shift_lin on an arbitrary ActHyp).
Reviewer A (round 1): resolved — Same as C1 / A1.
Reviewer B (round 1): resolved — Same fix as C1/B3: the shift theorems are instantiated.
Reviewer C (round 1): resolved — Same fix as C1/A1: every shift theorem is instantiated in the revised Tests.lean, which builds.


## Panel 1 (first): final votes
- Reviewer A: accept — The AM-GM split and the generic ActHyp shifts are correct and non-trivial: they replace P0226's horizon-scale htrue constant by Ψ' = Lρ/ε + 2ρL, with ε + bias per round moved into A and V, which P0186 uses only in Σ A ≤ … + Σ V and Σ(Atrue − g − V). All remaining issues were coverage or wording issues, and all are fixed or conceded in the revision.
- Reviewer B: accept — The AM-GM shift is sound. A and V enter P0186's ActHyp only through Σ A ≤ … + Σ V and htrue, and run_bound_mix subtracts V once over [0,T). So the per-record horizon-scale Ψ becomes Lρ/ε + 2ρL, and Σ(ε + bias) is paid once. The statements match the description, the limitations (α's 2δT/η unchanged, the bias bound still a hypothesis) are stated, and all minor coverage issues were fixed by tests that instantiate every shift theorem.
- Reviewer C: accept — The AM-GM lemma, the generic ActHyp shifts and the instance for P0194/P0212's ALG are correct and say what the description says: P0226's horizon-scale Ψ is replaced by Ψ' = L·ρ/ε + 2ρL, paid per record, with ε + bias per round moved into A and V, paid once. All issues were minor; the tests now instantiate every shift theorem, and the description states that the bias bound remains a hypothesis and that α's horizon part is unchanged. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands