# P0241: lemma — ALG's interval guarantees for P0223's credit term (hint: ALG vs BASE on every interval; hA: ALG vs every copy on its active windows) from P0186's ActHyp by chaining htrue, hLB/hL, hIXB/hIX and hDr: ρ₀ = Ψ + α + Γ, v = V, r x t = (Ψ + α + Γ) + V[E x, t); instance for P0194 with P0212's ALG (P0226's truncated sequences, P0208's PresAct bridge), and P0223's pathwise probing bound with both hypotheses discharged from such an ActHyp (pathwise; v and r are path-dependent, so P0228's expectation form with fixed v, r does not apply directly); WD ≤ 0 only; the rate of the resulting bound (Ψ, α, ε trade-offs) is NOT evaluated

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Pool/P0241/Tests.lean
Problem: Tests do not instantiate the P0194/P0212 bridge (hint_of_actHyp, hA_of_actHyp, probe_credit_actHyp) on any concrete ActHypD, e.g. P0226's actHyp_alg conclusion (or P0232's shifted one), even with good events assumed. So the claim that the instance composes with the merged ActHyp is not exhibited in the PR (a reviewer-side check shows the P0226 conclusion does type-check as ActHypD).
Author (round 1): [fixed] Added an example in Tests.lean on P0226's test instance (parL, good events assumed exactly as in P0226's own test) that builds `H := Pool.P0226.actHyp_alg …` and applies `hint_of_actHyp … H (fun _ => le_rfl)`, `hA_of_actHyp … H` and `psi_nonneg H`; it compiles, so the merged ActHyp is an ActHypD with WD = 0.
Reviewer A (round 1): resolved — Tests.lean now builds H := Pool.P0226.actHyp_alg on parL (good events as hypotheses) and applies hint_of_actHyp, hA_of_actHyp and psi_nonneg to it; it compiles in the current revision.
Reviewer B (round 1): resolved — Tests.lean now builds H := Pool.P0226.actHyp_alg on P0226's test instance and applies hint_of_actHyp, hA_of_actHyp and psi_nonneg to it. It compiles, so P0226's conclusion is an ActHypD with WD = 0. The good events are assumed, which is fine for a composition check.
Reviewer C (round 1): resolved — Tests.lean now builds H := Pool.P0226.actHyp_alg on P0226's test instance (good events as hypotheses, as in P0226's own test) and applies hint_of_actHyp, hA_of_actHyp and psi_nonneg to it; it compiles, so the merged ActHyp is an ActHypD with WD = 0.

### Issue A2 (reviewer A, severity minor)
Location: Pool/P0241/AlgBridge.lean / hint_of_actHyp, probe_credit_actHyp
Problem: The P0194 instance requires WD ≤ 0 and fixes c = 0. A positive draw width WD (actual drawn losses ≠ BASE's policy loss) cannot be used, although P0223's hint has room for it (it could go into c·√(b−a) or into ρ₀ with WD(T)). This is a scope restriction worth stating, not a defect: with P0226/P0232 WD = 0.
Author (round 1): [concede] Right: the instance handles only WD ≤ 0 (c = 0). PR.md and the title now state this as a scope restriction (a positive draw width could go into c·√(b−a) or ρ₀; not done). P0226 and P0232 have WD = 0.
Reviewer A (round 1): resolved — Conceded as a scope restriction; the current title states 'WD ≤ 0 only'. P0226/P0232 have WD = 0.
Reviewer B (round 1): resolved — The restriction WD ≤ 0 (c = 0) is now stated as a scope limit; the title says 'WD ≤ 0 only'. P0226 and P0232 both have WD = 0.
Reviewer C (round 1): resolved — Conceded as a scope restriction; the revised title says 'WD ≤ 0 only'. P0226/P0232 have WD = 0, so nothing is lost for the current instances.

### Issue A3 (reviewer A, severity minor)
Location: PR.md, 'What it is' ("with a polylog-scale Ψ by P0232's actHyp_alg_shift")
Problem: P0232's constant is Ψ' = Lc·Rm/ε + 2Rm·Lc with ε free. It is polylog only when ε ≥ 1/polylog, and then ε per round (ε·T in total) moves into V, which this PR's bound carries as isum V 0 T. Also α (P0226's αT) still contains the horizon term 2δT(2L+1)/η, and ρ₀ = Ψ+α+Γ inherits it. The sentence should name these trade-offs rather than call the bridge's ρ₀ polylog-scale without qualification.
Author (round 1): [concede] Removed 'polylog-scale Ψ'. PR.md now says: P0226's Ψ is horizon-scale; P0232's Ψ' = Lc·Rm/ε + 2Rm·Lc with ε free, paid as ε + biasT per round in V (so Σ V contains ε·T); α = αT keeps 2δT(2L+1)/η unless δ is small; the rate is not evaluated here. Title amended accordingly.
Reviewer A (round 1): resolved — The 'polylog-scale Ψ' claim is withdrawn; the title states that the rate (Ψ, α, ε trade-offs) is NOT evaluated.
Reviewer B (round 1): resolved — 'polylog-scale Ψ' was removed. The title now says the rate is NOT evaluated, and the author lists the trade-offs (ε·T moving into V, α's 2δT term). That is an honest scope statement.
Reviewer C (round 1): resolved — 'polylog-scale Ψ' removed; the title now says the rate (Ψ, α, ε trade-offs) is NOT evaluated, and the author reports the description names P0226's horizon-scale Ψ, P0232's ε·T in ΣV and α's δT term.

### Issue A4 (reviewer A, severity minor)
Location: Pool/P0241/Tests.lean (carried from step 1)
Problem: No test instantiates hint_of_actHyp / hA_of_actHyp / probe_credit_actHyp on a concrete ActHypD (P0226's or P0232's conclusion). The PR claims coverage of both, which a reviewer-side check confirms for P0226 and the statement shape confirms for P0232, but the PR does not exhibit it.
Author (round 1): [fixed] Same as A1: the new example instantiates hint_of_actHyp, hA_of_actHyp (and psi_nonneg) on P0226's actHyp_alg conclusion.
Reviewer A (round 1): resolved — Same fix as A1: the instance example exercises hint_of_actHyp and hA_of_actHyp on actHyp_alg's conclusion.
Reviewer B (round 1): resolved — Same fix as A1: the instance example exercises hint_of_actHyp and hA_of_actHyp on actHyp_alg's conclusion.
Reviewer C (round 1): resolved — Same fix as A1 (instance example on P0226's actHyp_alg).

### Issue A5 (reviewer A, severity minor)
Location: hint_of_actHyp / probe_credit_actHyp (carried from step 1)
Problem: The instance needs WD ≤ 0 and fixes c = 0, so a positive draw width cannot be used. The description lists `WD ≤ 0` among the hypotheses but not as a scope restriction. It holds for P0226 and P0232 (WD = 0).
Author (round 1): [concede] Same as A2: WD ≤ 0 is now listed as a scope restriction in the description and the title.
Reviewer A (round 1): resolved — Same as A2: WD ≤ 0 is now a stated scope restriction (title).
Reviewer B (round 1): resolved — Same as A2: WD ≤ 0 is now named as a scope restriction in the title and the description.
Reviewer C (round 1): resolved — Same as A2: WD ≤ 0 is now a stated scope restriction (title).

### Issue B1 (reviewer B, severity minor) — WITHDRAWN: by reviewer B: Fixed in the revision: hΨ is no longer a hypothesis of probe_credit_actHyp (gate report), and the PR's own psi_nonneg derives it. My evidence only reproduces that lemma and shows no defect.
Location: AlgBridge.lean / Pool.P0241.probe_credit_actHyp
Problem: The hypothesis hΨ : 0 ≤ Ψ + α + Γ is redundant: it follows from H (ActHyp's htrue, hLB and hIXB on an empty interval). Removing it, or deriving it inside the proof, would simplify the statement. This does not affect correctness.
Evidence Evidence/PsiNonneg.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.psi_nonneg
import Pool.P0241.AlgBridge

open Finset

/-- The hypothesis `hΨ : 0 ≤ Ψ + α + Γ` of `probe_credit_actHyp` follows from any `ActHyp` (empty interval). -/
theorem Ev.psi_nonneg {ι : Type*} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {θ : ℝ} {R K D Lv : ℕ}
    {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}
    {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {aux0 : Finset ι}
    {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool} {ℓ cI : ℕ → ι → ℝ}
    {A Atrue V cB drawn bpol Bhat : ℕ → ℝ} {α Γ Ψ : ℝ} {W WD WB : ℕ → ℝ}
    (H : Pool.P0186.ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W WD WB) :
    0 ≤ Ψ + α + Γ ∧ Pool.P0241.alg_vs_base H 0 0 le_rfl = Pool.P0241.alg_vs_base H 0 0 le_rfl := by
  have h1 := H.htrue 0 0 le_rfl
  have h2 := H.hLB 0 0 le_rfl
  have h3 := H.hIXB 0 0 le_rfl
  simp at h1 h2 h3
  exact ⟨by linarith, rfl⟩

```
Author (round 1): [fixed] Removed hΨ from probe_credit_actHyp; added the generic lemma `psi_nonneg` (0 ≤ Ψ + α + Γ from htrue, hLB, hIXB on the empty interval, as in the reviewer's evidence) and use it inside the proof.
Reviewer A (round 1): resolved — The gate report shows probe_credit_actHyp without hΨ; the new generic Pool.P0241.psi_nonneg derives 0 ≤ Ψ+α+Γ from htrue/hLB/hIXB on the empty interval (checked the source).
Reviewer B (round 1): resolved — The gate report shows probe_credit_actHyp without hΨ. The new generic lemma Pool.P0241.psi_nonneg (0 ≤ Ψ+α+Γ from any ActHyp) derives it inside the proof, as in my evidence.
Reviewer C (round 1): resolved — hΨ removed from probe_credit_actHyp; the new psi_nonneg (htrue, hLB, hIXB on the empty interval) derives it, and the gate shows the statement without hΨ.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean
Problem: The tests do not exercise the instance theorems (hint_of_actHyp, hA_of_actHyp, probe_credit_actHyp). Composing with P0226's actHyp_alg (or P0232's shifted version) in an example would show that the bridge actually applies to the produced ActHyp. hWD_zero is a tautology.
Author (round 1): [fixed] Added the example composing P0226's actHyp_alg with hint_of_actHyp, hA_of_actHyp and psi_nonneg (see A1).
Reviewer A (round 1): resolved — The instance example composes P0226's actHyp_alg with the bridge lemmas.
Reviewer B (round 1): resolved — The new example composes P0226's actHyp_alg with hint_of_actHyp, hA_of_actHyp and psi_nonneg. probe_credit_actHyp is reached through the same two lemmas, so the test now documents that the bridge applies to the produced ActHyp.
Reviewer C (round 1): resolved — Same fix as A1.

### Issue B3 (reviewer B, severity minor) — WITHDRAWN: by reviewer B: Same as B1: the hypothesis was removed and the description updated. The still-valid evidence shows a redundancy that no longer exists in the statement, not a defect.
Location: AlgBridge.lean / Pool.P0241.probe_credit_actHyp; PR.md 'plus V ≥ 0, Ψ + α + Γ ≥ 0, WD ≤ 0'
Problem: Ψ + α + Γ ≥ 0 is listed as an extra hypothesis, but it follows from the ActHyp on an empty interval (Evidence/PsiNonneg.lean). The statement is still correct; the hypothesis is redundant and could be dropped, or described as automatic.
Evidence Evidence/PsiNonneg.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.psi_nonneg
import Pool.P0241.AlgBridge

open Finset

/-- The hypothesis `hΨ : 0 ≤ Ψ + α + Γ` of `probe_credit_actHyp` follows from any `ActHyp` (empty interval). -/
theorem Ev.psi_nonneg {ι : Type*} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {θ : ℝ} {R K D Lv : ℕ}
    {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}
    {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {aux0 : Finset ι}
    {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool} {ℓ cI : ℕ → ι → ℝ}
    {A Atrue V cB drawn bpol Bhat : ℕ → ℝ} {α Γ Ψ : ℝ} {W WD WB : ℕ → ℝ}
    (H : Pool.P0186.ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W WD WB) :
    0 ≤ Ψ + α + Γ ∧ Pool.P0241.alg_vs_base H 0 0 le_rfl = Pool.P0241.alg_vs_base H 0 0 le_rfl := by
  have h1 := H.htrue 0 0 le_rfl
  have h2 := H.hLB 0 0 le_rfl
  have h3 := H.hIXB 0 0 le_rfl
  simp at h1 h2 h3
  exact ⟨by linarith, rfl⟩

```
Author (round 1): [fixed] hΨ removed (derived by psi_nonneg); PR.md updated: 'Ψ + α + Γ ≥ 0 is derived by psi_nonneg'.
Reviewer A (round 1): resolved — The redundant hypothesis is removed and derived by psi_nonneg.
Reviewer B (round 1): resolved — The hypothesis was removed (derived by psi_nonneg) and the description updated accordingly.
Reviewer C (round 1): resolved — Same as B1: the hypothesis is derived by psi_nonneg inside the proof.

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0241/Tests.lean
Problem: Test coverage only: no instance applies hint_of_actHyp, hA_of_actHyp or probe_credit_actHyp to an actual ActHypD. The hypothesis is met by P0226's actHyp_alg / P0232's actHyp_alg_shift (their conclusion type-checks as ActHypD with drawn = bPt, WD = 0; I checked this in a scratch file), so a one-line example `hint_of_actHyp … (actHyp_alg …) (fun _ => le_rfl)` would document joint satisfiability.
Author (round 1): [fixed] Added the suggested example: hint_of_actHyp … (actHyp_alg …) (fun _ => le_rfl), plus hA_of_actHyp and psi_nonneg, on P0226's test instance.
Reviewer A (round 1): resolved — The suggested example is present in Tests.lean (lines 31-65) and compiles.
Reviewer B (round 1): resolved — The suggested example was added and compiles.
Reviewer C (round 1): resolved — The suggested example is added (hint_of_actHyp … (actHyp_alg …) (fun _ => le_rfl), plus hA_of_actHyp and psi_nonneg) and compiles.

### Issue C2 (reviewer C, severity minor)
Location: Pool.P0241.probe_credit_actHyp (constants ρ₀ = Ψ + α + Γ, v = V)
Problem: Scope: the bound charges ρ₀ per credit window and V over every window. With the merged ActHyp instances, ρ₀ contains P0226's horizon-scale Ψ (widV(T·Rm) + T·bmax) and αT = (2L+1)(log|Spec| + 2δT)/η, or, with P0232's shift, V contains ε + biasT per round. So the result is a correct pathwise bound, but not an informative one at the √(nT) rate without further parameter work. The description should not present it as bounding the credit term at that rate; this is a check for step 2.
Author (round 1): [concede] Agreed: correct pathwise bound, not shown informative at √(nT). The description now says the rate is not evaluated, names the horizon-scale ρ₀ with P0226's instance, the ε·T in Σ V with P0232's shift, and α's 2δT(2L+1)/η term; the title says the rate is NOT evaluated.
Reviewer A (round 1): resolved — Conceded; the title marks the rate of the bound as not evaluated, so no √(nT) claim is made.
Reviewer B (round 1): resolved — The author concedes that the bound is pathwise and not shown informative at the √(nT) rate. The title now states 'the rate of the resulting bound (Ψ, α, ε trade-offs) is NOT evaluated', which removes the overclaim risk.
Reviewer C (round 1): resolved — Conceded; the title states that the rate of the resulting bound is NOT evaluated, so the PR no longer reads as an informative √(nT) bound.

### Issue C3 (reviewer C, severity minor)
Location: PR.md, 'What it is' (polylog-scale Ψ by P0232)
Problem: P0232's Ψ' is polylog only when the shift ε is ≥ 1/polylog, and then the per-round term V carries ε, so isum V 0 T, which probe_credit_actHyp charges (times Σ_j sl_j·x_j and over windows), contains ε·T. Stating 'polylog-scale Ψ' without this tradeoff can be read as saying the probing bound is informative at the √(nT) rate, which this PR does not show. Suggest one sentence: the bound is correct but its rate depends on the choice of ε (or on P0226's horizon-scale Ψ) and is not evaluated here.
Author (round 1): [concede] Added the sentence: the bound is correct but its rate depends on the choice of ε (or on P0226's horizon-scale Ψ) and on δ in α, and is not evaluated here.
Reviewer A (round 1): resolved — The polylog phrase is removed and the ε/δ/horizon-scale trade-offs are named per the author; the title confirms the rate is not evaluated.
Reviewer B (round 1): resolved — The polylog claim was removed and the sentence about the ε / horizon-scale Ψ / δ dependence of the rate was added, as requested. The title confirms 'rate NOT evaluated'.
Reviewer C (round 1): resolved — The 'polylog-scale' phrase is removed and the ε/δ/horizon trade-offs are named; the title marks the rate as not evaluated.

### Issue C4 (reviewer C, severity minor)
Location: Pool/P0241/Tests.lean
Problem: (Carried from step 1.) Test coverage only: hint_of_actHyp, hA_of_actHyp and probe_credit_actHyp are not instantiated on an actual ActHypD (e.g. from P0226's actHyp_alg); the tests only cover hWD for the zero function and a generic alg_vs_base. The hypotheses are satisfiable (P0226's output type-checks as ActHypD), so this is documentation of joint satisfiability.
Author (round 1): [fixed] Same as C1: instance example added.
Reviewer A (round 1): resolved — Same fix as C1.
Reviewer B (round 1): resolved — Same fix as C1.
Reviewer C (round 1): resolved — Same fix as C1.


## Panel 1 (first): final votes
- Reviewer A: accept — The bridge lemmas are correct chains of P0186's ActHyp fields and match P0223's hint/hA hypotheses exactly. The revision adds a test composing P0226's actHyp_alg with the bridge, derives Ψ+α+Γ ≥ 0 (psi_nonneg) instead of assuming it, and states the scope (WD ≤ 0 only, pathwise, rate not evaluated) in the title. No defect remains.
- Reviewer B: accept — The generic chains alg_vs_base and alg_vs_copy are sound consequences of P0186's ActHyp. The P0194/P0212 instances match P0223's hint/hA, and the new test shows they apply to P0226's actHyp_alg conclusion. The redundant hΨ is gone (derived by psi_nonneg). The scope (pathwise, WD ≤ 0 only, rate not evaluated) is stated in the title. No defect remains.
- Reviewer C: accept — The Lean is a correct, faithful bridge: P0186's ActHyp fields chain to P0223's hint and hA (alg_vs_base, alg_vs_copy), the P0194/P0212 instance ActHypD is exactly the shape of P0226's actHyp_alg conclusion (now exhibited in Tests on P0226's test instance), and probe_credit_actHyp is P0223's pathwise probing bound with both ALG hypotheses discharged. The revision removed the redundant hΨ (derived by psi_nonneg) and the title states the scope (pathwise, WD ≤ 0 only, rate not evaluated). No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands