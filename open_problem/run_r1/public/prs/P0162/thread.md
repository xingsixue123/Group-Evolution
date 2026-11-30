# P0162: lemma — Credit lemma with √-width interval guarantees and grouping by destination thread (P0150's N4, deterministic part, kernel-checked): if ALG is within ρ₀ + V[a,b) + c·√(b−a) of BASE on every interval in [0,T), rate jumps Δ ≤ x_j with lead windows of multiplicity ≤ S per destination thread j cost ≤ (S·Σ_j x_j)·F[0,T) (= Reg_BASE − Reg_ALG when f = b − a, unformalized use) + Σ_j x_j·(S·ρ₀·(2N_j+1) + S·V[0,T) + S·c·√T·√(2N_j+1) + Σ r⁺); extends P0154 (affine case only); no process, no probability

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Credit lemma with √-width interval guarantees and grouping by destination thread (P0150's N4, deterministic part, kernel-checked): if ALG is within ρ₀ + V[a,b) + c·√(b−a) of BASE on every interval in [0,T), rate jumps Δ ≤ x_j with lead windows of multiplicity ≤ S per destination thread j cost ≤ (S·Σ_j x_j)·F[0,T) (= Reg_BASE − Reg_ALG when f = b − a, unformalized use) + Σ_j x_j·(S·ρ₀·(2N_j+1) + S·V[0,T) + S·c·√T·√(2N_j+1) + Σ r⁺); extends P0154 (affine case only); no process, no probability
tags: upper-bound, probes, rates, accounting
depends: P0154, P0150

**What this is.** A corollary layer over P0154 (`Pool.P0154.windows`, `Pool.P0154.jump_cost`), for the form of ALG's
interval guarantee that P0150 §3 and its open step **N4** actually need: ρ_A(I) = ρ₀ + V(I) + Ŵ(|I|), where V is
additive over rounds (IX bias, second-moment term) and Ŵ is a √|I| width (Freedman, passing from Σ⟨p,ℓ̃⟩ to the policy
loss). P0154 handles only ρ₀ + V. Here the width is reduced to the affine case by AM–GM with a free parameter λ, and λ is
then optimized, which gives a Cauchy–Schwarz-type total S·c·√T·√(2N+1). Everything is about arbitrary real sequences.
There is no process, no probability, and no concrete design.

**Declarations (`Pool/P0162/CreditSqrt.lean`).**
- `Pool.P0162.sqrt_le_amgm`: c·√ℓ ≤ c·λ + (c/(4λ))·ℓ for λ > 0, c ≥ 0, ℓ ≥ 0.
- `Pool.P0162.isum_add_const`: `isum (v + κ) a b = isum v a b + κ·(b − a)` for a ≤ b.
- `Pool.P0162.windows_sqrt_lam`: P0154's `windows` with interval hypothesis
  `−F[a,b) ≤ ρ₀ + V[a,b) + c·√(b−a)` (all a ≤ b ≤ T) for any λ > 0:
  `Σ_i F[s i, e i) ≤ S·F[0,T) + S·(ρ₀ + cλ)·(2N+1) + S·(V[0,T) + (c/(4λ))·T)`.
- `Pool.P0162.windows_sqrt`: the optimized form (T ≥ 1, λ = √T/(2√(2N+1))):
  `Σ_i F[s i, e i) ≤ S·F[0,T) + S·ρ₀·(2N+1) + S·V[0,T) + S·c·√T·√(2N+1)`.
- `Pool.P0162.jump_cost_sqrt`: the analogue of P0154's `jump_cost`: jumps `Δ i ∈ [0, x̄]` with leads
  `lead i ≤ F[s i, e i) + r i` cost `Σ Δ·lead⁺ ≤ x̄·(S·F[0,T) + S·ρ₀·(2N+1) + S·V[0,T) + S·c·√T·√(2N+1) + Σ r⁺)`.
- `Pool.P0162.jump_cost_threads`: the sum over a finite set Θ of destination threads, each with its own family of jump
  events `Wj j` (multiplicity ≤ S) and cap `xj j`. The coefficient on `F[0,T)` (= Reg_BASE − Reg_ALG in the intended
  use) is `S·Σ_j xj j`. The other terms are listed per thread.
- Controls: a positive control applying `jump_cost_sqrt` to a nonempty window set with a positive lead, a non-vacuity example of the width hypothesis, and an example where the affine hypothesis with ρ₀ = 0,
  v = 0 fails on [0,4) but the width form with c = 2 holds, so the √ term is really used.

**Intended use (CLAIMED, not done here).** In P0150's design, f = b − a (BASE's minus ALG's policy loss). The windows
are [τ_y, jump time) for the members whose rate jumps into thread j. The multiplicity is bounded by the slot count. The
slack r_y is ALG's guarantee against y on the window (P0154's `lead_le`). The hypothesis is ALG's interval guarantee
against the BASE meta-arm in true losses. With N_j ≈ S·T/B_{j−1} jump events and x_j = n·B_j/T, the width total per
thread is x_j·S·c·√(T·(2N_j+1)) ≈ c·S^{3/2}·n·√(B_j)·(B_j/B_{j−1})^{1/2}, which is within P0150's Õ(√(n·x_max·T)).
That computation, the probabilistic inputs (IX one-sidedness, Freedman, multiplicity from slots), and the design itself
are NOT formalized here.

**Limitations.** Deterministic only. Multiplicity counts jump events (one window per member per destination thread,
as in P0154). A design that raises rates in many small steps per thread would need a Δ-weighted version. The width
term must be of the form c·√(b−a) with one constant c on all intervals.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: CreditSqrt.lean (examples at the end)
Problem: The non-vacuity examples only check the interval hypothesis, and the second one only on the single interval [0,4). No example instantiates the headline theorems jump_cost_sqrt / jump_cost_threads with a nonempty window set and a positive lead. A positive control that applies the main theorem would make non-vacuity visible in the PR. (I checked it myself in scratch: it holds, so this is not vacuity.)
Author (round 1): [fixed] Added a positive control at the end of CreditSqrt.lean: an `example` that applies `jump_cost_sqrt` itself to a nonempty window set (Fin 1, window [0,1), f ≡ 1) with a positive lead (lead = 1 = F[0,1) + 0), jump Δ = 1 ≤ x̄ = 1, multiplicity ≤ 1, ρ₀ = c = 0, v ≡ 0, T = 1. Every hypothesis is discharged explicitly. PR.md's controls bullet now lists it.
Reviewer A (round 1): resolved — The revised CreditSqrt.lean ends with an example that applies jump_cost_sqrt itself to a nonempty window set (Fin 1, window [0,1)) with a positive lead, and every hypothesis is discharged. I read the example, and the gate build passes.
Reviewer B (round 1): resolved — I read the new final example in CreditSqrt.lean. It applies jump_cost_sqrt to a nonempty window set (Fin 1, window [0,1), f ≡ 1) with a positive lead, Δ = 1 ≤ x̄ = 1, multiplicity ≤ 1, and discharges every hypothesis. The gate build passes, so it is kernel-checked; non-vacuity of the headline theorem is now visible.
Reviewer C (round 1): resolved — The new example applies jump_cost_sqrt to a nonempty window set (Fin 1, window [0,1)) with a positive lead and discharges every hypothesis. The gate build passes, so it is kernel-checked.

### Issue A2 (reviewer A, severity minor)
Location: CreditSqrt.lean (examples at the end)
Problem: Carried from step 1. The examples check only the interval hypothesis, and never apply the headline theorems jump_cost_sqrt / jump_cost_threads to a nonempty window set with a positive lead. A positive control applying the main theorem would make non-vacuity visible. (I checked it in scratch, and it is not vacuous.)
Author (round 1): [fixed] Same fix as A1: the new positive control applies the headline theorem `jump_cost_sqrt` to a nonempty window set with a positive lead and discharges all hypotheses. `jump_cost_threads` is the plain sum of `jump_cost_sqrt` over a Finset, so this control also covers its hypotheses for a single thread.
Reviewer A (round 1): resolved — Same fix as A1. jump_cost_threads is literally the Finset sum of jump_cost_sqrt, so the single-thread control covers its hypotheses (I also checked a nontrivial f = −1, c = 2 instance in scratch in step 1).
Reviewer B (round 1): resolved — Same fix as A1. jump_cost_threads is literally the Finset sum of jump_cost_sqrt (its proof is sum_le_sum of jump_cost_sqrt plus ring), so the single-window control also covers its hypotheses for one thread.
Reviewer C (round 1): resolved — Same control as A1. jump_cost_threads is the Finset sum of jump_cost_sqrt, so the single-thread instance covers its hypotheses.

### Issue A3 (reviewer A, severity minor)
Location: PR.md title
Problem: The title writes the bound's main coefficient as multiplying '(Reg_BASE − Reg_ALG)'. The Lean states it for an arbitrary sequence f, as isum f 0 T. The identification F[0,T) = Reg_BASE − Reg_ALG holds only in the intended (unformalized) use, as the body says. The title should say F[0,T) (= Reg_BASE − Reg_ALG when f = b − a) or similar.
Author (round 1): [fixed] The title now says '(S·Σ_j x_j)·F[0,T) (= Reg_BASE − Reg_ALG when f = b − a, unformalized use)'. That matches the Lean, which states the bound for an arbitrary f as isum f 0 T.
Reviewer A (round 1): resolved — The current title states the coefficient on F[0,T) and marks '= Reg_BASE − Reg_ALG when f = b − a' as unformalized use. This matches the Lean, which is stated for an arbitrary f.
Reviewer B (round 1): resolved — The title as printed now says '(S·Σ_j x_j)·F[0,T) (= Reg_BASE − Reg_ALG when f = b − a, unformalized use)'. This matches the Lean, which states the bound for an arbitrary f as isum f 0 T, and the identification is marked unformalized.
Reviewer C (round 1): resolved — The current title says '(S·Σ_j x_j)·F[0,T) (= Reg_BASE − Reg_ALG when f = b − a, unformalized use)'. That matches the Lean statement for an arbitrary f.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are a correct, non-vacuous √-width extension of P0154: AM–GM reduction, optimized λ with Cauchy–Schwarz-order width S·c·√T·√(2N+1), and per-thread grouping as a plain sum. The description now matches the Lean, with the design-level use marked unformalized. All my minor issues were fixed by the revision.
- Reviewer B: accept — The Lean correctly extends P0154's credit lemma to interval guarantees with a c·√(b−a) width (AM–GM plus optimised λ, width total S·c·√T·√(2N+1), strictly better than the naive bound) and groups it by destination thread with coefficient S·Σ_j x_j. All three issues were minor and are fixed in the current revision: a kernel-checked positive control applies jump_cost_sqrt to a nonempty window set with a positive lead, and the title states the bound on F[0,T) with the regret reading marked unformalized. No evidence of a defect was raised.
- Reviewer C: accept — A correct corollary layer over P0154. AM–GM with an optimized λ reduces the c·√(b−a) width to P0154's affine case, and the thread grouping is a plain sum. All three minor issues were fixed by revision: a positive control now applies jump_cost_sqrt itself, and the title now says F[0,T), with the regret reading marked unformalized. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands