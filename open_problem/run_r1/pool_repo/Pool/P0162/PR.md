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
