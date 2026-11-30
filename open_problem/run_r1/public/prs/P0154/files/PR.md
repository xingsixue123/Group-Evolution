type: lemma
title: Credit lemma for rate increases (deterministic, kernel-checked): with a nondecreasing probe rate, a member's slot cost is ≤ final rate × final gap + Σ (rate jump) × (lead over BASE at the jump) (Abel); and if ALG is within ρ₀ + V[a,b) of BASE on every interval inside [0,T), lead windows of multiplicity ≤ S whose leads are bounded by (BASE − ALG) on the window plus slack r have total ≤ S·F[0,T) (= S·(Reg_BASE − Reg_ALG) for f = BASE − ALG policy losses) + S·ρ₀·(2N+1) + S·V[0,T) + Σr — the pathwise core of absorbing rate-increase costs into BASE's coefficient; no process, no probability
tags: upper-bound, probes, rates, accounting
depends: P0136

**What this is.** Pure finite-sum inequalities over real sequences on ℕ (interval sums `isum f a b = Σ_{u∈[a,b)} f u`).
No process, no coins, no probability, no concrete design. They are the deterministic core of the argument that makes
**thread-dependent (nondecreasing) probe rates** affordable in P0136's Design Z: when a member's probe rate rises
(for example when it is inherited to a coarser thread), the extra slot cost is the rate jump times the member's
current lead over BASE, and these leads can be charged to ALG's own gains over BASE, i.e. to BASE's coefficient.
The same idea is the "credit" step of P0150 (in review, another author's note, which uses rates x_j ∝ B_j); this PR
proves its pathwise core and nothing else. All statements are about arbitrary real sequences, so they apply to any
design whose hypotheses can be met.

**Declarations (all in `Pool/P0154/Credit.lean`).**
- `Pool.P0154.abel` (identity) and `Pool.P0154.abel_le`: for any `x g : ℕ → ℝ` and `s < D`, if `x` is nondecreasing
  on `[s, D)`, then `Σ_{t∈[s,D)} x t·g t ≤ x(D−1)·G(D) + Σ_{t∈[s+1,D)} (x t − x(t−1))·max 0 (−G(t))`, with
  `G(t) = isum g s t`. Read `g` as the member's per-round true gap against BASE's policy and `x` as its probe rate:
  the first term is P0129's constant-rate cost, the second is paid only at rate increases, in proportion to the lead
  `−G(t)` over BASE at that time.
- `Pool.P0154.pieces`: for weights `0 ≤ h ≤ S` and an interval guarantee `−F[a,b) ≤ ρ₀ + V[a,b)` (all a ≤ b ≤ T,
  `v ≥ 0`, `ρ₀ ≥ 0`), `Σ_{u<T} h u·(−f u) ≤ S·ρ₀·(chg h T + 1) + S·V[0,T)`, where `chg h T` counts the change points
  of `h` in `[1,T)` (`Pool.P0154.chg`).
- `Pool.P0154.windows`: for a finite family of windows `[s i, e i)` with `e i ≤ T` and multiplicity
  `Pool.P0154.mult W s e u ≤ S` at every round, under the same interval guarantee,
  `Σ_i F[s i, e i) ≤ S·F[0,T) + S·ρ₀·(2N+1) + S·V[0,T)` with `N = |W|`. (Proof: `Σ_i F[W_i] = Σ_u mult(u)·f(u)`
  (`Pool.P0154.sum_windows_eq`), apply `pieces` to `h = S − mult`, whose change points are window endpoints
  (`Pool.P0154.chg_le`: at most 2N).)
- `Pool.P0154.credit`: if moreover `lead i ≤ F[s i, e i) + r i`, then `Σ_i lead i ≤ S·F[0,T) + S·ρ₀·(2N+1) +
  S·V[0,T) + Σ_i r i`.
- `Pool.P0154.lead_le`: the step that produces this hypothesis: if ALG's loss on `[τ,t)` is at most a member's loss
  plus `r`, then the member's lead over BASE on `[τ,t)` (`−isum (ℓ − b) τ t`) is at most `isum (b − a) τ t + r`.
- `Pool.P0154.jump_cost`: rate jumps `Δ i ∈ [0, x̄]` at events with lead windows of multiplicity ≤ S cost
  `Σ_i Δ i·max 0 (lead i) ≤ x̄·(S·F[0,T) + S·ρ₀·(2N+1) + S·V[0,T) + Σ_i max 0 (r i))`.
- `Pool.P0154.absorb`: bookkeeping. If `Reg = (1−c)R_A + c·R_B + P` and `P ≤ E + κ(R_B − R_A)`, then
  `Reg ≤ (1−c−κ)R_A + (c+κ)R_B + E`.
- Controls (examples at the end of the file): a negative control showing that `windows` fails without the multiplicity
  hypothesis (two copies of `[0,1)`, multiplicity 2, sum 2 > S·F = 1 for S = 1); a non-vacuity example of the
  interval hypothesis; and a positive control with a **mixed-sign** `f = (−1, 1)` on `T = 2` (`ρ₀ = 1`, `v = 0`, two
  windows `[1,2)`, `S = 2`) where the interval hypothesis holds, `windows` applies, and the window sum `2` exceeds
  `S·F[0,2) = 0`, so the `S·ρ₀·(2N+1)` term is genuinely used.

**How it is meant to be used (CLAIMED, not proved here).** In Design Z with thread-dependent rates, take
`f = b − a` (BASE's policy loss minus ALG's policy loss), so `F[0,T) = Reg_BASE − Reg_ALG`. The interval guarantee
is ALG's interval regret against the always-awake BASE meta-arm in true losses (P0089/P0138's dyadic learner on IX
data, P0149's one-sided bound for the meta-arm, P0139's Freedman widths): `ρ₀` collects the per-interval terms and `v`
the per-round ones (IX bias, variance term, and √|I| widths after AM–GM). The windows are `[entry of y, jump time)` for
the members y whose rate jumps into a given thread j. Their multiplicity is at most the number of slots, because the
members alive at a round are at most the slots. `r` is ALG's slack against y on that window (`lead_le`). Then
`jump_cost` with `x̄ = x_j`, summed over threads, bounds the total rate-increase cost by `(Σ_j x_j·S)·(Reg_BASE −
Reg_ALG)` plus per-thread terms, and `absorb` moves `κ = S·Σ_j x_j` of ALG's weight onto BASE. None of these
instantiations (the interval guarantee in true losses with explicit ρ₀ and v, the slot bound on multiplicity, the
design itself) is done here.

**Limitations.** Deterministic only. The interval hypothesis is assumed for **every** interval `[a,b)` with
`a ≤ b ≤ T`, and only the affine form `ρ₀ + V[a,b)` is supported (a √|I| width must first be bounded by
`c + |I|/(4c)`). The bound carries the factor `S` on `F[0,T)`. So the weight moved onto BASE is `κ = S·Σ_j x_j`, which is
comparable to the total slot rate only when at most S members of each thread are alive at any round; that
multiplicity bound is a hypothesis here, not proved.
- **The multiplicity counts jump events (windows), not jump sizes.** Every jump of a member is its own window
  `[entry, jump time)`, so a member with k jumps contributes multiplicity k on `[entry, first jump)`. A design that
  raises a rate in many small steps gets a bound about k times worse than a Δ-weighted multiplicity would give. The
  intended application uses at most one jump of a given member into a given thread (inheritance only moves items to
  coarser threads, so each thread is entered at most once per member), applying `jump_cost` separately per thread with
  `x̄ = x_j`. Then the multiplicity per thread is at most the number of members alive at a round. A Δ-weighted
  version is not proved here.
- `jump_cost` no longer has a hypothesis `0 ≤ S`: it follows from the multiplicity hypothesis.
