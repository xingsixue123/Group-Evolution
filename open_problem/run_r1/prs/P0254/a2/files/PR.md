type: lemma
title: The expectation step for ALG's term (P0234's algTerm = P0217's algT integrand, the C9 "last step"): algTerm = wE·E_T[Σ_{u<T}(aPol − ℓ_u(i))] (one expectation over T round coins), and if on an event G the excess is ≤ R + Σ V then algTerm ≤ wE·(E[[G]R] + E[[G]ΣV] + T·P(¬G)); for P0225's withAlgG with V = P0243's budget vOK and G ⊆ "every thread fits": algTerm ≤ wE·(E[[G]R] + T·Cb(Σ_j sl_j) + T·P(¬G)); bridge from P0242's per-run walk bound (aPt − gT − ((η/2)VR + slT)) to this form
tags: assembly, learner, walk, upper-bound
depends: P0234, P0228, P0243, P0242, P0226, P0202

**Limitations first.**
- Fixed sampling/filter bits, P0194's round coins (prefixes of length `T`).
- `E_T[[G]·R]` and `P(¬G)` stay as terms.
  - For P0242's walk, `R` is the walk's right-hand side `T·a₀ + Σ_j Bt_{j−1}·nBad_{j−1}·a_j + nBad_{D−1}·c`. Its
    expectation over the arrays is P0197/P0207's (`NE·a₀ + M·Kb`); combining the two averages is not done here.
  - `G` would be the conjunction of P0242's good events. P0203/P0216/P0231/P0240 bound their failure probabilities,
    and P0252 (in review) bounds the fit events.
  - The union bound and the forced-run events are not done here.
- The budget bound needs `G` to imply that every thread fits (P0243's `budget_sum`).

**Why.** P0217 reduces the machine's regret to, among others, `algT = Σ_{u<T} E_{coins<u}[wE·(aPol_u − ℓ_u(i))]`.
P0245 transfers it from the finite twin to the self-rounding ALG `withAlgG … ρ⋆`. P0186/P0242's walk bounds ALG's
excess PATHWISE on good events, with a per-round term `V = (η/2)·VR + slT`. The step from that to `algT` was missing:
- write `algT` as one expectation over `T` coins;
- split on the good event (ALG's excess is `≤ T` anywhere);
- pay `E[[G]·Σ V]` by P0243's budget bound, which gives `T·Cb`.

This is the ALG-term counterpart of P0228's `slot_expect_of`.

**Proved.**
`Pool/P0254/AlgE.lean` (any `P : ParD`):
- **`algTerm_eq`**: `algTerm = wE·Σ_{ω : Fin T → RC} pw ω·Σ_{u<T}(aPol(extR ω) u − ℓ_u(i))`, by P0228's `marg` and
  `aPol_congr`.
- **`algTerm_le`**: if `G ω` implies `Σ_{u<T}(aPol − ℓ_u(i)) ≤ R ω + Σ_{u<T} V ω u`, then
  `algTerm ≤ wE·(E_T[[G]·R] + E_T[[G]·Σ_{u<T} V] + T·P(¬G))`.

`Pool/P0254/AlgPG.lean` (P0225's `withAlgG … ρG`):
- **`walk_to_vOK`**: from P0242's form `Σ_{u<T}(aPt − gT − ((η/2)·VR + slT)) ≤ RHS` to
  `Σ_{u<T}(aPol − ℓ_u(i)) ≤ RHS + Σ_{u<T} vOK`. Before `T`, `aPt = aPol`, `gT = ℓ(i)`, and
  `(η/2)·VR + slT = vOK` (P0243).
- **`algTerm_alg_le`**: for `G` implying fits, `T ≤ 2^L`, and P0243's parameter conditions:
  `algTerm ≤ wE·(E_T[[G]·R] + T·Cb(Σ_j sl_j) + T·P(¬G))`.
- **Which `κ`.** In `walk_to_vOK` and `algTerm_alg_le`, `κ` is P0240's `htrue` trade-off parameter (inside `slT`,
  `vOK` and `Cb`). It is NOT the absorption multiplier `(Σ_j sl_j)(Σ_j x_j)` that P0234/P0228 also call `κ`, which
  multiplies `algTerm` via `(1 − κ/wE)` in P0234's `absorb_le`. The two are unrelated.

**Tests (`Pool/P0254/Tests.lean`).** All three are instantiation (joint-satisfiability) checks only.
- `algTerm_alg_le` on `par` with the `ρ⋆` ALG (`T = 2`), `G` = fits, and the trivial `R = T`. With `R = T` the
  conclusion is no better than the trivial `algTerm ≤ wE·T` plus the budget. An informative `R` needs P0242's walk
  right-hand side, whose horizon-scale `αT` is inherited.
- Chaining test: `walk_to_vOK` produces the pathwise hypothesis of `algTerm_alg_le` from a bound in P0242's walk form
  (trivial `RHS = T`). The event is not sure: `G` = fits ∧ (round 0's coin is `rc0`).
- `algTerm_le` with the sure event and `R` equal to the excess itself.

No test computes a positive `P(¬G)` numerically. The statements hold for every event `G`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
