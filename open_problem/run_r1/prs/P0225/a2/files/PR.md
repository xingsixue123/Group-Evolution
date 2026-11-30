type: lemma
title: P0212's ALG with a perturbation that reads the round's draw and loss bit (needed for a polylog-memory finite-state twin): withAlgG, P0212's run lemmas and learner inequality for it (P0212 is the special case, by rfl), and the concrete self-rounding rule ρ⋆ (−ε < ρ⋆ ≤ 0; the normaliser factor A/A′ computed from ρ⋆'s own arguments — the learner's current weights, awake set and the round's written data — times e^{ρ⋆} is exactly e^{ε·⌊log(A/A′)/ε⌋₊}; the identification of these arguments with the run's P0089 weights at learner time k is by definition and not stated as a lemma); still infinite-state, no machine
tags: learner, design-z, hedge, finite-state, upper-bound
depends: P0212, P0089, P0019, P0194, P0179, P0138

**Why.** P0201's machine needs a FINITE ALG state. P0212 says that a finite-state twin of its ALG (integer grid
losses, floor-rounded normaliser, P0102-style) has the perturbation that P0212's rule `ρr` provides. That is not
possible as stated. P0212's update writes `ρ k := ρr σ V`, where `σ` is the state BEFORE the round, so `ρr` cannot see
the round's draw `ch` and loss bit `bit`, hence not the round's IX data `c k`. P0089's weights at learner time `k+1`
multiply every awake specialist by `(A_k/A′_k)·e^{ρ_k}`, and `A′_k` depends on `c k`. For this common factor to lie on
a grid (so a twin can store an integer index instead of a real), `ρ_k` must depend on `c k`. With a `c k`-blind `ρ`,
the cumulative log-normaliser is an arbitrary real built from the whole history (CLAIMED, not formalized: the only
exact finite representation is the reachable set, which has about `T·|ι|` bits). This PR generalizes the rule to
`ρG σ V ch bit` and supplies the rule a twin needs.

**Limitations first.**
- Still the infinite-state `AState` of P0212. No finite twin, no machine, no correspondence with a finite state here.
  That is the next step: integer data since wake, as in P0102, with `η·c = (η/G)·(G·c)` and `G·c ∈ ℕ`.
- Pathwise and deterministic, like P0212. No probability, no IX concentration. The intended parameters
  (`wE = P.wE`, `G ≥ 1`, `N`) are not enforced, as in P0212.
- `learner_hyp` is P0212's statement (the FORM of P0186's `hL`/`hLB`, presence = membership in the active set at
  exploitation rounds, `s' ≤ T ≤ 2^L`). The `PresAct` bridge and the `ActHyp` instantiation are not done here either.
- The Lean of `Alg.lean` (run lemmas) and `Learner.lean` is P0212's proofs with `withAlg` replaced by `withAlgG`. This
  is a generalization, not a parallel API: `withAlg_eq` shows that P0212's ALG is `withAlgG` with the draw-blind rule
  `fun σ V _ _ => ρr σ V`, definitionally.

**Definitions.**
- `Pool.P0225.updAG` (P0212's `updA` with `ρ k := ρG σ V ch bit`) and `Pool.P0225.withAlgG P η L N G γ wE ρG : ParD n ι`.
- `Pool.P0225.kE`, `gE`, `SF`, `prF`, `Ap`, `Vp`, `cuR`, `AR`, `VR`: P0212's objects for `withAlgG`.
- `Pool.P0225.logFac w a η c' = log(awakeMass w a / expMass w a η c')` (log of the round's normaliser factor) and
  `Pool.P0225.selfRho ε w a η c' = ε·⌊logFac/ε⌋₊ − logFac`.
- `Pool.P0225.awS`, `ccS` (the learner's data with the round's IX estimates written at the current learner time),
  `wS` (P0089's `pw` at the current learner time), and the concrete rule
  **`Pool.P0225.ρStar η L N G γ wE ε σ V ch bit = selfRho ε (wS …) (awS … σ.k) η (ccS … σ.k)`**.

**Proved.**
- `Pool.P0225.updA_eq`, **`Pool.P0225.withAlg_eq`**: P0212's update and ALG are the special case (`rfl`).
- Run lemmas for `withAlgG`: `kE_succ`, `sA_k`, `sA_frozen`, `sA_c_nonneg` (no hypothesis needed), `sA_ρ_bound`
  (from `∀ σ V ch bit, |ρG σ V ch bit| ≤ δ`), `sA_written` (the written perturbation is `ρG` at the round's state,
  active set, draw `algCh` and loss bit).
- **`Pool.P0225.learner_hyp`**: P0212's learner inequality for `withAlgG`. For every expert `f` present at every
  exploitation round of `[s, s')`, `s' ≤ T ≤ 2^L`:
  `Σ_{[s,s')} AR ≤ Σ_{[s,s')} cuR f + (2L+1)(log|Spec| + 2δ·k_T)/η + (η/2)·Σ_{[s,s')} VR`.
  Also `pprob_round`, `cuR_eq`, `AR_eq`, `VR_eq`, `sum_spec_marg`, as in P0212.
- `Pool.P0225.expMass_le_awakeMass`, `logFac_nonneg` (positive weights, `η ≥ 0`, nonnegative awake losses),
  **`Pool.P0225.selfRho_mem`** (`−ε < selfRho ≤ 0`), `abs_selfRho_le`.
- **`Pool.P0225.fac_mul_exp_selfRho`** (abstract, for arbitrary `w`, `a`, `η`, `c'`): when some specialist is awake,
  `(A/A′)·exp(selfRho) = exp(ε·⌊logFac/ε⌋₊)`.
- **`Pool.P0225.ρStar_grid`**: the same identity for `ρ⋆` at its own arguments (`wS`, `awS … σ.k`, `ccS … σ.k`).
- **Not stated here (run-level link).** That at an exploitation round `u` of `withAlgG … ρStar` these arguments are
  the run's P0089 weights at learner time `k = kE u` (`pw` with the run's presence `prF` and data `SF`). It holds by
  unfolding (`prAt`, `sA_frozen`, `sA_written`) but is not a lemma here. So the statement "every awake specialist's
  weight changes by `exp(−η·c)·exp(ε·m)` with `m ∈ ℕ` in the run" is CLAIMED (by definition-unfolding), not proved.
  The finite-state twin will need it as a lemma.
- `Pool.P0225.ixA_nonneg`, **`Pool.P0225.ρStar_mem`**, **`Pool.P0225.abs_ρStar_le`** (`|ρ⋆| ≤ ε` for EVERY state,
  active set, draw and bit, when `ε > 0`, `η ≥ 0`). This is exactly `learner_hyp`'s perturbation hypothesis with
  `δ = ε`, so the learner inequality holds for the ρ⋆ ALG with additive cost `(2L+1)·2ε·k_T/η`.

**Tests (`Pool/P0225/Tests.lean`).**
- Bridge (positive): P0212's test instance `parA` is `withAlgG` with the draw-blind rule, by `rfl`.
- `parS`: P0194's test instance with the ρ⋆ ALG (`ε = 1/8`). `active0S`: copy 0 is active at round 0. An `example`
  applies `learner_hyp` to the COPY expert on `[0, 2)` (`L = 1`; round 1 is a BASE round), with the perturbation
  hypothesis discharged by `abs_ρStar_le`.
- An `example` of `sA_written`: an exploitation round writes `ρ⋆` of the round's state, active set, draw and bit.
- `selfRho_asleep` (degenerate case, not a negative control): with nobody awake the perturbation is `0`.
- An `example` of `fac_mul_exp_selfRho` on one awake expert with `η = ε = log 2`, where the factor is already on the
  grid (`selfRho = 0`).
- `logFac_one`, **`selfRho_nonzero`** (the rounding acts): one awake expert, `η = 3/2`, `ε = 1`:
  `selfRho = 1 − 3/2 = −1/2 ≠ 0`. An `example` of the grid identity there: `e^{3/2}·e^{−1/2} = e^{1}`.
- **`selfRho_neg_eta`** (negative control for `η ≥ 0` in `selfRho_mem`): with `η = −1`, `selfRho = 1 > 0`, so the
  bound `selfRho ≤ 0` fails.
