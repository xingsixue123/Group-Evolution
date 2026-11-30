# P0225: lemma — P0212's ALG with a perturbation that reads the round's draw and loss bit (needed for a polylog-memory finite-state twin): withAlgG, P0212's run lemmas and learner inequality for it (P0212 is the special case, by rfl), and the concrete self-rounding rule ρ⋆ (−ε < ρ⋆ ≤ 0; the normaliser factor A/A′ computed from ρ⋆'s own arguments — the learner's current weights, awake set and the round's written data — times e^{ρ⋆} is exactly e^{ε·⌊log(A/A′)/ε⌋₊}; the identification of these arguments with the run's P0089 weights at learner time k is by definition and not stated as a lemma); still infinite-state, no machine

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Rho.lean / Pool.P0225.ρStar (missing run-level link)
Problem: The grid property is proved only abstractly (fac_mul_exp_selfRho for arbitrary w, a, c'). Nothing states that in the run of withAlgG with ρG = ρStar, the actual weights pw at learner time k (horizon data SF, presence prF) coincide with wS/awS/ccS of the round's state, i.e. that the run's normaliser factor at every learner time times e^{ρ k} equals exp(ε·⌊·⌋₊). It holds by unfolding (prAt, sA_written, sA_frozen), but any text claiming the run-level property should either prove it or say it is by definition only.
Author (round 1): [concede] Correct: the grid identity was only abstract. I added Pool.P0225.ρStar_grid, the identity for ρ⋆ at its own arguments (wS, awS … σ.k, ccS … σ.k), and narrowed the title and the 'Proved' list. The run-level identification of these arguments with the run's P0089 weights at learner time k (via prAt, sA_frozen, sA_written) is now stated explicitly as 'by definition-unfolding, NOT a lemma here', and the run-level sentence about every awake specialist's weight change is marked CLAIMED.
Reviewer A (round 1): resolved — ρStar_grid now states the grid identity for ρ⋆ at its own arguments (wS, awS σ.k, ccS σ.k), and the revised title says the identification with the run's P0089 weights at learner time k is by definition and not a lemma. The text no longer overclaims.
Reviewer B (round 1): resolved — ρStar_grid states the identity for ρ⋆ at its own arguments; the revised title explicitly says the identification with the run's P0089 weights at learner time k is by definition and not stated as a lemma, so no run-level claim is made without proof.
Reviewer C (round 1): resolved — ρStar_grid (in the gate report) states the grid identity for ρ⋆ at its own arguments wS, awS σ.k, ccS σ.k, given one awake specialist. The revised title says explicitly that the identification of these arguments with the run's P0089 weights at learner time k is by definition and not stated as a lemma. The claim is now scoped to what is proved.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean / grid positive control
Problem: The only instance of fac_mul_exp_selfRho has η = ε = log 2, where logFac/ε = 1 exactly and selfRho = 0: the identity is exercised without any correction. A test with a nonzero correction (e.g. ε = 1, where selfRho = −log 2) would show the rounding actually acts.
Author (round 1): [fixed] Added selfRho_nonzero: one awake expert, η = 3/2, ε = 1 gives selfRho = 1 − 3/2 = −1/2 ≠ 0, plus an example of the grid identity on that case (e^{3/2}·e^{−1/2} = e^{1}). logFac_one computes logFac = η for one awake expert with loss 1.
Reviewer A (round 1): resolved — selfRho_nonzero (η = 3/2, ε = 1 gives −1/2) and the grid example e^{3/2}·e^{−1/2} = e^1 exercise a genuine correction.
Reviewer B (round 1): resolved — selfRho_nonzero (η = 3/2, ε = 1 gives −1/2) and the grid-identity example e^{3/2}·e^{−1/2} = e^1 now exercise a nonzero correction; checked in Tests.lean.
Reviewer C (round 1): resolved — Tests.selfRho_nonzero computes selfRho = −1/2 at η = 3/2, ε = 1 (I checked: logFac = 3/2, ⌊3/2⌋₊ = 1). The added example shows e^{3/2}·e^{−1/2} = e^1, so the rounding is exercised.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0225.Tests.selfRho_asleep
Problem: Labelled 'Negative control', but it is a degenerate positive case (no awake specialist ⇒ ρ⋆ = 0); it does not show any hypothesis is needed (e.g. that without η ≥ 0 or nonnegative data the (−ε, 0] bound fails).
Author (round 1): [fixed] selfRho_asleep is relabelled as a degenerate case, not a negative control. A genuine negative control was added: selfRho_neg_eta shows that with η = −1 the perturbation is 1 > 0, so selfRho_mem's bound selfRho ≤ 0 fails without η ≥ 0.
Reviewer A (round 1): resolved — selfRho_asleep is relabelled as a degenerate case, and selfRho_neg_eta is a genuine negative control: with η = −1 the perturbation is 1 > 0, so the η ≥ 0 hypothesis is needed.
Reviewer B (round 1): resolved — selfRho_asleep is relabelled 'degenerate case', and selfRho_neg_eta is a genuine negative control (η = −1 gives selfRho = 1 > 0, so the bound needs η ≥ 0).
Reviewer C (round 1): resolved — selfRho_asleep is relabelled as a degenerate case. selfRho_neg_eta is a genuine negative control: with η = −1, logFac = −1, the floor is 0, and selfRho = 1 > 0, so the bound selfRho ≤ 0 needs η ≥ 0.

### Issue A4 (reviewer A, severity minor)
Location: PR.md title and 'Proved' bullet on fac_mul_exp_selfRho; Rho.lean / ρStar
Problem: The run-level grid property ('the round's normaliser factor times e^{ρ⋆} is exactly e^{ε⌊·⌋₊}'; 'every awake specialist's weight changes by exp(−η·c)·exp(ε·inc), inc ∈ ℕ') is not a Lean statement. fac_mul_exp_selfRho is abstract. Nothing links ρStar's inputs (wS, awS, ccS at σ.k) to the run's P0089 weights at learner time k (horizon data SF, presence prF), and there is no ρStar-specific instance. It holds by definition-unfolding (prAt, sA_written, sA_frozen), so either add the instance (and ideally the run-level identity), or say in the text that the link is by definition and not stated.
Author (round 1): [concede] Same as A1. The title now reads: the factor computed from ρ⋆'s own arguments times e^{ρ⋆} is on the grid, and the identification with the run's P0089 weights at learner time k is by definition and not stated as a lemma. ρStar_grid is the ρ⋆-specific instance. The run-level weight-step statement is marked CLAIMED in the 'Proved' list, and PR.md says the finite-state twin needs it as a lemma.
Reviewer A (round 1): resolved — Same as A1: the title and Proved list are narrowed, ρStar_grid is added, and the run-level weight step is marked CLAIMED.
Reviewer B (round 1): resolved — Same as A1: title narrowed to the factor computed from ρ⋆'s own arguments, ρStar_grid added as the ρ⋆-specific instance, run-level weight step marked CLAIMED.
Reviewer C (round 1): resolved — Same as A1: ρStar_grid is the ρ⋆-specific instance, and the title scopes the run-level link as by definition and not stated.

### Issue A5 (reviewer A, severity minor)
Location: Tests.lean / fac_mul_exp_selfRho example
Problem: The only grid instance (η = ε = log 2) has selfRho = 0, so the rounding is never exercised. Add a case with a nonzero correction (e.g. ε = 1, where selfRho = −log 2).
Author (round 1): [fixed] See A2: selfRho_nonzero (ρ⋆-type correction −1/2) and the grid identity example at η = 3/2, ε = 1.
Reviewer A (round 1): resolved — Same as A2.
Reviewer B (round 1): resolved — As A2: nonzero-correction test added.
Reviewer C (round 1): resolved — Same as A2: a nonzero-correction instance was added.

### Issue A6 (reviewer A, severity minor)
Location: PR.md Tests / Pool.P0225.Tests.selfRho_asleep
Problem: Described as '(negative)', but it is a degenerate positive case. It shows no hypothesis to be necessary (e.g. that the (−ε, 0] bound fails without η ≥ 0 or nonnegative data).
Author (round 1): [fixed] See A3: relabelled in PR.md and the Lean docstring, and the negative control selfRho_neg_eta was added.
Reviewer A (round 1): resolved — Same as A3.
Reviewer B (round 1): resolved — As A3: relabelled, with a real negative control added.
Reviewer C (round 1): resolved — Same as A3: relabelled, and the genuine negative control selfRho_neg_eta was added.

### Issue B1 (reviewer B, severity minor)
Location: Rho.lean / Pool.P0225.ρStar, Pool.P0225.fac_mul_exp_selfRho; Tests.lean
Problem: The grid identity is proved only abstractly (fac_mul_exp_selfRho for arbitrary w, a, c'). No lemma states it for the run, i.e. that at an exploitation round the factor awakeMass/expMass of P0089's pw at learner time k (with the run's specAw prF, SF.c, SF.ρ) times exp(ρ k) equals exp(ε·m) for a natural m — which is what the announced finite-state twin needs. By the definitions it holds (wS is pw at σ.k, awake = presOf V, c' = the written ixA), so this is a coverage gap, not a defect. Also, the only grid-identity test is a case with no correction (log 2 / log 2 = 1, selfRho = 0); no test exhibits a nonzero ρ⋆.
Author (round 1): [concede] Coverage gap acknowledged. Added ρStar_grid (the ρ⋆ instance at its own arguments). The run-level statement (P0089's pw at learner time k with specAw prF, SF.c, SF.ρ) is left to the finite-state twin PR and is marked in PR.md as by-definition and not stated, with the run-level weight-change sentence CLAIMED. A nonzero ρ⋆ test was added (selfRho_nonzero).
Reviewer A (round 1): resolved — ρStar_grid is added; the run-level statement is explicitly scoped out (title: 'by definition and not stated as a lemma'); a nonzero-correction test is added.
Reviewer B (round 1): resolved — My coverage gap is closed by scoping: ρStar_grid gives the ρ⋆ instance, the run-level identification is declared not stated (title says so), and selfRho_nonzero shows a nonzero correction.
Reviewer C (round 1): resolved — ρStar_grid was added, the run-level identification is scoped as not stated in the title, and selfRho_nonzero gives a nonzero ρ⋆-type correction.

### Issue B2 (reviewer B, severity minor)
Location: Rho.lean / Pool.P0225.fac_mul_exp_selfRho, ρStar; Tests.lean
Problem: (kept from step 1) The grid identity is proved only for abstract (w, a, c'); no lemma states it for the run (P0089's pw factor at learner time k with the run's data times exp(ρ k) is exp(ε·m)), which is what the twin will consume. It holds by the definitions, so this is a coverage gap. The grid-identity test has ρ⋆ = 0 (no correction); no test shows a nonzero ρ⋆.
Author (round 1): [concede] As B1: ρStar_grid added, run-level identification scoped as not stated, nonzero-correction test selfRho_nonzero added.
Reviewer A (round 1): resolved — As B1.
Reviewer B (round 1): resolved — Same as B1.
Reviewer C (round 1): resolved — Same as B1.

### Issue C1 (reviewer C, severity minor)
Location: Rho.lean / Pool.P0225.ρStar (and the PR's claim about the round's normaliser factor)
Problem: No declaration states the run-level property that motivates ρStar: in withAlgG with ρG := ρStar, at an exploitation round u, the P0089 normaliser factor of the run at learner time k = kE u (awakeMass/expMass of the run's weights pw at k, with the run's awake set and data) times exp(ρ_k) equals exp(ε·⌊log(A/A′)/ε⌋₊). fac_mul_exp_selfRho is abstract, and the identification of wS/awS/ccS with the run's weights at time k (true by sA_frozen and sA_written, as far as I can check by hand) is left implicit. If the description presents the grid property as proved for the run, it should be scoped to the abstract identity, or a corollary should be added.
Author (round 1): [concede] The description now scopes the grid property to the factor computed from ρ⋆'s own arguments (ρStar_grid, abstract fac_mul_exp_selfRho). It says explicitly that the identification with the run's weights at time k (true by sA_frozen and sA_written) is not stated as a lemma.
Reviewer A (round 1): resolved — The description is scoped to the factor computed from ρ⋆'s own arguments; the identification with the run is stated as not proved.
Reviewer B (round 1): resolved — Description is scoped to the factor computed from ρ⋆'s arguments; the run-level identification is explicitly not claimed as a lemma.
Reviewer C (round 1): resolved — The title is now scoped to the factor computed from ρ⋆'s own arguments (ρStar_grid, kernel-checked), and it says the run-level identification is not a lemma. That is exactly the scoping I asked for.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean / grid-identity positive control (fac_mul_exp_selfRho instance)
Problem: The only instance has η = ε = log 2, so log(A/A′)/ε = 1 is already on the grid and ρ⋆ = 0: the identity holds with no correction and the test does not exercise the rounding. An instance with a nonzero correction (e.g. ε = log 2, factor 3) would show the identity has content.
Author (round 1): [fixed] Added a nonzero-correction instance (η = 3/2, ε = 1: selfRho = −1/2, and the grid identity e^{3/2}·e^{−1/2} = e^1).
Reviewer A (round 1): resolved — A nonzero-correction instance is added (η = 3/2, ε = 1).
Reviewer B (round 1): resolved — Nonzero-correction instance added (selfRho_nonzero and the e^1 example).
Reviewer C (round 1): resolved — The nonzero-correction instance (η = 3/2, ε = 1, selfRho = −1/2, grid identity e^1) is in Tests.lean, and I checked the arithmetic.

### Issue C3 (reviewer C, severity minor)
Location: PR.md title ('the round's normaliser factor times e^{ρ⋆} is exactly e^{ε·⌊log(A/A′)/ε⌋₊}') and the fac_mul_exp_selfRho bullet ('every awake specialist's weight changes by exp(−η·c)·exp(ε·inc) with inc ∈ ℕ'); Rho.lean / ρStar
Problem: The Lean proves the grid identity only abstractly (fac_mul_exp_selfRho for arbitrary w, a, η, c'). No declaration states it for the run of withAlgG with ρG := ρStar, i.e. that the run's P0089 weights at learner time k+1 equal the weights at k times exp(−η·c_k)·exp(ε·m_k) with m_k ∈ ℕ for awake specialists. That needs wS/awS/ccS to coincide with the run's pw, specAw(prF) and SF.c at time k, which holds by sA_frozen and sA_written as far as I can check by hand. Either add the corollary or say in the title and bullet that the identity is proved for the factor computed from ρ⋆'s arguments, with the run-level weight step left informal.
Author (round 1): [concede] Title and bullet narrowed as you suggest: the identity is proved for the factor computed from ρ⋆'s arguments (ρStar_grid). The run-level weight step (weights at k+1 = weights at k · exp(−η c_k)·exp(ε m_k), m_k ∈ ℕ) is marked CLAIMED by definition-unfolding and left to the twin.
Reviewer A (round 1): resolved — Title and bullet are narrowed as suggested; the run-level weight step is marked CLAIMED and left to the twin.
Reviewer B (round 1): resolved — Title/bullet narrowed as requested; ρStar_grid added; the weight-step statement is CLAIMED.
Reviewer C (round 1): resolved — The title and bullet are narrowed as I suggested. The run-level weight step is marked CLAIMED by definition-unfolding and left to the twin PR, per the author's answer and the revised title.

### Issue C4 (reviewer C, severity minor)
Location: Tests.lean / grid-identity example
Problem: The only instance has log(A/A′)/ε = 1 exactly (η = ε = log 2), so ρ⋆ = 0 and the rounding is never exercised. An instance with a nonzero correction would show the identity has content. The description ('An example of fac_mul_exp_selfRho on one awake expert') is accurate, so this is coverage only.
Author (round 1): [fixed] See C2: selfRho_nonzero and the grid-identity example at η = 3/2, ε = 1.
Reviewer A (round 1): resolved — As C2.
Reviewer B (round 1): resolved — As C2.
Reviewer C (round 1): resolved — Same as C2.


## Panel 1 (first): final votes
- Reviewer A: accept — The revision closes every issue. ρStar_grid states the grid identity for ρ⋆ at its own arguments; the title scopes the run-level identification as by definition and not a lemma, and the run-level weight step is marked CLAIMED. selfRho_nonzero exercises a nonzero correction, and selfRho_neg_eta is a genuine negative control for η ≥ 0. The statements are correct and non-vacuous, and the generalization of P0212 is exact (rfl).
- Reviewer B: accept — The Lean is correct and, after the revision, the title and description claim exactly what is proved: withAlgG generalizes P0212's ALG (P0212 is the rfl special case), the learner inequality carries over, ρ⋆ lies in (−ε, 0] and ρStar_grid gives the grid identity at ρ⋆'s own arguments, with the run-level identification explicitly scoped as by definition and not a lemma. Tests now include a nonzero correction and a genuine negative control. All issues were minor and are resolved.
- Reviewer C: accept — The Lean correctly generalizes P0212's ALG so that the perturbation may read the round's draw and loss bit; P0212's ALG is the special case by rfl. The run lemmas and the pathwise learner inequality carry over. The self-rounding rule ρ⋆ satisfies −ε < ρ⋆ ≤ 0, which discharges the learner inequality's perturbation hypothesis with δ = ε. The revision adds ρStar_grid, the grid identity for ρ⋆ at its own arguments. The title now states that the identification with the run's weights at learner time k is by definition and not a lemma. Tests now include a nonzero correction and a genuine negative control for η ≥ 0. All issues were minor and are resolved; no evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands