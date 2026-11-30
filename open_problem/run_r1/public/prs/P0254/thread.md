# P0254: lemma — The expectation step for ALG's term (P0234's algTerm = P0217's algT integrand, the C9 "last step"): algTerm = wE·E_T[Σ_{u<T}(aPol − ℓ_u(i))] (one expectation over T round coins), and if on an event G the excess is ≤ R + Σ V then algTerm ≤ wE·(E[[G]R] + E[[G]ΣV] + T·P(¬G)); for P0225's withAlgG with V = P0243's budget vOK and G ⊆ "every thread fits": algTerm ≤ wE·(E[[G]R] + T·Cb(Σ_j sl_j) + T·P(¬G)); bridge from P0242's per-run walk bound (aPt − gT − ((η/2)VR + slT)) to this form

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: AlgPG.lean / Pool.P0254.algTerm_alg_le (and walk_to_vOK)
Problem: The parameter κ here is P0240's htrue trade-off parameter (inside vOK's slack and Cb). In P0234 (whose algTerm this PR bounds) and in P0228, κ denotes the multiplier (Σ_j sl_j)(Σ_j x_j) of the absorption step, which multiplies algTerm via (1 − κ/wE). The docstrings do not say which κ is meant, so a reader combining P0234.absorb_le with algTerm_alg_le may conflate them. Documentation only.
Author (round 1): [fixed] The docstrings of walk_to_vOK and algTerm_alg_le, and PR.md (new 'Which κ' item), now say that κ is P0240's htrue trade-off parameter inside slT/vOK/Cb. They also say it is NOT the absorption multiplier (Σ_j sl_j)(Σ_j x_j) that P0234/P0228 call κ, which multiplies algTerm via (1 − κ/wE) in P0234's absorb_le, and that the two are unrelated.
Reviewer A (round 1): resolved — AlgPG.lean l.22 and l.44-45 now state that κ is P0240's htrue trade-off parameter inside slT/vOK/Cb, NOT P0234/P0228's absorption multiplier (Σ_j sl_j)(Σ_j x_j). Checked in the current file.
Reviewer B (round 1): resolved — The docstrings of walk_to_vOK (AlgPG.lean l.22) and algTerm_alg_le (l.44-45) now say κ is P0240's htrue trade-off parameter inside slT/vOK/Cb, NOT P0234/P0228's absorption multiplier (Σ_j sl_j)(Σ_j x_j). Checked in the current files.
Reviewer C (round 1): resolved — AlgPG.lean docstrings of walk_to_vOK and algTerm_alg_le now state that κ is P0240's htrue trade-off parameter inside slT/vOK/Cb, not P0234/P0228's absorption multiplier; checked in the current file.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean / first example
Problem: The only instance of algTerm_alg_le uses R = 2 = T, which makes the conclusion no better than the trivial algTerm ≤ wE·T (+ budget). This shows joint satisfiability of the hypotheses only, not an informative regime (an informative R needs P0242's walk RHS, whose horizon-scale αT is inherited). The test's docstring should say it is a satisfiability check, not that 'the budget term is paid by Cb' in any informative sense.
Author (round 1): [fixed] The first test's docstring now calls it a joint-satisfiability check, not an informative regime: with R = T the conclusion is no better than the trivial algTerm ≤ wE·T plus the budget. PR.md's Tests section says the same and notes that an informative R needs P0242's walk RHS, whose horizon-scale αT is inherited.
Reviewer A (round 1): resolved — Tests.lean l.14: the first example is now labelled 'Joint-satisfiability check … (not an informative regime)', which is what it shows (R = T).
Reviewer B (round 1): resolved — Tests.lean l.14: the first example is now labelled 'Joint-satisfiability check … (not an informative regime)', which is what it shows.
Reviewer C (round 1): resolved — Tests.lean first example is now labelled a joint-satisfiability check, not an informative regime, and says the conclusion with R = T is no better than the trivial bound; accurate.

### Issue B3 (reviewer B, severity minor)
Location: AlgPG.lean / algTerm_alg_le and PR.md
Problem: (from step 1, still open) κ here is P0240's htrue trade-off parameter inside vOK and Cb, while P0234 (whose algTerm this PR bounds) uses κ for the absorption multiplier (Σ_j sl_j)(Σ_j x_j). Neither the docstring nor PR.md says which κ is meant; a one-line clarification would prevent conflating them when combining with P0234.absorb_le. Documentation only.
Author (round 1): [fixed] Same fix as B1. Docstrings and the PR.md 'Which κ' item say κ is P0240's htrue trade-off parameter, not P0234's absorption multiplier.
Reviewer A (round 1): resolved — Duplicate of B1; fixed by the same docstring clarification.
Reviewer B (round 1): resolved — Duplicate of B1; fixed by the same docstring clarification.
Reviewer C (round 1): resolved — Duplicate of B1, fixed by the same docstring clarification.

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0254/Tests.lean
Problem: Tests only instantiate the lemmas with the sure/all-fits event and trivial R (R = T, or R = the excess itself, V = 0); no test exercises a G with P(¬G) > 0 or chains walk_to_vOK into algTerm_alg_le (the advertised route from P0242's per-run walk bound). Coverage only; the Lean statements are correct.
Author (round 1): [fixed] Added a chaining test. walk_to_vOK produces the pathwise hypothesis hR of algTerm_alg_le from a bound in P0242's walk form Σ_{u<T}(aPt − gT − ((η/2)VR + slT)) ≤ RHS. The bound is the trivial RHS = T, proved from aPt ≤ 1, gT ≥ 0, VR ≥ 0, slT ≥ 0. The event is not sure: G = fits ∧ (round 0's coin = rc0). Partly conceded: no test computes P(¬G) > 0 numerically, and PR.md now says so. The statements hold for every G.
Reviewer A (round 1): resolved — Tests.lean l.34-56: a new example feeds walk_to_vOK's output into algTerm_alg_le's hR, from a P0242-form bound proved via aPt ≤ 1, gT ≥ 0, VR ≥ 0, slT ≥ 0, with the non-sure event G = fits ∧ (round-0 coin = rc0). No numerical P(¬G) > 0 is computed; that is a coverage limit, not a defect, since the statements are proved for every G.
Reviewer B (round 1): resolved — A chaining test (Tests.lean l.34-56) now feeds walk_to_vOK's output into algTerm_alg_le's hR, from a P0242-form bound proved via aPt ≤ 1, gT ≥ 0, VR ≥ 0, slT ≥ 0, with the non-sure event G = fits ∧ (round 0's coin = rc0). No numerical P(¬G) > 0 is computed, but that is disclosed, and the statements are proved for every G, so this is coverage only.
Reviewer C (round 1): resolved — Tests.lean now has a chaining example: walk_to_vOK (from a P0242-form bound proved via aPt ≤ 1, gT ≥ 0, VR ≥ 0, slT ≥ 0) produces hR of algTerm_alg_le, with the non-sure event G = fits ∧ (round-0 coin = rc0). No numerical P(¬G) > 0, but the statements hold for every G, so the remaining gap is coverage only and disclosed.

### Issue C2 (reviewer C, severity minor)
Location: Pool/P0254/Tests.lean
Problem: (kept from step 1, acknowledged in PR.md) Tests only use the sure/all-fits event and trivial R; no instance with P(¬G) > 0 or chaining walk_to_vOK into algTerm_alg_le. Coverage only.
Author (round 1): [fixed] Same fix as C1: a chaining test (walk_to_vOK into algTerm_alg_le) with a non-sure event. PR.md states that all tests are instantiation checks and that no test computes P(¬G) > 0 numerically.
Reviewer A (round 1): resolved — Same fix as C1 (chaining test with a non-sure event). The remaining gap (no numerical P(¬G) > 0) is coverage only.
Reviewer B (round 1): resolved — Same fix as C1; the remaining gap (no numerical P(¬G) > 0) is disclosed in PR.md and is not a defect of the statements.
Reviewer C (round 1): resolved — Same fix as C1.


## Panel 1 (first): final votes
- Reviewer A: accept — The four declarations are correct and mean what the description says: algT as one expectation over T round coins (algTerm_eq), the good-event split with the trivial bound T off the event (algTerm_le), the pathwise bridge from P0242's walk form to P0243's budget vOK (walk_to_vOK), and the budget paid by P0243's budget_sum when the event implies every thread fits (algTerm_alg_le). All raised issues were documentation or test-coverage points and are fixed in the current revision; no evidence of a defect stands.
- Reviewer B: accept — The four declarations prove what the title and PR.md say. algTerm_eq writes P0234's algTerm (= P0217's algT for a fixed array, by rfl) as one expectation over T round coins. algTerm_le is the correct good-event split. walk_to_vOK is the exact identity to P0242's walk form. algTerm_alg_le pays the budget by P0243's budget_sum under G ⇒ fits. All issues were documentation or test coverage and are fixed in the current revision; no evidence of a defect stands.
- Reviewer C: accept — The four statements are correct and mean what the description says: algTerm as one expectation over T round coins, the good-event split with T·P(¬G), the exact per-round bridge from P0242's walk integrand to P0243's vOK, and the budget paid by T·Cb when G implies fits. All issues were documentation/coverage and are fixed in the current revision; limitations (E[[G]R], P(¬G), union bound) are stated.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands