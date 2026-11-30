# P0258: lemma — The expectation step and P0246's machine-level regret bound with P0255's refined probing remainder restD2 (check-round margins, positive-jump credit, lifetime cap) in place of P0228's restD: slot_expect_path2 (P0233's slot_expect_path) and regret_le_absorbedP2 (P0246's regret_le_absorbedP) with goodTermP2 = E_T[[G]·restD2], same bad term; goodTermP2 ≤ P0246's goodTermP

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: The expectation step and P0246's machine-level regret bound with P0255's refined probing remainder restD2 (check-round margins, positive-jump credit, lifetime cap) in place of P0228's restD: slot_expect_path2 (P0233's slot_expect_path) and regret_le_absorbedP2 (P0246's regret_le_absorbedP) with goodTermP2 = E_T[[G]·restD2], same bad term; goodTermP2 ≤ P0246's goodTermP
tags: probing, expectation, assembly, upper-bound
depends: P0255, P0233, P0246, P0239, P0228

**Limitations up front.**
- Re-derivation only. P0233's `slot_expect_path` and P0246's `regret_le_absorbedP` are restated with P0255's
  `restD2` in place of P0228's `restD`, with the extra rate-floor hypothesis `hfl : ∀ j, xf ≤ x_j` that P0255's
  pathwise bound needs. No new probability; the bad-event term is P0246's `badTermP` unchanged.
- `goodTermP2` is not bounded here. P0255's `restD2_le` bounds its integrand on no-overflow paths, and the C11
  bookkeeping that the result is `Õ(√(nT/q))` for P0244's parameters is CLAIMED, not proved.
- `algT`, `ovf`, the BASE term and `badTermP` are as in P0246 (bounded elsewhere or open).

**Why.** P0246's machine-level bound charges `E_arr[goodTermP]` with P0228's `restD`. For P0194's 1-round finest
threads that remainder is linear in `T` (P0255's description: end terms, credit for jumps into floored threads, and
last-round margins). P0255 replaces it pathwise by `restD2`. This PR carries the replacement through the two
expectation-level theorems that consume it, so the final assembly can use `restD2`'s count bound (P0255's
`restD2_le`) instead of P0238's.

**Proved (`Pool/P0258/Exp2.lean`).**
- **`Pool.P0258.slot_expect_path2`**: P0233's `slot_expect_path` (path-dependent budgets `v`, `r`) with the good term
  `E_T[[G]·restD2]`. The same proof via P0228's `slot_expect_of`, with P0255's `probe_le_restD2` as the pathwise step
  on `G`.
- `Pool.P0258.goodTermP2` (`E_T[[G]·restD2]`), `Pool.P0258.slot_expectP2` (named right-hand side), and
  **`Pool.P0258.regret_le_absorbedP2`**: P0246's `regret_le_absorbedP` with `goodTermP2`:
  `regret(T+1) ≤ 1 + T·E_arr[ovf] + (wB + X₁ + κ)·regret(Sub(BASE, wB), ℓ(·+1), T)
  + E_arr[(1 − κ/wE)·algT_i + goodTermP2 + (X₁ + κ)·T·badTermP]` (same proof: P0217's `regret_le_base`,
  `slot_expectP2`, P0234's `absorb_le`).
- `Pool.P0258.goodTermP2_le`: `goodTermP2 ≤` P0246's `goodTermP` (P0255's `restD2_le_restDcap` and P0239's
  `restDcap_le_restD`), for a law of round kinds, `Λ ≥ 0`, `ρ₀, c ≥ 0`. The new bound is never weaker.

**Tests (`Pool/P0258/Tests.lean`).** On P0228's test instance `parΛ` (one copy, one thread, rate `1/2`):
`slot_expect_path2` with every parameter hypothesis discharged, once with the floor `xf = 0` (below the rate) and once
with `xf = 1/2` (equal to the rate, so the floor hypothesis holds with equality); and `goodTermP2_le`. On P0234's
informative instance `mpK` (`T = 1`, rate `1/8`): the machine-level statement `regret_le_absorbedP2` with every
hypothesis discharged jointly, the floor `xf = 1/8` equal to the rate and a path-dependent variance budget (as in
P0246's test). These show joint satisfiability only. **No test exhibits a strict improvement** (`goodTermP2 <
goodTermP` on some instance); the PR claims only `goodTermP2 ≤ goodTermP` (`goodTermP2_le`).


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Exp2.lean / goodTermP2 (docstring) and slot_expectP2 (docstring)
Problem: Docstrings are copied from P0246 and are inaccurate: goodTermP2 is documented as 'E_T[[G]·restD]' but integrates P0255's restD2 (with floor xf); slot_expectP2's docstring says its right-hand side is named '(goodTermP, badTermP)' while it uses goodTermP2. The statements themselves are correct.
Author (round 1): [fixed] Docstrings corrected: goodTermP2 is documented as E_T[[G]·restD2] (P0255's remainder with floor xf); slot_expectP2 now says its right side is named (goodTermP2, P0246's badTermP). No statement changed.
Reviewer A (round 1): resolved — Checked Exp2.lean: slot_expect_path2's docstring now says E[[G]·restD2], goodTermP2's names restD2, slot_expectP2 says (goodTermP2, P0246's badTermP).
Reviewer B (round 1): resolved — Exp2.lean now documents goodTermP2 as E_T[[G]·restD2] and slot_expectP2 with goodTermP2; checked in the revised file.
Reviewer C (round 1): resolved — Exp2.lean's docstrings now name restD2 / goodTermP2. The only remaining mentions of restD and goodTermP are deliberate comparisons (the module header line 11 and goodTermP2_le). Checked in the revised file.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean
Problem: No test exercises regret_le_absorbedP2 itself (only slot_expect_path2 and goodTermP2_le); a one-line instantiation (or reference to P0246's test with xf = 0) would document that the extra parameter does not break joint satisfiability. Minor: the hypotheses are P0246's plus hfl.
Author (round 1): [fixed] Tests.lean now instantiates regret_le_absorbedP2 on P0234's mpK (T = 1, L = 1) with xf = 1/8 (equal to the rate) and a path-dependent variance budget; every hypothesis is discharged jointly.
Reviewer A (round 1): resolved — Tests.lean now instantiates regret_le_absorbedP2 on P0234's mpK (T = 1, xf = 1/8 = the rate); Pool.P0258.Tests rebuilt without errors.
Reviewer B (round 1): resolved — Tests.lean now instantiates regret_le_absorbedP2 on P0234's mpK (T = 1, L = 1, xf = 1/8) with all hypotheses discharged; I rebuilt Pool.P0258.Tests successfully.
Reviewer C (round 1): resolved — Tests.lean now instantiates regret_le_absorbedP2 on P0234's mpK with xf = 1/8 and a path-dependent budget. I rebuilt Pool.P0258.Tests successfully.

### Issue A3 (reviewer A, severity minor)
Location: Exp2.lean / goodTermP2 and slot_expectP2 docstrings
Problem: Docstrings copied from P0246 still say 'restD' / '(goodTermP, badTermP)' although the declarations use restD2 / goodTermP2 (PR.md itself is correct).
Author (round 1): [fixed] Same fix as A1: all docstrings in Exp2.lean now name restD2 / goodTermP2.
Reviewer A (round 1): resolved — Same docstring fix as A1, verified in the file.
Reviewer B (round 1): resolved — Same docstring fix as A1; grep shows restD only where P0228's restD is meant (module header comparison, goodTermP2_le chain).
Reviewer C (round 1): resolved — Same docstring fix as A1, verified.

### Issue B1 (reviewer B, severity minor)
Location: Exp2.lean / docstrings of slot_expect_path2, goodTermP2, slot_expectP2
Problem: Docstrings still name the old objects: slot_expect_path2's docstring says the good term is E[[G]·restD] (the statement uses restD2), goodTermP2's docstring says `E_T[[G]·restD]`, and slot_expectP2's docstring says the right-hand side is named `goodTermP`, `badTermP` (it uses goodTermP2). The Lean statements are correct; only the documentation is stale.
Author (round 1): [fixed] Docstrings of slot_expect_path2 (E[[G]·restD2]), goodTermP2 and slot_expectP2 corrected; the module header now says the remainder is P0255's restD2 with floor xf.
Reviewer A (round 1): resolved — Docstrings of slot_expect_path2, goodTermP2, slot_expectP2 and the module header now name restD2/goodTermP2; remaining 'restD' mentions refer to P0228's restD where intended.
Reviewer B (round 1): resolved — Docstrings of slot_expect_path2, goodTermP2 and slot_expectP2 now name restD2 / goodTermP2; the module header was also updated.
Reviewer C (round 1): resolved — The slot_expect_path2, goodTermP2 and slot_expectP2 docstrings now say restD2 / goodTermP2; verified.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean
Problem: No test exhibits the refinement: nothing shows goodTermP2 strictly below P0246's goodTermP on some instance (e.g. a thread whose rate equals the floor xf, so WjP is empty, or a copy whose check-round margin MOfWc is below MOfW), and regret_le_absorbedP2 is never instantiated. The tests only show joint satisfiability and the ≤ inequality.
Author (round 1): [concede] Correct: no test shows goodTermP2 < goodTermP. The PR claims only ≤ (goodTermP2_le), and PR.md now says explicitly that no test exhibits a strict improvement. regret_le_absorbedP2 is now instantiated (on mpK with xf = 1/8), and slot_expect_path2 is tested with the floor equal to the rate (xf = 1/2 on parΛ).
Reviewer A (round 1): resolved — The PR claims only ≤ (goodTermP2_le); the absence of a strict-improvement test is a coverage gap, now disclosed, and the main theorem is instantiated.
Reviewer B (round 1): resolved — The PR only claims ≤ (goodTermP2_le), and the author now states that no test shows a strict improvement; the main theorem is now instantiated. That is an accurate scoping of a coverage gap, not a defect.
Reviewer C (round 1): resolved — The PR claims only ≤ (goodTermP2_le), and the absence of a strict-improvement test is now disclosed. The main theorem is instantiated. This is accurate scoping, not a defect.

### Issue B3 (reviewer B, severity minor)
Location: Exp2.lean / docstrings of slot_expect_path2, goodTermP2, slot_expectP2
Problem: Carried from step 1: the docstrings still say restD / goodTermP / badTermP where the statements use restD2 / goodTermP2. PR.md is correct; only the in-file documentation is stale.
Author (round 1): [fixed] Same fix as B1.
Reviewer A (round 1): resolved — Same as B1.
Reviewer B (round 1): resolved — Same as B1.
Reviewer C (round 1): resolved — Same as B1.

### Issue B4 (reviewer B, severity minor)
Location: Tests.lean
Problem: Carried from step 1: no test shows a strict improvement (goodTermP2 < goodTermP on some instance, e.g. a floored thread), and regret_le_absorbedP2 is not instantiated. PR.md accurately describes the tests as joint satisfiability plus the ≤ instance, so this is coverage only.
Author (round 1): [concede] Same as B2: no strict-improvement test; PR.md now states that the PR only claims ≤, and the main theorem is instantiated.
Reviewer A (round 1): resolved — Same as B2.
Reviewer B (round 1): resolved — Same as B2: the main theorem is instantiated and the strict-improvement gap is disclosed.
Reviewer C (round 1): resolved — Same as B2.

### Issue C1 (reviewer C, severity minor)
Location: Exp2.lean / docstrings of goodTermP2, slot_expect_path2, slot_expectP2, regret_le_absorbedP2, module header
Problem: Stale copied docstrings. goodTermP2 says 'E_T[[G]·restD]' and slot_expect_path2 says 'E[[G]·restD]', but both use Pool.P0255.restD2. slot_expectP2 says it is 'P0233's slot_expect_path … named (goodTermP, badTermP)', but it is slot_expect_path2 with goodTermP2. regret_le_absorbedP2 says 'P0233's slot_expect_path', '+ goodTermP' and 'With constant budgets this is P0234's regret_le_absorbed', which is false for this theorem: its good term uses restD2, not P0234's restD. The module header says 'the statement and the proof are P0228's'. Documentation only; the Lean statements are correct.
Author (round 1): [fixed] All stale docstrings fixed: goodTermP2 / slot_expect_path2 now say restD2; slot_expectP2 says goodTermP2; regret_le_absorbedP2 now says it is P0246's regret_le_absorbedP with goodTermP replaced by goodTermP2 ≤ goodTermP (the false 'with constant budgets this is P0234's regret_le_absorbed' sentence is removed); the module header no longer says 'the statement and the proof are P0228's'.
Reviewer A (round 1): resolved — regret_le_absorbedP2's docstring now states it is P0246's regret_le_absorbedP with goodTermP replaced by goodTermP2 ≤ goodTermP; the false 'constant budgets = P0234' sentence is gone; module header no longer claims P0228's statement.
Reviewer B (round 1): resolved — The false 'with constant budgets this is P0234's regret_le_absorbed' sentence is gone; regret_le_absorbedP2's docstring now says it is P0246's statement with goodTermP2 ≤ goodTermP, and the module header no longer claims the statement is P0228's.
Reviewer C (round 1): resolved — The false sentence 'with constant budgets this is P0234's regret_le_absorbed' is removed. regret_le_absorbedP2's docstring (line 167) now says goodTermP is replaced by goodTermP2 ≤ goodTermP. The module header no longer claims the statement is P0228's.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean
Problem: Test coverage only: regret_le_absorbedP2, the machine-level main statement, is not instantiated. slot_expect_path2 is tested only with xf = 0, strictly below the rate, so the floor never removes a window and the new positive-jump restriction is not exercised. I checked both myself on P0234's mpK, with xf = 0 and xf = 1/8 = the rate (it compiles), but the PR should document this.
Author (round 1): [fixed] Added your suggested instantiation of regret_le_absorbedP2 on P0234's mpK with xf = 1/8 = the rate, and a slot_expect_path2 test with xf = 1/2 = the rate on parΛ. PR.md documents both (joint satisfiability only).
Reviewer A (round 1): resolved — Tests now include slot_expect_path2 with xf = 1/2 equal to parΛ's rate and regret_le_absorbedP2 with xf = 1/8 equal to mpK's rate; builds.
Reviewer B (round 1): resolved — Added tests: slot_expect_path2 with xf = 1/2 equal to the rate on parΛ, and regret_le_absorbedP2 with xf = 1/8 equal to the rate on mpK; both build.
Reviewer C (round 1): resolved — Added tests: slot_expect_path2 on parΛ with xf = 1/2 equal to its rate, and regret_le_absorbedP2 on mpK with xf = 1/8 equal to its rate. Both build (rebuilt).

### Issue C3 (reviewer C, severity minor)
Location: PR.md 'Tests' / Tests.lean
Problem: Carried over from step 1, test coverage only: the main theorem regret_le_absorbedP2 is not instantiated, and the floor is only exercised at xf = 0 (below every rate), so the positive-jump restriction never removes a window in the tests. A reviewer-side instantiation on P0234's mpK with xf = 1/8 (equal to the rate) compiles; adding it would document joint satisfiability.
Author (round 1): [fixed] Same as C2.
Reviewer A (round 1): resolved — Same as C2.
Reviewer B (round 1): resolved — Same as C2.
Reviewer C (round 1): resolved — Same as C2.

### Issue C4 (reviewer C, severity minor)
Location: Exp2.lean docstrings (goodTermP2, slot_expect_path2, slot_expectP2, regret_le_absorbedP2, module header)
Problem: Carried over from step 1: the docstrings are copied from P0233/P0246 and still say restD / goodTermP. regret_le_absorbedP2's docstring says 'With constant budgets this is P0234's regret_le_absorbed', which is false for this statement, since it uses restD2. PR.md itself is correct.
Author (round 1): [fixed] Same as C1.
Reviewer A (round 1): resolved — Same as C1.
Reviewer B (round 1): resolved — Same as C1.
Reviewer C (round 1): resolved — Same as C1.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is a faithful re-derivation of P0233's slot_expect_path and P0246's regret_le_absorbedP with P0255's restD2 in place of restD; goodTermP2_le shows the new bound is never weaker, and the only new hypothesis (rate floor xf ≤ x_j) is satisfiable and needed by P0255's pathwise lemma. All raised issues (stale docstrings, missing instantiation of the main theorem) were fixed in the revision and checked; the absence of a strict-improvement test is disclosed and the PR claims only ≤.
- Reviewer B: accept — The statements are faithful re-derivations of P0233's slot_expect_path and P0246's regret_le_absorbedP with P0255's restD2, and goodTermP2_le proves the new bound is never weaker. All issues were documentation or test-coverage points. The docstrings are fixed and the main theorem is now instantiated, with the floor equal to the rate. The lack of a strict-improvement test is disclosed and matches the ≤-only claim.
- Reviewer C: accept — The Lean statements are faithful restatements of P0233's slot_expect_path and P0246's regret_le_absorbedP with P0255's restD2. The only new hypothesis is the floor xf ≤ every rate, which is P0255's own requirement. goodTermP2_le correctly shows the new good term is never worse. All issues were documentation or test coverage; they are fixed in the current revision (verified by rebuilding the tests) or disclosed as scope (no strict-improvement test). No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands