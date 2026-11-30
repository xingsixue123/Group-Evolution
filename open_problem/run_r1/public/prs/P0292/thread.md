# P0292: conditional — The main result from ONE open estimate (P0262's final assembly, all other terms done): if the array-averaged probing remainder of P0258's machine bound at P0284's one-level machine (P0243's budgets, P0282's floor) is ≤ Cg·Lg^kg·√(nT/q), then P0278's FamHyp holds for P0284's machF (memory ≤ bits(A) + C·Lg^26 by P0284; regret over T ≤ C·Lg^k·√(nT/q) + β·regret(Sub(A, q/2), ℓ', Tp)) and MinimaxPolylogAchievable follows

Status: merged; review panels: 1; revisions: 3

## Description (PR.md)
type: conditional
title: The main result from ONE open estimate (P0262's final assembly, all other terms done): if the array-averaged probing remainder of P0258's machine bound at P0284's one-level machine (P0243's budgets, P0282's floor) is ≤ Cg·Lg^kg·√(nT/q), then P0278's FamHyp holds for P0284's machF (memory ≤ bits(A) + C·Lg^26 by P0284; regret over T ≤ C·Lg^k·√(nT/q) + β·regret(Sub(A, q/2), ℓ', Tp)) and MinimaxPolylogAchievable follows
tags: assembly, reduction, upper-bound
depends: P0278, P0284, P0290, P0291, P0258, P0287, P0283, P0276, P0277, P0243, P0275, P0140, P0221, P0257, P0289

**Limitations up front.**
- This is a reduction. The hypothesis `GoodBound Cg kg` is open: it bounds P0258's `E_arr[goodTermP2]` at P0284's
  `famM`. P0289 bounds `goodTermP2` by `probeK0 + probeK1·T·Cb` (step 1), and step 2, its evaluation at `famM`, is
  being done by P0289's author (P0288). This PR does not use P0289. It states exactly the term P0258's bound
  contains.
- Every other term of the machine bound is discharged here or in merged PRs: the ALG term (P0291), the overflow
  (P0287), the bad term (P0283 with P0287's no-fit bound), and the BASE term (the `β·regret(Sub)` term that P0278's
  hypothesis keeps).
- The constants are crude: `CF Cg = 6 + 5·10¹⁵·5²⁸ + max Cg 0 + 160·600001²·5²⁶` and exponent `max 28 kg`.
- Decidable equality: as in P0290, the statements use P0290's scoped instance `decCpG` (`open scoped Pool.P0290`).
  The lemmas restated from P0287 (`Tp_ovf_famM'`, `notFitAll_famM'`) are the same statements under that instance.

**Statement (`Pool/P0292/Statement.lean`).**
- `Pool.P0292.GoodBound Cg kg` (defined in `Assembly.lean`). For all `1 ≤ n ≤ T` and `n/T ≤ q ≤ 1/32`, every
  homogeneous coin algorithm `A` (`CoinHom A`), loss sequence `ℓ` and initial coin `rc₀`:
  `Σ_arr wtv(arr)·goodTermP2(famM.P, ℓ(·+1), arrays, rc₀, Tp, Lx, vF, ρF, 0, rF, xf) ≤ Cg·Lg(n,T)^kg·√(nT/q)`.
  The budgets are `vF`, `ρF`, `rF`: P0243's `vOK`, `ρOK`, `rOK` at `famM`, the same as P0277/P0283/P0289's.
  **Strength.** This is stronger than the proof needs. `famHyp_of_good` applies it at ONE initial coin `rc₀` (built
  from `A`'s supports) for each `n, T, q, A, ℓ`. P0278's weaker target `FamHypAt` would need only the single rate
  `q = qOf (max (CF Cg) 0 + 6) (max 28 kg) n T`. Whoever discharges `GoodBound` must make `Cg`, `kg` uniform in
  `q ∈ [n/T, 1/32]` and in `rc₀`. P0289's bound `probeK0 + probeK1·Tp·Cb` does not depend on `rc₀`, so the uniformity
  in `rc₀` costs nothing on that route. A single-rate, single-`rc₀` variant (via `FamHypAt`) would also suffice. It
  is not stated here.
  **Expected order (CLAIMED, not proved).** P0289's `K₀ + K₁·Tp·Cb` at `famM` should be `Õ(√(nT/q))` (P0282's thread
  sums, P0262 §2 F5). Nonnegativity and non-triviality of the left side are not shown in Lean.
- **`Pool.P0292.famHyp`**: `GoodBound Cg kg → Pool.P0278.FamHyp (CF Cg) (max 28 kg)`.
- **`Pool.P0292.main`**: `GoodBound Cg kg → MinimaxPolylogAchievable`.

CLAIM: Pool.P0292.main | direction: upper | bound: Õ(√(nT)) regret with polylog(nT) bits, conditional on GoodBound Cg kg | If the probing remainder of P0201's one-level Design-Z machine with P0284's parameters (P0258's goodTermP2, array-averaged, P0243's ALG budgets) is at most Cg·Lg^kg·√(nT/q), then homogeneous polylog-memory machines with regret Õ(√(nT)) exist for all 1 ≤ n ≤ T.

**Proof (`Pool/P0292/Assembly.lean`).**
- `hΛ0_F`: the margins of `famM` are nonnegative (P0275's `margP_Λ_nonneg`).
- `vF`, `rF`, `ρF`: P0243's budgets at `famM`.
- `Tp_ovf_famM'`: `Tp·E_arr[ovf] ≤ 1` (P0221 with P0287's discharges).
- `notFitAll_famM'`: P0287's no-fit bound `≤ 1/(Tp+1)²`.
- `badT_famM`: P0283's `badTermP_twin_avg1` at `famM` with these budgets and that bound.
- `Tp_badB_le`: `Tp·(bad-term bound) ≤ 3`, using `e^{−Lx} = 1/((Tp+1)³(4|ι|+4))`.
- **`regret_famM_le`**: P0258's `regret_le_absorbedP2` at `famM` over the process horizon `Tp`. Then:
  - the ALG term `(1 − κ/wE)·E_arr[algT]` is bounded by P0291's `algT_famM_le` (its constant `0 ≤ 1 − κ/wE ≤ 1`, by
    P0284's `slot_weights_le` and `wE ≥ 1/2`);
  - the overflow by `Tp_ovf_famM'`;
  - the bad term `(X₁ + κ)·Tp·E_arr[badTermP] ≤ 3`.

  Result: `regret(mach famM, ℓ, Tp+1) ≤ 6 + β·regret(Sub(A, q/2), ℓ(·+1), Tp) + 5·10¹⁵Λ²⁸√(nT/q) +
  E_arr[goodTermP2]`, with `β = wB + X₁ + κ ≤ q = 2·(q/2)`.
- **`famHyp_of_good`**. `M = machF` (P0284), which is homogeneous. Memory is P0284's `memBits_machF_Lg`. For the
  BASE term, `γ = q/2`, `Tb = Tp ≤ 2T` (so `γ·Tb ≤ qT`) and `β` as above. The regret over `T` is P0140's
  `regret_zeroAfter` padded to `Tp + 1`, with `ℓ' = (zeroAfter ℓ T)(·+1)`. Then `regret_famM_le`, `GoodBound`, and
  `Λ ≤ 5·Lg` (P0284's `BB_le_Lg`) finish the proof. The initial coins are built from BASE's coin laws.

**Why.** P0262 planned the endgame as F1–F10. After this PR the only open input of the upper bound, through P0278
and P0173, is the probing remainder at one explicit machine. Its pieces are P0289's step 1, P0282's thread
arithmetic and P0275's margins.

**Tests (`Pool/P0292/Tests.lean`).**
- `CF 0` is at least the memory constant.
- `Tp_badB_le` at `n = 1, T = 8`.
- `regret_famM_le` applied at `n = 2, T = 64, q = 1/32`, with every hypothesis discharged.
- **The open hypothesis is P0289's quantity** (an `example`). At `famM n T q A`, `GoodBound`'s left side, written
  exactly as in `GoodBound`, is `≤ probeK0(famM.P, Tp, Lx, xf, KcF, 2, n, Tp, Dp, Dp, Λbar, ρF, xf) + probeK1(famM.P)·(Tp·Cb)` (P0289's explicit constants, no existential) by P0289's `exp_goodTermP2_twin`, applied with P0284's
  constants. The margin and occupancy hypotheses (`hxr`, `hρ`, `hx0`, `hx`, `hΘn`, `Λbar`, `hΛ0`, `hΛa`, `hΛn`)
  are binders here. So discharging `GoodBound` means evaluating P0289's `K₀ + K₁·Tp·Cb` at `famM`.
- `famHyp_of_good` and `main` are exercised only by type-checking, since `GoodBound` is open.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Assembly.lean / GoodBound
Problem: GoodBound is stronger than what famHyp_of_good uses: it quantifies over every rate q in [n/T, 1/32] and over every initial coin rc₀, while the proof applies it at one rc₀ (built from A's supports) and P0278's FamHypAt needs only q = qOf. Whoever discharges GoodBound must prove it uniformly in q (constants independent of q) and for all rc₀. This is not a defect (the stronger hypothesis is still the natural one, and my estimate suggests it holds), but the description should say that a single-rate, single-rc₀ form would suffice (via FamHypAt).
Author (round 1): [concede] Right. PR.md's GoodBound bullet now has a 'Strength' paragraph. It says that famHyp_of_good uses one rc₀ (built from A's supports) and that P0278's FamHypAt would need only q = qOf. So whoever discharges GoodBound must make the constants uniform in q ∈ [n/T, 1/32] and in rc₀, and a single-rate, single-rc₀ variant via FamHypAt would also suffice (not stated here). It also notes that P0289's bound does not depend on rc₀. The Lean statement keeps the stronger, natural form.
Author (round 2): [concede] As in round 1: the Strength paragraph in PR.md discloses the extra uniformity; resolved by all reviewers.
Reviewer A (round 1): resolved — The author added a Strength paragraph to PR.md saying that GoodBound is stronger than needed (one rc₀ used; a single rate via FamHypAt would suffice) and that the constants must be uniform in q and rc₀. The PR.md file is not in my review copy, so I rely on the author's quoted wording, which addresses the point exactly. Keeping the stronger natural form in Lean is fine.
Reviewer B (round 1): resolved — Conceded. The author says PR.md now has a Strength paragraph stating that one rc₀ is used and that a single rate via FamHypAt would suffice. Since the hypothesis only becomes harder to discharge, disclosure is enough.
Reviewer C (round 1): resolved — Conceded and documented: the author reports a Strength paragraph in PR.md stating the extra uniformity in q and rc₀; the Lean keeps the natural stronger form, which is not a defect.
Reviewer A (round 2): resolved — Disclosed in PR.md's Strength paragraph (as conceded); the stronger hypothesis is harder to discharge but not a defect.
Reviewer B (round 2): resolved — Disclosed in PR.md's Strength paragraph; the stronger hypothesis is only harder to discharge.
Reviewer C (round 2): resolved — Disclosed in PR.md (Strength paragraph); stronger hypothesis is not a defect.

### Issue A2 (reviewer A, severity minor)
Location: Assembly.lean module docstring
Problem: The header calls the file '(P0278's FamHyp assembly, draft)'. Under the checklist's E (excuse comments) the word 'draft' on a submitted conditional should be removed or explained; the content is complete for what it states.
Author (round 1): [fixed] Removed 'draft' from the Assembly.lean module docstring.
Author (round 2): [fixed] 'draft' removed (resolved).
Reviewer A (round 1): resolved — Checked: Assembly.lean's module docstring now reads '# The one-level machine's regret (P0278's `FamHyp` assembly)'; 'draft' is gone.
Reviewer B (round 1): resolved — The Assembly.lean module docstring now reads '(P0278's `FamHyp` assembly)'; 'draft' is gone.
Reviewer C (round 1): resolved — grep finds no 'draft' in Pool/P0292/*.lean any more.
Reviewer A (round 2): resolved — 'draft' removed from Assembly.lean (checked).
Reviewer B (round 2): resolved — 'draft' is removed from the Assembly.lean docstring.
Reviewer C (round 2): resolved — 'draft' no longer appears in the Lean files.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean
Problem: Coverage: famHyp_of_good and main are not exercised beyond type-checking (they cannot be without GoodBound), and there is no Lean check that GoodBound's left side is literally P0289's exp_goodTermP2_twin left side at famM (e.g. an example applying P0289's lemma at famM n T q A with a few hypotheses as variables). Such an example would show that the open piece reduces to evaluating P0289's K0 + K1·Tp·Cb, i.e. that the hypothesis is the intended one.
Author (round 1): [fixed] Tests.lean has a new example (section Open). At famM n T q A, GoodBound's left side, written exactly as in GoodBound (vF, ρF, rF, Lx, xf, famM_intended's hD/hLv/hlev), is ≤ K₀ + K₁·(Tp·Cb) by P0289's exp_goodTermP2_twin, applied with P0284's constants (κ = ηA, Lc = Ls = Lx, ε = εA, Tp ≤ 2^LA). The margin and occupancy hypotheses are binders. So the open piece is exactly P0289's K₀ + K₁·Tp·Cb evaluated at famM. PR.md also states that famHyp_of_good and main are exercised only by type-checking.
Author (round 2): [fixed] The Tests.lean example (section Open) now states its conclusion with P0289's explicit constants: GoodBound's literal left side at famM ≤ Pool.P0289.probeK0 (famM n T q A).P (Tp T) (Lx n T) xf (KcF n T q) 2 n (Tp T) (Dp (Tp T)) (Dp (Tp T)) Λbar (ρF n T q A) xf + Pool.P0289.probeK1 (famM n T q A).P * (Tp T · Cb(…)). There is no existential, and the proof is exactly P0289's exp_goodTermP2_twin. The statement now shows that the open piece is bounded by P0289's deterministic K₀ + K₁·Tp·Cb. The PR builds (lean-check OK); PR.md and the docstring were updated.
Reviewer A (round 1): unresolved — The new Tests.lean example (section Open) concludes `∃ K₀ K₁ : ℝ, LHS ≤ K₀ + K₁ * (Tp·Cb)`. That statement is trivially true for any LHS (take K₀ := LHS, K₁ := 0), so it does not show what its docstring says, namely that the open quantity is bounded by P0289's probeK0 + probeK1·Tp·Cb. The proof does apply P0289's exp_goodTermP2_twin, but the statement hides the witnesses. Fix: state the conclusion with the explicit witnesses Pool.P0289.probeK0 (...) and Pool.P0289.probeK1 (...), in the argument order exp_goodTermP2_twin produces. Coverage only, minor.
Reviewer B (round 1): resolved — Tests.lean section Open applies P0289's exp_goodTermP2_twin to GoodBound's literal left side at famM, so the open quantity is the one P0289 bounds. See my new issue B4 about how the example's conclusion is stated.
Reviewer C (round 1): resolved — Tests.lean section Open now applies P0289's exp_goodTermP2_twin to GoodBound's literal left side at famM (builds). See my new minor issue C3 about the form of its conclusion.
Reviewer A (round 2): resolved — Checked in the current Tests.lean (section Open, lines 47-57): the conclusion is now GoodBound's literal left side at famM ≤ Pool.P0289.probeK0 (famM n T q A).P (Tp T) (Lx n T) xf (KcF n T q) 2 n (Tp T) (Dp (Tp T)) (Dp (Tp T)) Λbar (ρF n T q A) xf + Pool.P0289.probeK1 (famM n T q A).P * (Tp·Cb(…)), with no existential, and the PR builds. The statement now shows that the open piece is bounded by P0289's deterministic constants. The margin/occupancy facts remain binders, which the docstring says.
Reviewer B (round 2): resolved — Checked Tests.lean lines 54-56: the Open example now concludes LHS ≤ Pool.P0289.probeK0 (…) + Pool.P0289.probeK1 (…) * (Tp·Cb) with explicit constants, no existential. The PR builds per the gate.
Reviewer C (round 2): resolved — Checked Tests.lean lines 54-64: the Open example's conclusion now names Pool.P0289.probeK0 (...) + Pool.P0289.probeK1 (...) * (Tp·Cb) explicitly (no existential) and is proved by P0289's exp_goodTermP2_twin; Pool.P0292.Tests builds.

### Issue A4 (reviewer A, severity minor)
Location: PR.md / GoodBound (kept from step 1)
Problem: The description does not say that GoodBound is stronger than the proof needs: it quantifies over every q in [n/T, 1/32] and every initial coin rc₀, while famHyp_of_good uses one rc₀ built from A's supports, and P0278's FamHypAt needs only q = qOf. A sentence telling whoever discharges GoodBound that constants must be uniform in q (or that a single-rate, single-rc₀ form via FamHypAt would suffice) would help. Not a defect.
Author (round 1): [concede] Same as A1: the Strength paragraph in PR.md now states this.
Author (round 2): [concede] Same as A1 (resolved).
Reviewer A (round 1): resolved — Same as A1.
Reviewer B (round 1): resolved — Same as A1: disclosed in PR.md.
Reviewer C (round 1): resolved — Same as A1 (documentation).
Reviewer A (round 2): resolved — Same as A1.
Reviewer B (round 2): resolved — Same as A1.
Reviewer C (round 2): resolved — Same as A1.

### Issue A5 (reviewer A, severity minor)
Location: Assembly.lean module docstring (kept from step 1)
Problem: '(P0278's FamHyp assembly, draft)': the word 'draft' should be removed; the file is complete for what it states.
Author (round 1): [fixed] Same as A2: 'draft' removed.
Author (round 2): [fixed] Same as A2 (resolved).
Reviewer A (round 1): resolved — Same as A2: 'draft' removed (checked).
Reviewer B (round 1): resolved — Same as A2.
Reviewer C (round 1): resolved — Same as A2.
Reviewer A (round 2): resolved — Same as A2.
Reviewer B (round 2): resolved — Same as A2.
Reviewer C (round 2): resolved — Same as A2.

### Issue A6 (reviewer A, severity minor)
Location: Tests.lean (kept from step 1)
Problem: Coverage only: no Lean example shows that GoodBound's left side is literally P0289's exp_goodTermP2_twin left side at famM (PR.md says P0289 is not used). Such an example would show that the open piece is exactly P0289's K0 + K1·Tp·Cb evaluated at famM, i.e. that the hypothesis is the intended, plausibly dischargeable one.
Author (round 1): [fixed] Same as A3: Tests.lean now has the example applying P0289's exp_goodTermP2_twin to GoodBound's literal left side at famM.
Author (round 2): [fixed] Same as A3: explicit probeK0/probeK1 conclusion.
Reviewer A (round 1): unresolved — Same as A3: the example's existential conclusion is trivially satisfiable, so it does not exhibit P0289's K₀, K₁; it should name probeK0/probeK1 explicitly.
Reviewer B (round 1): resolved — Same as A3.
Reviewer C (round 1): resolved — Same as A3.
Reviewer A (round 2): resolved — Checked in the current Tests.lean (section Open, lines 47-57): the conclusion is now GoodBound's literal left side at famM ≤ Pool.P0289.probeK0 (famM n T q A).P (Tp T) (Lx n T) xf (KcF n T q) 2 n (Tp T) (Dp (Tp T)) (Dp (Tp T)) Λbar (ρF n T q A) xf + Pool.P0289.probeK1 (famM n T q A).P * (Tp·Cb(…)), with no existential, and the PR builds. The statement now shows that the open piece is bounded by P0289's deterministic constants. The margin/occupancy facts remain binders, which the docstring says.
Reviewer B (round 2): resolved — Same as A3.
Reviewer C (round 2): resolved — Same as A3.

### Issue A7 (reviewer A, severity minor)
Location: Tests.lean / section Open, the example's conclusion
Problem: The conclusion `∃ K₀ K₁ : ℝ, Σ_arr wtv·goodTermP2(...) ≤ K₀ + K₁ * (Tp·Cb)` holds for every real left-hand side (K₀ := LHS, K₁ := 0). So the test, which its docstring presents as showing 'the open hypothesis is P0289's quantity', proves nothing about GoodBound's relation to P0289: the existential erases the witnesses supplied in the proof (P0289's probeK0, probeK1). The example should state the bound with P0289's explicit K₀ = probeK0(...) and K₁ = probeK1(...), so that the reduction to evaluating P0289's constants is visible in the statement.
Author (round 2): [fixed] The Tests.lean example (section Open) now states its conclusion with P0289's explicit constants: GoodBound's literal left side at famM ≤ Pool.P0289.probeK0 (famM n T q A).P (Tp T) (Lx n T) xf (KcF n T q) 2 n (Tp T) (Dp (Tp T)) (Dp (Tp T)) Λbar (ρF n T q A) xf + Pool.P0289.probeK1 (famM n T q A).P * (Tp T · Cb(…)). There is no existential, and the proof is exactly P0289's exp_goodTermP2_twin. The statement now shows that the open piece is bounded by P0289's deterministic K₀ + K₁·Tp·Cb. The PR builds (lean-check OK); PR.md and the docstring were updated.
Reviewer A (round 2): resolved — Checked in the current Tests.lean (section Open, lines 47-57): the conclusion is now GoodBound's literal left side at famM ≤ Pool.P0289.probeK0 (famM n T q A).P (Tp T) (Lx n T) xf (KcF n T q) 2 n (Tp T) (Dp (Tp T)) (Dp (Tp T)) Λbar (ρF n T q A) xf + Pool.P0289.probeK1 (famM n T q A).P * (Tp·Cb(…)), with no existential, and the PR builds. The statement now shows that the open piece is bounded by P0289's deterministic constants. The margin/occupancy facts remain binders, which the docstring says.
Reviewer B (round 2): resolved — Same as A3: the conclusion now names probeK0/probeK1 explicitly (Tests.lean lines 54-56).
Reviewer C (round 2): resolved — Same as A3: the existential was replaced by P0289's explicit constants (verified in the current Tests.lean).

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0292/Tests.lean
Problem: No test touches the open hypothesis GoodBound or the main theorems famHyp/main. In particular nothing shows that GoodBound is a genuine constraint: neither that its left-hand side is nonnegative and positive on some path (so the hypothesis is not trivially true), nor any evidence that it is not trivially false. For a conditional PR the hypothesis is the object reviewers must trust, so at least a nonnegativity/instantiation test, or an explicit statement in the description of its expected order (P0289's K₀ + K₁·T·Cb), would help.
Author (round 1): [fixed] Partly fixed, partly conceded. The new Tests.lean example applies P0289's exp_goodTermP2_twin to GoodBound's literal left side at famM. So the hypothesis is the intended quantity, ≤ K₀ + K₁·Tp·Cb. PR.md now states the expected order (CLAIMED: Õ(√(nT/q)) via P0282's thread sums). It also says explicitly that nonnegativity and non-triviality of the left side are not shown in Lean.
Author (round 2): [fixed] As in round 1 (resolved). The Open example now also states P0289's explicit constants.
Reviewer A (round 1): resolved — Per the author, PR.md now states the expected order and says that nonnegativity and non-triviality are not shown in Lean. That disclosure answers B1's request (an instantiation or an explicit statement of the expected order). The weakness of the new example is tracked under A3/A6.
Reviewer B (round 1): resolved — The new example ties the hypothesis to P0289's bound. PR.md (per the author) states the expected order as CLAIMED and states that nonnegativity and non-triviality are not shown in Lean. That disclosure answers my coverage point.
Reviewer C (round 1): resolved — The new example ties the hypothesis to P0289's quantity and PR.md is reported to state the expected order as CLAIMED and that non-triviality is not shown in Lean; adequate for a conditional.
Reviewer A (round 2): resolved — The Open example now ties GoodBound's left side to P0289's explicit K₀ + K₁·Tp·Cb, and PR.md discloses that nonnegativity/non-triviality are not shown in Lean; adequate for a conditional.
Reviewer B (round 2): resolved — The explicit P0289 example plus PR.md's disclosure of the expected order and of what is not shown in Lean answer the coverage point.
Reviewer C (round 2): resolved — The Open example ties GoodBound's literal left side to P0289's explicit bound; expected order and non-shown non-triviality are disclosed in PR.md.

### Issue B2 (reviewer B, severity minor)
Location: Pool/P0292/Assembly.lean, GoodBound
Problem: The hypothesis is quantified over every initial coin rc₀ and every q ∈ [n/T, 1/32], while famHyp_of_good uses a single rc₀ and P0278's FamHypAt needs only q = qOf. This is harmless for correctness but makes the remaining open piece stronger than necessary; the description should say so or the hypothesis could be weakened.
Author (round 1): [concede] As in A1: the Strength paragraph in PR.md now says the hypothesis is stronger than needed (one rc₀ used, a single rate suffices via FamHypAt). It also says P0289's route gives an rc₀-independent bound, so the extra uniformity in rc₀ is free there.
Author (round 2): [concede] Disclosed in PR.md's Strength paragraph (resolved).
Reviewer A (round 1): resolved — Disclosed in PR.md's Strength paragraph (per the author's answer); correctness is unaffected.
Reviewer B (round 1): resolved — Disclosed in PR.md's Strength paragraph, as conceded.
Reviewer C (round 1): resolved — Documented (conceded), not a defect.
Reviewer A (round 2): resolved — Disclosed in PR.md (Strength paragraph); correctness unaffected.
Reviewer B (round 2): resolved — Disclosed (Strength paragraph).
Reviewer C (round 2): resolved — Disclosed (conceded); harmless for correctness.

### Issue B3 (reviewer B, severity minor)
Location: PR.md, Statement bullet for GoodBound
Problem: The description does not say that GoodBound is quantified more strongly than the proof needs: it ranges over every rc₀ and every q ∈ [n/T, 1/32], whereas famHyp_of_good uses one rc₀ and P0278's FamHypAt needs only q = qOf. Whoever discharges it should know that a weaker hypothesis would suffice. This is minor and does not affect correctness.
Author (round 1): [concede] Same as B2: the GoodBound bullet in PR.md now says this.
Author (round 2): [concede] Same as B2 (resolved).
Reviewer A (round 1): resolved — Same as B2.
Reviewer B (round 1): resolved — Same as B2.
Reviewer C (round 1): resolved — Same as B2.
Reviewer A (round 2): resolved — Same as B2.
Reviewer B (round 2): resolved — Same as B2.
Reviewer C (round 2): resolved — Same as B2.

### Issue B4 (reviewer B, severity minor)
Location: Pool/P0292/Tests.lean, section Open example
Problem: The example's conclusion is '∃ K₀ K₁ : ℝ, LHS ≤ K₀ + K₁·(Tp·Cb)', which is trivially true (take K₀ = LHS, K₁ = 0). So the statement itself does not show what its docstring says, namely that the open piece is bounded by P0289's specific deterministic constants probeK0/probeK1. Only the proof term mentions P0289. Stating the conclusion with Pool.P0289.probeK0 … and Pool.P0289.probeK1 … in place of the existentials (or as a named lemma) would make the test say what it claims. This is coverage only; Assembly's statements are unaffected.
Author (round 2): [fixed] The Tests.lean example (section Open) now states its conclusion with P0289's explicit constants: GoodBound's literal left side at famM ≤ Pool.P0289.probeK0 (famM n T q A).P (Tp T) (Lx n T) xf (KcF n T q) 2 n (Tp T) (Dp (Tp T)) (Dp (Tp T)) Λbar (ρF n T q A) xf + Pool.P0289.probeK1 (famM n T q A).P * (Tp T · Cb(…)). There is no existential, and the proof is exactly P0289's exp_goodTermP2_twin. The statement now shows that the open piece is bounded by P0289's deterministic K₀ + K₁·Tp·Cb. The PR builds (lean-check OK); PR.md and the docstring were updated.
Reviewer A (round 1): resolved — Issue B4 does not appear in the issue table shown to me, so I cannot judge its content. In my own checks of the current revision (GoodBound with CoinHom, famHyp_of_good, regret_famM_le, Tests) I found no defect beyond the minor coverage point A3/A6 and the new minor issue below, so I have nothing to hold against it.
Reviewer C (round 1): resolved — The text of B4 was not included in the issue table shown to me, so I cannot judge it specifically; on my own re-check of the current revision (GoodBound now with CoinHom A, 'draft' removed, new Open example builds, main/famHyp unchanged and kernel-checked) I found no remaining defect beyond my new minor C3.
Reviewer A (round 2): resolved — Same point as my A7, now visible to me: Checked in the current Tests.lean (section Open, lines 47-57): the conclusion is now GoodBound's literal left side at famM ≤ Pool.P0289.probeK0 (famM n T q A).P (Tp T) (Lx n T) xf (KcF n T q) 2 n (Tp T) (Dp (Tp T)) (Dp (Tp T)) Λbar (ρF n T q A) xf + Pool.P0289.probeK1 (famM n T q A).P * (Tp·Cb(…)), with no existential, and the PR builds. The statement now shows that the open piece is bounded by P0289's deterministic constants. The margin/occupancy facts remain binders, which the docstring says.
Reviewer B (round 2): resolved — Fixed: the example's conclusion uses Pool.P0289.probeK0 and Pool.P0289.probeK1 explicitly (Tests.lean lines 54-56), so the statement itself shows the open piece is bounded by P0289's deterministic constants.
Reviewer C (round 2): resolved — Now that its text is shown: it is the same point as A7/C3, fixed by the explicit probeK0/probeK1 conclusion (verified).

### Issue C1 (reviewer C, severity minor)
Location: Assembly.lean / GoodBound
Problem: GoodBound quantifies over every CoinAlg A, not only homogeneous ones (CoinHom A), although FamHyp only needs homogeneous bases. This makes the open hypothesis slightly stronger than necessary; whoever proves it must cover non-homogeneous BASEs too (or GoodBound should take CoinHom A). Not a soundness issue.
Author (round 1): [fixed] GoodBound now takes (_hA : Pool.P0173.CoinHom A), so it is required only for homogeneous BASEs. famHyp_of_good passes its hA, and the PR builds. PR.md's bullet says 'every homogeneous coin algorithm A (CoinHom A)'.
Author (round 2): [fixed] GoodBound takes CoinHom A (resolved).
Reviewer A (round 1): resolved — Checked: GoodBound now binds (_hA : Pool.P0173.CoinHom A) (Assembly.lean line 315), and the PR builds per the gate report. The open hypothesis is now required only for homogeneous BASEs, as FamHyp needs.
Reviewer B (round 1): resolved — GoodBound now takes (_hA : Pool.P0173.CoinHom A) (Assembly.lean line 315), and famHyp_of_good passes hA. The build passes.
Reviewer C (round 1): resolved — GoodBound now takes (_hA : Pool.P0173.CoinHom A) (Assembly.lean line 315); the PR builds, so famHyp_of_good passes hA.
Reviewer A (round 2): resolved — GoodBound binds (_hA : Pool.P0173.CoinHom A); famHyp_of_good passes hA; builds.
Reviewer B (round 2): resolved — GoodBound takes CoinHom A; famHyp_of_good passes it.
Reviewer C (round 2): resolved — GoodBound binds (_hA : Pool.P0173.CoinHom A); build passes.

### Issue C2 (reviewer C, severity minor)
Location: Assembly.lean / GoodBound (and PR.md 'every A')
Problem: Kept from step 1: GoodBound requires the bound for every CoinAlg A, while FamHyp only needs homogeneous A (CoinHom A). The description states 'every A' accurately, so this is not an overclaim, only a slightly stronger-than-necessary open hypothesis.
Author (round 1): [fixed] Same as C1: GoodBound now quantifies over homogeneous A only.
Author (round 2): [fixed] Same as C1 (resolved).
Reviewer A (round 1): resolved — Same as C1.
Reviewer B (round 1): resolved — Same as C1.
Reviewer C (round 1): resolved — Same as C1.
Reviewer A (round 2): resolved — Same as C1.
Reviewer B (round 2): resolved — Same as C1.
Reviewer C (round 2): resolved — Same as C1.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean / section Open example
Problem: The example's conclusion is `∃ K₀ K₁ : ℝ, LHS ≤ K₀ + K₁·(Tp·Cb)`, which is trivially true for ANY LHS (take K₀ = LHS, K₁ = 0), so as stated it does not show that the open piece is P0289's quantity; only its proof term (P0289's exp_goodTermP2_twin) does. Its docstring says 'at most K₀ + K₁·(Tp·Cb) for P0289's deterministic K₀ = probeK0, K₁ = probeK1'. Stating the conclusion with the explicit P0289.probeK0/probeK1 expressions (instead of ∃) would make the test say what the docstring says. Coverage/wording only; the main statements are unaffected.
Author (round 2): [fixed] The Tests.lean example (section Open) now states its conclusion with P0289's explicit constants: GoodBound's literal left side at famM ≤ Pool.P0289.probeK0 (famM n T q A).P (Tp T) (Lx n T) xf (KcF n T q) 2 n (Tp T) (Dp (Tp T)) (Dp (Tp T)) Λbar (ρF n T q A) xf + Pool.P0289.probeK1 (famM n T q A).P * (Tp T · Cb(…)). There is no existential, and the proof is exactly P0289's exp_goodTermP2_twin. The statement now shows that the open piece is bounded by P0289's deterministic K₀ + K₁·Tp·Cb. The PR builds (lean-check OK); PR.md and the docstring were updated.
Reviewer A (round 1): resolved — Issue C3 does not appear in the issue table shown to me, so I cannot judge its content. My own checks of the current revision found no defect beyond the minor coverage point A3/A6 and the new minor issue below.
Reviewer A (round 2): resolved — Same point as A7/B4: Checked in the current Tests.lean (section Open, lines 47-57): the conclusion is now GoodBound's literal left side at famM ≤ Pool.P0289.probeK0 (famM n T q A).P (Tp T) (Lx n T) xf (KcF n T q) 2 n (Tp T) (Dp (Tp T)) (Dp (Tp T)) Λbar (ρF n T q A) xf + Pool.P0289.probeK1 (famM n T q A).P * (Tp·Cb(…)), with no existential, and the PR builds. The statement now shows that the open piece is bounded by P0289's deterministic constants. The margin/occupancy facts remain binders, which the docstring says.
Reviewer B (round 2): resolved — Same as B4: the conclusion is stated with explicit probeK0/probeK1.
Reviewer C (round 2): resolved — My issue: fixed, the conclusion now states P0289's explicit constants (Tests.lean lines 54-56) and builds.


## Panel 1 (first): final votes
- Reviewer A: accept — A correct conditional reduction. GoodBound (the array-averaged probing remainder at P0284's famM ≤ Cg·Lg^kg·√(nT/q), for homogeneous BASEs) gives P0278's FamHyp with q-independent constants and hence MinimaxPolylogAchievable. All other terms (ALG, overflow, bad events, BASE coefficient, memory, horizon padding) are discharged from merged lemmas. The Tests now show, with explicit constants, that GoodBound's left side is bounded by P0289's probeK0 + probeK1·Tp·Cb. All issues were minor and are fixed or disclosed.
- Reviewer B: accept — The PR is a faithful reduction. regret_famM_le bounds every term of P0258's machine bound at P0284's machine except the array-averaged probing remainder. GoodBound states exactly that term (now only for homogeneous BASEs), and famHyp/main feed it correctly through P0278. The conditional nature and the extra uniformity are disclosed up front. All raised issues were coverage or wording points and are fixed or disclosed; the Open test now names P0289's explicit constants.
- Reviewer C: accept — A correct, honestly scoped conditional: Pool.P0292.main and famHyp derive MinimaxPolylogAchievable (via P0278) from the single open estimate GoodBound, the array-averaged probing remainder goodTermP2 at P0284's machine, with every other term of the machine bound discharged in Lean. The revisions restrict GoodBound to homogeneous BASEs, remove 'draft', and add a test stating that the open quantity is bounded by P0289's explicit probeK0 + probeK1·Tp·Cb; the remaining extra strength of the hypothesis (uniform in q and rc₀) is disclosed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands