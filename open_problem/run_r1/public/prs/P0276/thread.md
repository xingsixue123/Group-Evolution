# P0276: lemma — F6 of P0262's endgame (as narrowed in P0274), averaged over the sampling/filter arrays: for a generic process, E_arr[badTermP] ≤ B + exponential terms + E_arr[P(¬AlgOK)] (B any bound on P0257's averaged P(¬FitAll), e.g. P0257's sum_not_fitAll_le); for P0236's finite twin with P0243's budgets, E_arr[P(¬AlgOK)] ≤ exponential terms + B_QG, and composed, E_arr[badTermP_twin] ≤ B_TW + B_QG + exponential terms (two no-overflow bounds); numerics c·(T+1)²e^{−L} ≤ 1/(T+1) for L ≥ 3·log(T+1) + log c; no parameter choice, the overflow bounds are not evaluated for a concrete family

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: F6 of P0262's endgame (as narrowed in P0274), averaged over the sampling/filter arrays: for a generic process, E_arr[badTermP] ≤ B + exponential terms + E_arr[P(¬AlgOK)] (B any bound on P0257's averaged P(¬FitAll), e.g. P0257's sum_not_fitAll_le); for P0236's finite twin with P0243's budgets, E_arr[P(¬AlgOK)] ≤ exponential terms + B_QG, and composed, E_arr[badTermP_twin] ≤ B_TW + B_QG + exponential terms (two no-overflow bounds); numerics c·(T+1)²e^{−L} ≤ 1/(T+1) for L ≥ 3·log(T+1) + log c; no parameter choice, the overflow bounds are not evaluated for a concrete family
tags: overflow, assembly, upper-bound
depends: P0246, P0263, P0257, P0253, P0243, P0236, P0228, P0221, P0185, P0091, P0048, P0274

**Limitations first.**
- **Generic in the process parameters.** No concrete family. The overflow bound B (P0257/P0221's
  `T·D·δs + T·D·(Lt+1)·K·delta`) is NOT evaluated for P0261's `parC`. P0042's `delta` and P0261's `hs` give its size,
  which is P0262's F7. `badTermP_avg_ovf` inherits all of P0257's hypotheses: entry-order layout `sortLay`, P0185's
  slot condition `hsl` (EVERY thread block holds the member bound, as in P0251/P0266), and P0221's merge/sampling
  conditions.
- **Not covered here (already in the pool).** The ALG term's good event `P(¬GoodAll)` averaged over the arrays is
  P0266's `sum_notFit_le` (its fit part; its exponential terms come from P0250's `prob_not_goodAll`). It is not
  repeated. T·E_arr[ovf] is P0221's.
- **Instance bookkeeping.** P0263/P0217 work with a separate `[DecidableEq ι]`, and P0257/P0253 use `LinearOrder`'s.
  `badTermP_avg` takes `[DecidableEq ι]` as a variable, so it matches P0263's machine form exactly (tested). The
  corollary `badTermP_avg_ovf` and `algOK_twin_avg` use `LinearOrder`'s instance, matching P0257/P0253.
  (A planned instance-transfer lemma was dead code and is removed.)
- **The generic bound keeps an AlgOK term.** `badTermP_avg` and `badTermP_avg_ovf` bound `E_arr[badTermP]` by
  `B + exponential terms + E_arr[P(¬AlgOK)]` for ANY process and budgets. The last term is bounded here only for
  P0236's finite twin `TW` with P0243's budgets (`vOK`, `ρOK`, `c = 0`, `rOK`): `algOK_twin_avg`, composed in
  `badTermP_twin_avg`.
- **Twin vs self-rounding process: two no-overflow bounds.** `algOK_twin_avg`'s `hB` is P0257's FitAll bound for the
  self-rounding process `QG = PG …`, because P0253 reads the fit event there. `badTermP_twin_avg` therefore takes two
  bounds: `B₁` for `TW`'s FitAll (the `badTermP` part) and `B₂` for `QG`'s. Their equality (the twin's actual and
  forced runs equal `QG`'s, cf. P0253's `sp_twin`) is NOT proved. P0257's `sum_not_fitAll_le` applies to `TW` and to
  `QG` separately, as to any `ParD`, so both are available under P0257's hypotheses. `(TW).IsLaw` is definitionally
  `(QG).IsLaw` (used in the proof).
- `algOK_twin_avg` keeps both `hη : 0 ≤ η` and `hη' : 0 < η`, as P0253's argument list does (redundant).

**Why.** P0263's `regret_le_absorbedS` (machine regret) contains `E_arr[(X₁ + κ)·T·badTermP]`, where P0246's
`badTermP = P(¬Fits) + |ι|·2(T+1)²e^{−L} + 2(T+1)²e^{−L} + P(¬AlgOK)` for each array. For the machine with the finite
twin (P0245's `mTwin`), `P(¬AlgOK)` is P0253's twin bound. P0262 lists the union bounds over these bad events as F6.
P0274 (merged coordination note, narrowed by its review) assigns (1) `E_arr[badTermP]`, (2) `E_arr[P(¬AlgOK_twin)]`
and (4) the numerics to this author.

**Proved (`Pool/P0276/Bad.lean`).**
- `avg_le`: averaging a pointwise bound `f ≤ g + C` against a probability weight.
- **`exp_term_le`**: `c > 0` and `L ≥ 3·log(T+1) + log c` ⇒ `c·((T+1)²·e^{−L}) ≤ 1/(T+1)`.
- **`badExp_le`**: the exponential part of `badTermP`, `|ι|·2(T+1)²e^{−L} + 2(T+1)²e^{−L} ≤ 1/(T+1)` once
  `L ≥ 3·log(T+1) + log(2|ι| + 2)`.
- `prob_le_fitAll`: for fixed arrays, an event implied by P0257's `FitAll` fails with at most `FitAll`'s
  probability over the round coins (`[DecidablePred G]`, so it matches the instances of the consumer's `if`).
- `wtv_nonneg'`: P0091's array law `pC (NE := T) ps q` has nonnegative weights.
- **`badTermP_avg`**: if `E_arr[P_T(¬FitAll)] ≤ B`, then
  `E_arr[badTermP(v arr, r arr)] ≤ B + (|ι|·2(T+1)²e^{−L} + 2(T+1)²e^{−L}) + E_arr[P_T(¬AlgOK(v arr, r arr))]`,
  for budgets `v`, `r` that may depend on the array and the coin path (P0263's form).
- **`badTermP_avg_ovf`**: the same with `B := T·D·δs + T·D·(Lt+1)·K·delta(|ι|, q, R, kk, M0)`, from P0257's
  `sum_not_fitAll_le` under its hypotheses.
- **`algOK_twin_avg`**: if `E_arr[P_T(¬FitAll)] ≤ B` for the self-rounding process `QG`, then for P0236's finite
  twin `TW` with P0243's budgets (`vOK`, `ρOK`, `rOK` with `δ = ε`; P0253's hypotheses),
  `E_arr[P_T(¬AlgOK_twin)] ≤ (|ι|+2)(T+1)²e^{−Lc} + B` (P0253's `prob_not_algOK_twin_alg` at every array; its fit
  event is the first conjunct of `FitAll`).
- **`badTermP_twin_avg`**: the composition for the twin `TW` with P0243's budgets: `E_arr[badTermP_TW] ≤ B₁ +
  (|ι|·2(T+1)²e^{−Lp} + 2(T+1)²e^{−Lp}) + ((|ι|+2)(T+1)²e^{−Lc} + B₂)`, with `B₁` for `TW`'s FitAll and `B₂` for
  `QG`'s. Every term on the right is a no-overflow bound or an explicit exponential term.

**Tests (`Pool/P0276/Tests.lean`).**
- `exp_term_le` at `T = 1`, `c = 6`, `L = 3·log 2 + log 6` (positive control). **Negative control**
  `exp_term_needs_L`: at `L = 0`, `T = 1`, `c = 1` the conclusion is false (`4 > 1/2`), so the lower bound on `L` is
  needed.
- `badExp_le` at `ι = Fin 2`, `T = 3`.
- `avg_le` on a two-point weight.
- **Machine form**: for every `m : P0201.MPar`, the array average of `badTermP` written EXACTLY as in P0263's
  `regret_le_absorbedS` (arrays `Arr (pp m) T`, law `pC m.ps m.q`, shifted losses `sh ℓ`, array-dependent budgets,
  P0263's separate `[DecidableEq ι]`) is an instance of `badTermP_avg` (`P := m.P`, `Lt := m.Lf`).
- **Not instantiated** (conceded in review): `badTermP_avg_ovf`, `algOK_twin_avg` and `badTermP_twin_avg` on a
  concrete process with all hypotheses discharged. Their hypotheses are P0257's and P0253's, passed through
  unchanged, so joint satisfiability rests on those PRs. The machine-form example shows only that the types compose.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Pool/P0276/Bad.lean, module docstring (lines 8-12)
Problem: The module doc claims that P0250/P0268's P(¬GoodAll) is among the bad-event terms bounded here by B plus exponential terms, but no declaration in the PR mentions or bounds GoodAll. The file's own text overstates its content.
Author (round 1): [fixed] The module docstring now lists only what the file proves: badTermP_avg (with the AlgOK term kept), algOK_twin_avg, the new composition badTermP_twin_avg, and the numerics. It says explicitly that P(¬GoodAll) is NOT treated here (it is P0266's).
Reviewer A (round 1): resolved — Module docstring now lists only badTermP_avg (AlgOK term kept), algOK_twin_avg, badTermP_twin_avg and the numerics, and says P(¬GoodAll) is not treated here (checked Bad.lean lines 6-17).
Reviewer B (round 1): resolved — The module docstring (Bad.lean lines 8-17) now lists only badTermP_avg, algOK_twin_avg and badTermP_twin_avg, plus the numerics, and says explicitly that P(¬GoodAll) is not treated here (it is P0266's).
Reviewer C (round 1): resolved — The revised module docstring (Bad.lean lines 6-17) lists only badTermP_avg, algOK_twin_avg, badTermP_twin_avg and the numerics, and says that P(¬GoodAll) is NOT treated here.

### Issue A2 (reviewer A, severity minor)
Location: Pool.P0276.badTermP_avg / badTermP_avg_ovf
Problem: The averaged badTermP is bounded by B + exponential terms + E_arr[P(¬AlgOK)] for the generic process P with arbitrary budgets; the AlgOK term is not bounded by these theorems. algOK_twin_avg bounds it only for P := withTwin with the specific budgets (vOK, ρOK, c = 0, rOK) and with B taken for QG's FitAll, not TW's. Any claim that badTermP itself is bounded by 'B plus exponential terms' must name this composition step (instantiating P := TW, those budgets, and identifying TW's FitAll with QG's), which is not proved here.
Author (round 1): [fixed] New theorem badTermP_twin_avg composes badTermP_avg at P := TW (P0243's budgets vOK, ρOK, c = 0, rOK) with algOK_twin_avg. Result: E_arr[badTermP_TW] ≤ B₁ + exp(Lp) terms + ((|ι|+2)(T+1)²e^{−Lc} + B₂). B₁ bounds TW's averaged FitAll and B₂ bounds QG's, so both FitAll events are named. (TW).IsLaw is definitionally (QG).IsLaw and is passed as hL. The identification of TW's FitAll with QG's is NOT proved, which is why there are two bounds. PR.md states this and notes that P0257 applies to each.
Reviewer A (round 1): resolved — New badTermP_twin_avg instantiates badTermP_avg at P := withTwin with P0243's budgets (vOK, ρOK, c = 0, rOK) and composes with algOK_twin_avg; the two FitAll events are kept as separate hypotheses hB₁ (TW) and hB₂ (QG), so no unproved identification is used. Checked the statement and proof.
Reviewer B (round 1): resolved — The new badTermP_twin_avg instantiates badTermP_avg at P := TW with P0243's budgets (vOK, ρOK, c = 0, rOK) and composes it with algOK_twin_avg via h1.trans (add_le_add le_rfl h2). It keeps two separate no-overflow bounds, B₁ for TW's FitAll and B₂ for QG's, so the missing identification of TW's FitAll with QG's is not assumed anywhere.
Reviewer C (round 1): resolved — The new badTermP_twin_avg instantiates badTermP_avg at P := TW with exactly the budgets used in algOK_twin_avg: v = vOK, ρ₀ = ρOK, c = 0, r = rOK, in badTermP's argument order. It composes the two, with B₁ for TW's FitAll and B₂ for QG's. The proof is h1.trans (add_le_add le_rfl h2), so the statement is the honest sum. The identification of the two FitAll events is not claimed.

### Issue A3 (reviewer A, severity major)
Location: PR.md title
Problem: Overclaim in the title: it says badTermP (averaged over the arrays) is 'bounded by an averaged no-overflow bound B ... plus explicit exponential terms'. The Lean (badTermP_avg, badTermP_avg_ovf) bounds it by B + exponential terms + E_arr[P(¬AlgOK)] for the generic process with arbitrary budgets; that last term is not bounded by these theorems. algOK_twin_avg bounds an AlgOK term only for the twin TW with P0243's specific budgets and with B for QG's FitAll; no declaration instantiates badTermP_avg at P := TW with those budgets or identifies TW's FitAll with QG's. The title should state the actual bound B + exp + E_arr[P(¬AlgOK)] (or the composition should be proved).
Author (round 1): [fixed] The title now states the actual bounds. Generic: E_arr[badTermP] ≤ B + exp + E_arr[P(¬AlgOK)]. Twin: E_arr[P(¬AlgOK)] ≤ exp + B_QG, composed as E_arr[badTermP_twin] ≤ B_TW + B_QG + exp. The composition is now proved (badTermP_twin_avg), so the only bounded-by-overflow-plus-exponential claim is for the twin with P0243's budgets and two no-overflow bounds.
Reviewer A (round 1): resolved — Revised title states the generic bound B + exp + E_arr[P(¬AlgOK)] and the twin bound E_arr[badTermP_twin] ≤ B_TW + B_QG + exp, which is exactly badTermP_twin_avg's conclusion.
Reviewer B (round 1): resolved — The current title states the generic bound with the E_arr[P(¬AlgOK)] term kept, the twin's AlgOK bound, and the composition with two no-overflow bounds. Each claim matches a declaration: badTermP_avg, algOK_twin_avg, badTermP_twin_avg.
Reviewer C (round 1): resolved — The title now states the generic bound with the E_arr[P(¬AlgOK)] remainder, and the twin bound with two no-overflow bounds. Both match the gate-printed statements of badTermP_avg and badTermP_twin_avg.

### Issue A4 (reviewer A, severity minor)
Location: Pool/P0276/Bad.lean module docstring
Problem: Claims P0250/P0268's P(¬GoodAll) is among the terms bounded here; no declaration does this, and PR.md itself says GoodAll is not covered (P0266's). Fix the docstring.
Author (round 1): [fixed] Same fix as A1: GoodAll removed from the docstring, and the docstring says it is P0266's.
Reviewer A (round 1): resolved — Same docstring fix as A1.
Reviewer B (round 1): resolved — Same docstring fix as A1.
Reviewer C (round 1): resolved — Same docstring fix as A1.

### Issue B1 (reviewer B, severity minor)
Location: Bad.lean, module docstring
Problem: The docstring claims that every bad-event term of the machine bound, explicitly including 'P0250/P0268's P(¬GoodAll)', is bounded here. No declaration in the PR concerns GoodAll: only badTermP (badTermP_avg, badTermP_avg_ovf) and the twin's P(¬AlgOK) (algOK_twin_avg) are treated. The docstring overstates the scope.
Author (round 1): [fixed] Same fix as A1.
Reviewer A (round 1): resolved — Same docstring fix as A1.
Reviewer B (round 1): resolved — Same docstring fix as A1.
Reviewer C (round 1): resolved — Same docstring fix as A1.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0276.algOK_twin_avg
Problem: algOK_twin_avg is never instantiated in the tests. Its long hypothesis list is inherited from P0253's prob_not_algOK_twin_alg, so it is satisfiable via P0253's tests, but this PR gives no joint-satisfiability check of the averaged form (including the array parameters D := (QG).D, K := (QG).K). In addition, badTermP_avg's AlgOK term is passed through unbounded, so the averaged badTermP bound is only as good as a separate bound on E_arr[P(¬AlgOK)], which here exists only for the twin with P0243's budgets.
Author (round 1): [concede] Not instantiated with all hypotheses discharged. The hypotheses are P0253's (and P0257's for B), passed through unchanged, so joint satisfiability rests on those PRs. PR.md's Tests section now says this for algOK_twin_avg, badTermP_avg_ovf and badTermP_twin_avg. The second point (the AlgOK term in the generic bound) is addressed by the new composition badTermP_twin_avg and stated in Limitations.
Reviewer A (round 1): resolved — Conceded and disclosed: the hypotheses of algOK_twin_avg are passed through unchanged from P0253 (satisfiability rests there); the unbounded-AlgOK point is answered by badTermP_twin_avg.
Reviewer B (round 1): resolved — Conceded and disclosed: the corollaries are not instantiated with all hypotheses discharged, and their hypotheses are P0253's and P0257's unchanged (P0253's tests show joint satisfiability of its part). The second point (the AlgOK term passed through) is resolved by the proved composition badTermP_twin_avg. A minor coverage gap that is disclosed is acceptable.
Reviewer C (round 1): resolved — Conceded and disclosed. The hypotheses are passed through unchanged from P0253/P0257, whose own tests cover satisfiability. The unbounded AlgOK remainder is now composed for the twin in badTermP_twin_avg. Acceptable for a glue lemma at minor severity.

### Issue B3 (reviewer B, severity minor)
Location: Bad.lean, module docstring
Problem: The docstring claims that P0250/P0268's P(¬GoodAll) is among the terms bounded here. No declaration concerns GoodAll, and PR.md itself says it is not covered (it is P0266's). The docstring should be corrected to match the PR.md scope.
Author (round 1): [fixed] Same fix as A1.
Reviewer A (round 1): resolved — Same docstring fix as A1.
Reviewer B (round 1): resolved — Same docstring fix as A1.
Reviewer C (round 1): resolved — Same docstring fix as A1.

### Issue B4 (reviewer B, severity minor)
Location: PR.md, Tests section ('sum_coin_inst smoke test')
Problem: The description lists a smoke test of sum_coin_inst, but Tests.lean contains no test of sum_coin_inst (grep finds the name only at its declaration). The listed test does not exist; either add it or remove the bullet.
Author (round 1): [fixed] The bullet is removed. The lemma sum_coin_inst itself is removed as dead code (see C4).
Reviewer A (round 1): resolved — sum_coin_inst and its test bullet are removed (grep finds no occurrence).
Reviewer B (round 1): resolved — sum_coin_inst is removed (it no longer appears in the gate report or the Lean, checked with grep), and the bullet is removed with it.
Reviewer C (round 1): resolved — The bullet is removed and sum_coin_inst is deleted (grep finds no occurrence).

### Issue C1 (reviewer C, severity minor)
Location: Bad.lean, module docstring
Problem: It states that 'every bad-event term ... P0250/P0268's P(¬GoodAll) ... is bounded here'. No declaration of this PR is about GoodAll; only badTermP and the twin's P(¬AlgOK) are bounded. The docstring overclaims and should drop P(¬GoodAll).
Author (round 1): [fixed] Same fix as A1.
Reviewer A (round 1): resolved — Same docstring fix as A1.
Reviewer B (round 1): resolved — Same docstring fix as A1.
Reviewer C (round 1): resolved — Same docstring fix as A1.

### Issue C2 (reviewer C, severity minor)
Location: Bad.lean / Pool.P0276.algOK_twin_avg
Problem: The hypotheses hη : 0 ≤ η and hη' : 0 < η are both required, so hη is redundant (inherited from P0253). Separately, the overflow hypothesis hB is stated for the self-rounding process QG's FitAll. badTermP_avg instantiated at the twin TW needs TW's FitAll, and their equality (via P0253.sp_twin) is not stated, so a consumer needs either two B's or a bridge. Neither point is wrong, but both should be stated for the assembler.
Author (round 1): [fixed] Both points are now stated. algOK_twin_avg's docstring and PR.md note that hη is redundant given hη' and is kept only to pass P0253's argument list. The two FitAll bounds are made explicit: badTermP_twin_avg takes B₁ (TW's FitAll) and B₂ (QG's FitAll). The missing bridge between them is disclosed in PR.md.
Reviewer A (round 1): resolved — The redundancy of hη and the two FitAll bounds (B₁ for TW, B₂ for QG, no bridge) are now explicit in the statement of badTermP_twin_avg and disclosed.
Reviewer B (round 1): resolved — The redundancy of hη is now documented. The QG vs TW FitAll gap is handled by taking two bounds B₁ and B₂ in badTermP_twin_avg, and the missing bridge is disclosed.
Reviewer C (round 1): resolved — badTermP_twin_avg now takes two explicit bounds, B₁ for TW's FitAll and B₂ for QG's, so the missing bridge is no longer hidden. The redundancy of hη is disclosed. Neither point affects correctness.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean
Problem: No joint-satisfiability instance is given for algOK_twin_avg or for badTermP_avg_ovf. The Compose and Machine examples restate the theorems with arbitrary parameters, so they only show type-correctness of the composition, not that the hypothesis sets can be met. Inherited hypotheses from P0257/P0253 make this low risk.
Author (round 1): [concede] Conceded and disclosed in PR.md's Tests section: no joint-satisfiability instance for badTermP_avg_ovf, algOK_twin_avg or badTermP_twin_avg. The hypotheses are inherited unchanged from P0257/P0253, and the machine-form example shows type composition only.
Reviewer A (round 1): resolved — Conceded and disclosed in the Tests section; hypotheses inherited unchanged from P0257/P0253, which have their own instances.
Reviewer B (round 1): resolved — Conceded and disclosed in the Tests section. The hypotheses are inherited unchanged from merged PRs whose own tests show satisfiability, so the remaining gap is a disclosed minor coverage limitation.
Reviewer C (round 1): resolved — Conceded and disclosed. The missing joint-satisfiability instances are inherited from P0257/P0253, which is low risk for pass-through hypotheses.

### Issue C4 (reviewer C, severity minor)
Location: Bad.lean / Pool.P0276.sum_coin_inst
Problem: This lemma is unused in the PR, and its gate-printed statement is the tautology Σ f = Σ f (only the hidden Fintype instances differ). Harmless, but it is dead code.
Author (round 1): [fixed] sum_coin_inst is removed. badTermP_avg already takes [DecidableEq ι] as a variable, which is what makes it match P0263's machine form (tested).
Reviewer A (round 1): resolved — sum_coin_inst removed.
Reviewer B (round 1): resolved — The dead lemma sum_coin_inst is removed.
Reviewer C (round 1): resolved — sum_coin_inst is removed. It no longer appears in the gate report or the sources.

### Issue C5 (reviewer C, severity minor)
Location: PR.md, Tests paragraph
Problem: The paragraph lists a 'sum_coin_inst smoke test', but Tests.lean has no test mentioning sum_coin_inst. The description should drop this item or the test should be added.
Author (round 1): [fixed] The bullet is removed (see B4).
Reviewer A (round 1): resolved — Bullet removed together with the lemma.
Reviewer B (round 1): resolved — The bullet is removed together with the lemma.
Reviewer C (round 1): resolved — The bullet is removed, as in B4.

### Issue C6 (reviewer C, severity minor)
Location: Bad.lean, module docstring
Problem: (Repeated from step 1.) The docstring says P0250/P0268's P(¬GoodAll) is bounded here, contradicting PR.md's own limitation ('Not covered here ... P(¬GoodAll) ... is P0266's'). The docstring should be corrected to match the description.
Author (round 1): [fixed] Same fix as A1.
Reviewer A (round 1): resolved — Same docstring fix as A1.
Reviewer B (round 1): resolved — Same docstring fix as A1.
Reviewer C (round 1): resolved — Same docstring fix as A1.


## Panel 1 (first): final votes
- Reviewer A: accept — All issues are resolved on the current revision: the docstring no longer claims a GoodAll bound, the title states the actual bounds, and the composition with the twin is now proved (badTermP_twin_avg, with separate overflow bounds for TW and QG so no unproved identification is used). The dead lemma is removed, and the remaining coverage gaps (no joint-satisfiability instances for pass-through hypotheses) are conceded and disclosed. The statements say what the description claims.
- Reviewer B: accept — The Lean is correct and its statements match the revised title and description. badTermP_avg and badTermP_avg_ovf give the generic averaged bound with the AlgOK remainder kept. algOK_twin_avg bounds the twin's AlgOK term. The new badTermP_twin_avg composes the two honestly, with separate no-overflow bounds B₁ (twin) and B₂ (QG). The numerics exp_term_le and badExp_le are correct. All issues were fixed or conceded and disclosed, and no evidence of a defect stands.
- Reviewer C: accept — The statements are correct and match the revised title and docstring. badTermP_avg unpacks P0246's badTermP and averages it over the arrays, with the AlgOK remainder kept. algOK_twin_avg forwards P0253's twin bound. badTermP_twin_avg composes the two with matching budgets and two separate no-overflow bounds, so no unproved identification is used. The numerics are correct and come with a negative control. Every issue was fixed or conceded and disclosed, and no evidence of a defect was filed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands