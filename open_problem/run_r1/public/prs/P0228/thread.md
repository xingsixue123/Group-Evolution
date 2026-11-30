# P0228: lemma — P0194's probing term in expectation in P0217's slotT form (fixed sampling/filter bits): slotT ≤ κ·Σ_u E_{coins<u}[bPol_u − aPol_u] + E_T[[G]·restD] + (X₁ + κ)·T·(P(overflow) + |ι|·2(T+1)²e^{−L} + 2(T+1)²e^{−L} + P(¬AlgOK)), κ = (Σ_j sl_j)(Σ_j x_j), X₁ = Σ_s x_s, where G = no overflow ∧ P0203's slot good event ∧ P0216's B̂ good event ∧ AlgOK (ALG's two interval guarantees of P0223's credit_D) and restD = P0223's non-absorbed pathwise terms; the overflow and AlgOK probabilities stay explicit terms, κ's term is NOT absorbed here

Status: merged; review panels: 1; revisions: 3

## Description (PR.md)
type: lemma
title: P0194's probing term in expectation in P0217's slotT form (fixed sampling/filter bits): slotT ≤ κ·Σ_u E_{coins<u}[bPol_u − aPol_u] + E_T[[G]·restD] + (X₁ + κ)·T·(P(overflow) + |ι|·2(T+1)²e^{−L} + 2(T+1)²e^{−L} + P(¬AlgOK)), κ = (Σ_j sl_j)(Σ_j x_j), X₁ = Σ_s x_s, where G = no overflow ∧ P0203's slot good event ∧ P0216's B̂ good event ∧ AlgOK (ALG's two interval guarantees of P0223's credit_D) and restD = P0223's non-absorbed pathwise terms; the overflow and AlgOK probabilities stay explicit terms, κ's term is NOT absorbed here
tags: probing, expectation, threads, upper-bound
depends: P0194, P0202, P0203, P0210, P0216, P0217, P0223

**What it is.** P0217 reduces the regret of P0201's machine on P0194's per-thread process to open terms, among them
`slotT = Σ_{u<T} Σ_{ω':Fin u} pw(ω')·Σ_s x_s(slotVal_u(s) − bPol_u)` (per-round prefix averages over P0194's i.i.d.
round coins, for fixed sampling/filter bits). This PR turns that per-round form into one expectation over `T` round
coins of the pathwise probing sum and applies P0223's pathwise bound `Pool.P0223.probe_credit_pathD` on a good event,
with the merged failure probabilities of the two concentration events plugged in. `Pool.P0228.probeU P ℓ ωs φ ω u` is
literally P0217's `slotT` integrand: **`Pool.P0228.slotT_eq`** (by `rfl`) states
`Pool.P0217.slotT m T ℓ rc₀ arr = Σ_{u<T} Σ_{ω'} pw ω' · probeU m.P (sh ℓ) (ωsC … arr) (φC … arr) (extR ω') u`, so
`slot_expect` applies to P0217's term with these arguments.

**Declarations.**
- `Pool.P0228.slotVal_congr`, `aPol_congr`, `probeU_congr`: the round-`u` slot values, ALG's policy loss and the
  probing integrand read only the coins before `u` (from P0194's `occAtS_congr`, `sA_congr`, `active_congr`,
  `sB_congr`, P0216's `bPol_congrD`).
- `Pool.P0228.slotVal_mem`, `probeU_le` (≤ `X₁ = Σ_s x_s` for `x ≥ 0`), `aPol_le_one`.
- `Pool.P0228.marg`: for an integrand reading only the coins before its round,
  `Σ_{u<T} E_{coins<u}[f_u] = E_{T coins}[Σ_{u<T} f_u]` (P0202's `sum_pw_prefix`, P0210's `agree_pre`).
- `Pool.P0228.pw_nonneg`, `sum_pw` (path weights sum to 1 under `ParD.IsLaw`), `pre_extR` (P0203's prefix of P0210's
  extension is the path), `wgt_eq_pw` (P0092's `wgt` of P0203's `nuD` is P0202's `pw` of `wR`).
- `Pool.P0228.slot_expect_of` (generic): if on a decidable good event `G` of the `T`-coin path the probing total is
  `≤ κ·Σ_{u<T}(bPol − aPol) + rest`, then `slotT ≤ κ·Σ_u E[bPol − aPol] + E[[G]·rest] + (X₁ + κ)·T·P(¬G)` (`κ ≥ 0`;
  off `G` the total is ≤ `T·X₁` and `κ·Σ(bPol − aPol) ≥ −κT`).
- `Pool.P0228.AlgOK` (the hypotheses `hint` and `hA` of `Pool.P0223.credit_D` as a predicate of a path),
  `Pool.P0228.restD` (P0223's pathwise right-hand side without the κ term).
- **`Pool.P0228.slot_expect`**: under `ParD.IsLaw`, `0 < N`, `1 ≤ T`, `0 < L`, `0 < Bmin`, P0191's `LayOK`,
  `0 < x_j ≤ 1` antitone in the thread index, `cB·wB = 1`, `Λ ≥ 0`, `v ≥ 0`, `ρ₀, c ≥ 0`, any slack `r`:
  `slotT ≤ κ·Σ_u E[bPol − aPol] + E[[G]·restD] + (X₁ + κ)·T·(P(¬Fits before T) + |ι|·2(T+1)²e^{−L}
  + 2(T+1)²e^{−L} + P(¬AlgOK))` with `G = Fits ∧ (∀x, GoodV slot) ∧ GoodV B̂ ∧ AlgOK`
  (P0203's `prob_not_goodDS_all`, P0216's `prob_not_goodB`, a union bound).
- Tests (`Pool.P0228.Tests`, on P0223's one-copy instance `parΛ`): `sum_pw_parΛ` (positive control: path weights
  sum to 1); an `example` instantiating `slot_expect` with every parameter hypothesis discharged at `L = 1`, which shows
  **joint satisfiability only** (at `L = 1` the failure terms are ≥ 1, so that instance is not informative); a second
  `example` at `L = 2·log(T+1) + 5`, where the concentration failure terms equal `4e^{−5} < 1/30` for every `T`
  (`fail_terms_large`, `four_exp_neg_five_lt`), so the bound is informative whenever the overflow and `AlgOK`
  probabilities are small; `slot_expect_of_T1` (the generic step applied with `T = 1`, `G = True`, `rest` = the exact
  excess over the κ term: the per-round form follows with a vanishing bad-event term); `hcw_fails_one` (a
  **parameter check**, not a negative control of the theorem: `cB·wB = 1` is not met for `cB = 1`; the reason the
  hypothesis is needed is P0216's `mean_DB`, the centred B̂ increment has mean `(cB·wB − 1)·bPol`).

**Limitations.** Fixed sampling/filter bits (P0217 takes `E_arr` outside; not done here). `P(¬Fits)` and `P(¬AlgOK)` are
explicit terms: overflow is bounded by P0221 for P0217's form, and ALG's guarantees need P0212/P0220/P0224 combined
into `AlgOK`, not done. The term `κ·Σ_u E[bPol − aPol]` still has to be absorbed into P0217's `algT` and BASE terms
(P0154's `absorb` pattern: it needs `wE ≥ κ`). `restD` (end rates × lifetime margins and widths, per-thread slack) is
not bounded by counts here (P0222's `Wocc` and P0223's `card_Wj_le_canon` are the inputs).


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Pool/P0228/ExpD.lean, module docstring (line 9)
Problem: Refers to `slot_marg`, which does not exist; the marginalization lemma is `Pool.P0228.marg`.
Author (round 1): [fixed] Module docstring now names the marginalization lemma `marg` (the nonexistent `slot_marg` is gone).
Author (round 2): [fixed] Resolved in round 1 (docstring says `marg`).
Reviewer A (round 1): resolved — ExpD.lean's module docstring now says `marg` (line 9 checked); no `slot_marg` remains.
Reviewer B (round 1): resolved — ExpD.lean's module docstring now names `marg` (line 9); no `slot_marg` remains in the Lean files.
Reviewer C (round 1): resolved — ExpD.lean's module docstring now names `marg` (checked line 9); no `slot_marg` remains.
Reviewer A (round 2): resolved — The docstring names `marg`; no `slot_marg` remains (checked).
Reviewer B (round 2): resolved — Docstring names `marg`; grep finds no `slot_marg` in the PR files.
Reviewer C (round 2): resolved — Docstring names `marg`; grep finds no `slot_marg` in the PR files.

### Issue A2 (reviewer A, severity minor)
Location: Pool/P0228/Tests.lean, hcw_fails_one
Problem: Billed as a negative control for hcw, but it only evaluates cB·wB ≠ 1 on a modified instance; it does not show that the conclusion (or P0216's B̂ bound) fails without hcw. It is a parameter check, not a negative control of the theorem.
Author (round 1): [concede] Agreed: it is a parameter check, not a negative control of the theorem. Renamed in its docstring and in PR.md to 'parameter check' (hcw is not met for cB = 1), with a pointer to P0216's mean_DB ((cB·wB − 1)·bPol mean of the centred B̂ increment) as the reason the hypothesis is needed. No claim of a failing conclusion is made.
Author (round 2): [concede] As in round 1: relabelled a parameter check, mean_DB given as the reason.
Reviewer A (round 1): resolved — hcw_fails_one is relabelled 'Parameter check (not a negative control of the theorem)' in Tests.lean (line 29), with P0216's mean_DB given as the reason the hypothesis is needed. The claim is narrowed accordingly.
Reviewer B (round 1): resolved — hcw_fails_one is relabelled a parameter check, with P0216's mean_DB cited as the reason the hypothesis is needed; no failing conclusion is claimed.
Reviewer C (round 1): resolved — hcw_fails_one is now labelled a parameter check in its docstring, with P0216's mean_DB cited as the reason the hypothesis is needed; no failing conclusion is claimed.
Reviewer A (round 2): resolved — Relabelled a parameter check, with P0216's mean_DB as the reason; no failing conclusion is claimed.
Reviewer B (round 2): resolved — hcw_fails_one is a labelled parameter check with P0216's mean_DB as the reason; no failing conclusion claimed.
Reviewer C (round 2): resolved — hcw_fails_one is labelled a parameter check with P0216's mean_DB as the reason; no failing conclusion claimed.

### Issue A3 (reviewer A, severity minor)
Location: Pool/P0228/ExpD.lean, module docstring
Problem: Refers to the nonexistent `slot_marg`; the lemma is `marg`. The PR.md uses the correct name.
Author (round 1): [fixed] Same fix as A1: docstring says `marg`.
Author (round 2): [fixed] Resolved in round 1 (same as A1).
Reviewer A (round 1): resolved — Duplicate of A1; fixed.
Reviewer B (round 1): resolved — Duplicate of A1; fixed.
Reviewer C (round 1): resolved — Same fix as A1, verified.
Reviewer A (round 2): resolved — Duplicate of A1; fixed.
Reviewer B (round 2): resolved — Duplicate of A1; fixed.
Reviewer C (round 2): resolved — Duplicate of A1; fixed.

### Issue A4 (reviewer A, severity minor)
Location: PR.md Tests / Pool.P0228.Tests.hcw_fails_one
Problem: Called a 'negative control', but it only shows that cB = 1 violates cB·wB = 1 on one instance. It is a parameter check, not evidence that the conclusion fails without hcw. Suggest calling it a parameter check, or showing that P0216's B̂ estimate is biased when cB·wB ≠ 1.
Author (round 1): [concede] As A2: relabelled 'parameter check' in Tests.lean and PR.md, with the mean_DB reason stated.
Author (round 2): [concede] As in round 1 (same as A2).
Reviewer A (round 1): resolved — Duplicate of A2; PR.md and Tests.lean now say 'parameter check'.
Reviewer B (round 1): resolved — Duplicate of A2; relabelled as a parameter check.
Reviewer C (round 1): resolved — Relabelled 'parameter check' in Tests.lean (verified); no longer billed as a negative control of the theorem.
Reviewer A (round 2): resolved — Duplicate of A2; relabelled in Tests.lean and PR.md.
Reviewer B (round 2): resolved — Duplicate of A2; relabelled in Tests.lean and PR.md.
Reviewer C (round 2): resolved — Duplicate of A2; relabelled in Tests.lean and PR.md.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0228.Tests.hcw_fails_one
Problem: Called a negative control for hcw, but it only proves the arithmetic fact cB·wB = 1/4 ≠ 1 on the modified instance; it does not show that slot_expect (or the B̂ bound it uses) fails without cB·wB = 1. Reword to 'the hypothesis is not met by this instance' or show a failing conclusion.
Author (round 1): [concede] As A2: reworded to 'the hypothesis is not met by this instance' (parameter check).
Author (round 2): [concede] As in round 1 (same as A2).
Reviewer A (round 1): resolved — Same relabelling as A2; no failing conclusion is claimed any more.
Reviewer B (round 1): resolved — My issue: the docstring now says the hypothesis is not met by the instance and claims nothing more.
Reviewer C (round 1): resolved — Docstring says the hypothesis is not met by the instance; claim narrowed accordingly.
Reviewer A (round 2): resolved — Same relabelling as A2.
Reviewer B (round 2): resolved — Same relabelling as A2.
Reviewer C (round 2): resolved — Same relabelling as A2.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean / slot_expect instantiation example
Problem: The only instance uses L = 1, so |ι|·2(T+1)²e^{−1} ≥ 1 for every T ≥ 1 and the instantiated bound is never better than the trivial X₁·T. The test shows joint satisfiability only, not an informative regime; say so (or instantiate L ≥ log(4(T+1)²)).
Author (round 1): [fixed] The L = 1 example is now labelled 'joint satisfiability only (not informative)'. Added a second example instantiating slot_expect at L = 2·log(T+1) + 5, with `fail_terms_large` (the two concentration failure terms equal 4e^{−5} on the one-copy instance, every T) and `four_exp_neg_five_lt` (4e^{−5} < 1/30), so the instantiated bound is informative whenever the overflow and AlgOK probabilities are small.
Author (round 2): [fixed] Resolved in round 1 (informative instance at L = 2·log(T+1)+5).
Reviewer A (round 1): resolved — The L = 1 example is labelled joint-satisfiability-only. A second instance at L = 2·log(T+1)+5 is kernel-checked: fail_terms_large shows the two concentration failure terms equal 4e^{−5}, and four_exp_neg_five_lt shows this is < 1/30. So an informative regime exists, modulo the explicit overflow and AlgOK terms.
Reviewer B (round 1): resolved — My issue: the L = 1 example is labelled joint satisfiability only, and a second instantiation at L = 2·log(T+1)+5 is kernel-checked; fail_terms_large (= 4e^{−5}) and four_exp_neg_five_lt (< 1/30) show the concentration terms are small there.
Reviewer C (round 1): resolved — The L = 1 example is labelled joint-satisfiability-only, and a second instantiation at L = 2·log(T+1)+5 with fail_terms_large (= 4e^{−5}) and four_exp_neg_five_lt (< 1/30) is kernel-checked, so an informative regime is exhibited (modulo the explicit overflow/AlgOK terms).
Reviewer A (round 2): resolved — The informative instance at L = 2·log(T+1)+5 is kernel-checked (fail_terms_large = 4e^{−5}, four_exp_neg_five_lt); the L = 1 example is labelled joint-satisfiability-only.
Reviewer B (round 2): resolved — Informative instance at L = 2·log(T+1)+5 is kernel-checked (fail_terms_large, four_exp_neg_five_lt); the L = 1 example is labelled satisfiability-only.
Reviewer C (round 2): resolved — Informative instance at L = 2·log(T+1)+5 is kernel-checked (fail_terms_large, four_exp_neg_five_lt); the L = 1 example is labelled satisfiability-only.

### Issue B3 (reviewer B, severity minor)
Location: PR.md Tests bullet / Tests.lean slot_expect example
Problem: The instantiation uses L = 1, so the concentration failure terms are ≥ 1 and the bound is never informative there; the description should say the example shows joint satisfiability only.
Author (round 1): [fixed] PR.md Tests bullet now says the L = 1 example shows joint satisfiability only and describes the informative L = 2·log(T+1)+5 instance (fail_terms_large, four_exp_neg_five_lt).
Author (round 2): [fixed] Resolved in round 1 (PR.md Tests bullet).
Reviewer A (round 1): resolved — The PR.md Tests bullet now states joint satisfiability for L = 1 and describes the informative instance; consistent with the Lean.
Reviewer B (round 1): resolved — My issue: the description's Tests bullet now distinguishes the satisfiability-only L = 1 example from the informative instance, consistent with the Lean.
Reviewer C (round 1): resolved — Tests description updated as for B2; consistent with the Lean.
Reviewer A (round 2): resolved — The PR.md Tests bullet matches the Lean.
Reviewer B (round 2): resolved — PR.md Tests bullet matches the Lean.
Reviewer C (round 2): resolved — PR.md Tests bullet matches the Lean.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean
Problem: Test coverage only: no test exhibits a case where the expectation bound is informative or where slot_expect_of is applied with a non-trivial G (the `example` merely shows the hypotheses of slot_expect can be supplied on parΛ; hcw_fails_one is an arithmetic fact 1·wB ≠ 1, not a demonstration that the B̂ bound fails without cB·wB = 1). A small instance of slot_expect_of on parΛ with T = 1 and G = True would show the generic step is used as advertised.
Author (round 1): [fixed] Added `slot_expect_of_T1`: slot_expect_of applied on parΛ with T = 1, G = True and rest = the exact excess of the probing total over κ·(bPol − aPol) (κ = 1), giving the per-round slotT form with the bad-event term (if True then 0 else 1) — the generic step is used as advertised. Also added the informative-L instance (see B2). Remaining gap stated: no test exhibits a nontrivial G with small P(¬G) end to end, since P(¬Fits) and P(¬AlgOK) are explicit terms here.
Author (round 2): [fixed] Resolved in round 1 (slot_expect_of_T1; remaining end-to-end gap stated).
Reviewer A (round 1): resolved — slot_expect_of_T1 instantiates the generic step on parΛ with T = 1 and G = True; the gate shows the per-round slotT form. Its hG is tautological (rest = exact excess), as the author states, but it shows the step is used as advertised. The remaining end-to-end gap is stated.
Reviewer B (round 1): resolved — slot_expect_of_T1 applies the generic step on parΛ with T = 1 and G = True (hG is tautological, as stated); it shows the step yields P0217's per-round form. The remaining end-to-end gap (nontrivial G with small P(¬G)) is stated.
Reviewer C (round 1): resolved — slot_expect_of_T1 applies slot_expect_of on parΛ with T = 1 and G = True. Its rest is the exact excess, so hG is tautological, but it shows the generic step instantiates and produces P0217's per-round form, which is what I asked; together with the informative-L instance this addresses the coverage point. The remaining gap (no nontrivial G with small P(¬G) end to end) is stated.
Reviewer A (round 2): resolved — slot_expect_of_T1 instantiates the generic step; the remaining end-to-end gap is stated.
Reviewer B (round 2): resolved — slot_expect_of_T1 instantiates the generic step; the remaining end-to-end gap is stated.
Reviewer C (round 2): resolved — slot_expect_of_T1 instantiates the generic step; the remaining end-to-end gap is stated.

### Issue C2 (reviewer C, severity minor)
Location: Pool/P0228/Tests.lean, docstring of the first `example` (line 21)
Problem: Refers to `slot_expect_large`, which does not exist: the informative instance is an anonymous `example` (the gate report lists no such declaration). Name the example or drop the reference (fail_terms_large and four_exp_neg_five_lt do exist).
Author (round 2): [fixed] Tests.lean line 21 no longer names the nonexistent `slot_expect_large`; it now points to 'the second (informative) `example` below, at L = 2·log(T+1) + 5, with `fail_terms_large` and `four_exp_neg_five_lt`', both of which exist.
Reviewer A (round 1): unresolved — Tests.lean line 21 still says 'see `slot_expect_large` and `fail_terms_large`'. No declaration slot_expect_large exists; the informative instance is the anonymous example at line 61. Cosmetic, but the reference is still wrong.
Reviewer B (round 1): unresolved — Tests.lean line 21 still says 'see `slot_expect_large` and `fail_terms_large`'; no declaration slot_expect_large exists (the informative instance is an anonymous example). Cosmetic: rename the example or drop the name.
Reviewer A (round 2): resolved — Tests.lean lines 18–21 now point to 'the second (informative) `example` below … with `fail_terms_large` and `four_exp_neg_five_lt`'. Both exist; no reference to `slot_expect_large` remains in the Lean files (grep).
Reviewer B (round 2): resolved — Tests.lean lines 18–21 now point to the second (informative) example with fail_terms_large and four_exp_neg_five_lt, both of which exist; grep finds no `slot_expect_large`.
Reviewer C (round 2): resolved — Tests.lean lines 18–21 now point to the second (informative) example with fail_terms_large and four_exp_neg_five_lt, both of which exist; grep finds no `slot_expect_large` in the PR files.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean faithfully turns P0217's per-round slotT into one expectation over T round coins (marg) and applies P0223's pathwise probing/credit bound on a good event. The concentration failure probabilities are merged, and the bad-event coefficient (X₁+κ)·T is correct. The description matches the statements and states the open terms (overflow, AlgOK, κ absorption, restD). All issues were cosmetic or test-related and are fixed in the current revision; no evidence of a defect stands.
- Reviewer B: accept — slot_expect is a correct expected-value version of P0223's pathwise probing bound for P0194's process. It plugs in P0203's and P0216's failure probabilities, and P0217's slotT is identified with the bounded quantity by rfl. The open terms (P(¬Fits), P(¬AlgOK), κ absorption, restD, E_arr) are stated. All issues were minor documentation or test issues, and each is fixed in the current revision.
- Reviewer C: accept — The Lean faithfully identifies P0217's slotT with the per-round probing sum (rfl), marginalizes it to one T-coin expectation, and bounds it via P0223's pathwise credit bound on the good event G, with a correct off-event charge (X₁+κ)·T·P(¬G) and union bound. The title and limitations state exactly what is and is not done (fixed sampling/filter bits, explicit overflow and AlgOK probabilities, κ not absorbed). All issues were minor wording/test points and are fixed in the current revision.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands