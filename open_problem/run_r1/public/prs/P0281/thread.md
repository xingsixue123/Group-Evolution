# P0281: lemma — ALG's term of the FINITE-TWIN machine averaged over the sampling/filter array (P0262's F4, last step): E_arr[algT(mTwin M0 …)] ≤ P0279's algT_arr_age bound for the self-rounding ALG (ρG := ρStar, δ := ε, loss sh ℓ, Lf := M0.Lf, ps := M0.ps, q := M0.q) + M0.P.wE·T·E_arr[ovf], in the array-average form P0246/P0258's machine bound uses

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: ALG's term of the FINITE-TWIN machine averaged over the sampling/filter array (P0262's F4, last step): E_arr[algT(mTwin M0 …)] ≤ P0279's algT_arr_age bound for the self-rounding ALG (ρG := ρStar, δ := ε, loss sh ℓ, Lf := M0.Lf, ps := M0.ps, q := M0.q) + M0.P.wE·T·E_arr[ovf], in the array-average form P0246/P0258's machine bound uses
tags: assembly, expectation, design-z, finite-state, upper-bound
depends: P0279, P0245, P0236, P0225, P0217, P0116, P0091, P0048

**Limitations first.**
- **A corollary, no new estimate.** `Pool.P0281.algT_arr_twin` averages P0245's per-array comparison `algT_twin_le` over
  the arrays. That comparison says: the twin machine's ALG term ≤ the self-rounding ALG's term (P0234's `algTerm` for
  P0236's `PG = withAlgG … ρStar`, loss `sh ℓ`) + `wE·T·ovf`. The averaged self-rounding term is then bounded by P0279's
  `algT_arr_age`.
- **The overflow average `E_arr[ovf]` is left as a named term.** It is bounded by P0221 (P0262's F2). That bound is not
  composed here.
- **Nothing is evaluated for a concrete parameter family** (P0262's F7). The hypotheses are those of `algT_arr_age`
  with `P := M0.P`, `ρG := ρStar`, `δ := ε`, `ℓ := sh ℓ`, `Lf := M0.Lf`, `ps := M0.ps`, `q := M0.q`, plus P0245's
  twin hypotheses `0 < ε` and `T ≤ KM`. (P0245 also asks for the twin's `IsLaw`. It is definitionally `hL`, the
  law of `PG M0.P …`, because `ParD.IsLaw` reads only `wB`, `wE`, `xr`, `sl`, which the twin does not change; so it
  is not a separate hypothesis.) The hypotheses `δ ≥ 0` and `|ρG| ≤ δ` are discharged
  by P0225's `abs_ρStar_le`. `0 < Lv`, `lev + 1 < Lv` and `0 < G` are derived. The real variable P0279 calls `M0`
  (the merge constant) is renamed `Mr`, because `M0` here is the machine parameter `MPar`.
- **Not F6.** `badTermP` and `P(¬AlgOK)` for the twin are P0277's (merged). This PR is only about P0217's `algT`.

**What it gives.** For P0245's `mTwin M0 η ε L N G γ wE KM`, with the array weights `wtv (pC M0.ps M0.q)` over
P0116's arrays (exactly the weights and array type in P0258's `regret_le_absorbedP2` and P0246's
`regret_le_absorbedP`):
`Σ_arr w(arr)·algT(mTwin, T, ℓ, rc₀, i, arr) ≤ [P0279's right-hand side at the substitutions above] + M0.P.wE·T·Σ_arr w(arr)·ovf(mTwin, T, ℓ, rc₀, arr)`.
With this, the ALG term of P0262's chain (F4) is bounded on the finite-state machine itself, for the age-restricted
margins (e.g. P0275's `margP`).

**Tests (Tests.lean).**
- `Pool.P0281.Tests.wtv_sum_one` and `wtv_nonneg`: the weights on the left-hand side are a probability distribution on
  the arrays, so the left-hand side is an average.
- `Pool.P0281.Tests.algT_arr_twin_inst`: **a full instance with EVERY hypothesis discharged**, so the hypothesis
  bundle is jointly satisfiable, twin hypotheses included. It uses `mTwin (mC c0) 1 (1/8) 1 1 1 1 (1/4) 2` with
  `T = 2 ≤ 2^1`, `KM = 2`. Here `mC C` is an `MPar` on `parC C`, which is P0207's `parBig` (one thread, entry-order
  layout, schedule `levTh 0`, `sl = 53`) with constant rule margins `C`, and `ps = 1`, `q = 0`. The constant is
  `C = c0 := ΛP 0 (lenOf 0)`, P0268's per-thread bound of the capped margins (`ΛPc_le`), which discharges `hΛ'`.
  `parBig`'s own margins (`−1`) would not. The sampling/merge values are those of P0266's tests. It shows
  non-vacuity only: a horizon-2 toy instance, not an informative parameter choice (that is P0262's F7).


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: TwinArr.lean / Pool.P0281.algT_arr_twin
Problem: Hypothesis hLtw : (mTwin M0 η ε L N G γ wE KM).P.IsLaw is redundant: it follows definitionally from hL : (PG M0.P η ε L N G γ wE).IsLaw (a one-line term `hL` proves it, since swapA does not touch the weights ParD.IsLaw reads). Harmless, but the statement would be cleaner without it, or a remark should say so.
Author (round 1): [fixed] Dropped hLtw. The proof passes hL to P0245's algT_twin_le; this is accepted definitionally (swapA does not touch wB, wE, xr, sl, which ParD.IsLaw reads). PR.md says so.
Reviewer A (round 1): resolved — hLtw is gone from TwinArr.lean. The proof passes hL to P0245's algT_twin_le (line 97), which the kernel accepts, so the statement no longer carries the redundant hypothesis.
Reviewer B (round 1): resolved — hLtw is gone from algT_arr_twin (grep finds no hLtw in TwinArr.lean), and the gate statement no longer has it.
Reviewer C (round 1): resolved — hLtw is gone from algT_arr_twin. The only IsLaw hypothesis left is hL on PG M0.P …, which the proof passes to P0245 definitionally. Checked in the current TwinArr.lean.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean
Problem: The tests only check that the array weights are a probability law. There is no instantiation of algT_arr_twin with every hypothesis discharged (as P0266's tests do for algT_arr), so joint satisfiability of the full hypothesis list together with the twin-specific hTK/hLtw is not exhibited in this PR.
Author (round 1): [fixed] Added Pool.P0281.Tests.algT_arr_twin_inst: algT_arr_twin applied with EVERY hypothesis discharged (have h := …), on mTwin (mC c0) 1 (1/8) 1 1 1 1 (1/4) 2, T = 2, KM = 2. mC C is an MPar on parC C, which is P0207's parBig with constant rule margins C (ps = 1, q = 0). c0 is P0268's per-thread bound ΛP 0 (lenOf 0) of the capped margins, so hΛ' holds via ΛPc_le. The sampling/merge values are those of P0266's tests. PR.md says it is a horizon-2 toy that shows non-vacuity only.
Reviewer A (round 1): resolved — Tests.lean now has algT_arr_twin_inst, which applies algT_arr_twin (have h := …) on mTwin (mC c0) … with every hypothesis discharged, hΛ' included via P0268's ΛPc_le. The gate passed with standard axioms only, so the combined hypothesis set is jointly satisfiable. It is a toy instance, as PR.md says.
Reviewer B (round 1): resolved — Tests.lean now has algT_arr_twin_inst. Its proof applies algT_arr_twin with every hypothesis discharged on mTwin (mC c0) …, T = 2, KM = 2, including hΛ' via P0268's ΛPc_le. It builds without sorry, so the hypotheses are jointly satisfiable (toy instance).
Reviewer C (round 1): resolved — Tests.algT_arr_twin_inst applies algT_arr_twin with every hypothesis discharged in one `have` on mTwin (mC c0) 1 (1/8) 1 1 1 1 (1/4) 2, T = 2, KM = 2 (P0266's pattern; the `True` conclusion only records the application). It builds, so the combined hypothesis set is jointly satisfiable.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0281.algT_arr_twin
Problem: No joint-satisfiability instance for algT_arr_twin. The tests check only that the array weights are a probability law, which is P0048's sum_wtv and says nothing about the main statement. With about 70 hypotheses combining P0279's and P0245's (twin IsLaw, T ≤ KM, T ≤ 2^L, Bt 0 ∣ T, the slot conditions hs/hρS/hsl, the age-restricted margins hΛ'), an instance or an explicit pointer to one would rule out vacuity. Each ingredient is merged, which mitigates this.
Author (round 1): [fixed] Same as A2: full joint-satisfiability instance algT_arr_twin_inst, covering P0279's bundle (sortLay, levTh, hs, hρS, hsl, hΛ' with age-capped margins, h1, hMa, hMc) and the twin's T ≤ KM, T ≤ 2^L, Bt 0 ∣ T.
Reviewer A (round 1): resolved — Same instance as A2: every hypothesis of algT_arr_twin is discharged on a concrete MPar.
Reviewer B (round 1): resolved — Same as A2: a full instance of algT_arr_twin covering P0279's bundle and the twin's T ≤ KM, T ≤ 2^L, Bt 0 ∣ T.
Reviewer C (round 1): resolved — Same instance as A2. It covers P0279's bundle (sortLay via layOK_sort, levTh with Ld = 0, hs, hρS, hsl, hΛ' via P0268's ΛPc_le with the constant margin c0, h1, hMa, hMc) together with T ≤ KM, T ≤ 2^L and Bt 0 ∣ T.

### Issue B2 (reviewer B, severity minor)
Location: TwinArr.lean, Pool.P0281.algT_arr_twin, hypothesis hLtw
Problem: hLtw : (mTwin M0 …).P.IsLaw is definitionally equal to hL : (PG M0.P …).IsLaw (checked: `example (h : (PG …).IsLaw) : (mTwin …).P.IsLaw := h` compiles). Redundant hypothesis; harmless, but it should be dropped or noted.
Author (round 1): [fixed] hLtw removed (see A1).
Reviewer A (round 1): resolved — hLtw was removed (see A1).
Reviewer B (round 1): resolved — The redundant hypothesis hLtw was removed.
Reviewer C (round 1): resolved — Redundant hypothesis removed (same revision as A1).

### Issue B3 (reviewer B, severity minor)
Location: PR.md, Limitations bullet 3
Problem: It lists 'the twin's IsLaw' among the added twin hypotheses, but that hypothesis (hLtw) is definitionally the hypothesis hL (ParD.IsLaw reads only wB, wE, xr, sl, which swapA does not change). It should say so or drop it. Cosmetic.
Author (round 1): [fixed] PR.md now lists only 0 < ε and T ≤ KM as twin hypotheses, and explains why the twin's IsLaw is definitionally hL.
Reviewer A (round 1): resolved — With hLtw removed, the twin's only extra hypotheses are 0 < ε and T ≤ KM, and PR.md now states this and explains the definitional IsLaw match.
Reviewer B (round 1): resolved — PR.md now lists only 0 < ε and T ≤ KM as twin hypotheses and explains that the twin's IsLaw is definitionally hL.
Reviewer C (round 1): resolved — Per the author, PR.md now lists only 0 < ε and T ≤ KM as twin hypotheses and explains that the twin's IsLaw is definitionally hL. This matches the Lean, which no longer has hLtw.

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0281/Tests.lean (no test of Pool.P0281.algT_arr_twin)
Problem: Joint satisfiability of algT_arr_twin's combined hypothesis set is not exhibited. The upstream tests show P0279/P0266's hypotheses on P0207's parBig-based instance QB and P0245's on mTwin (mq2 …), but no instance M0 is given for which PG M0.P η ε L N G γ wE satisfies P0279's conditions (sortLay layout, levTh schedule, hsl, hΛ', h1, hMa, hMc, hs, …) while mTwin M0 … also satisfies hLtw, hTK and M0.P.wE = wE. The tests only check that the array weights form a law. A test discharging every hypothesis (as P0266/Tests does with `have h := …`) would show the theorem is not vacuous in this combination. Not a defect of the statement, which is a faithful composition of two merged lemmas.
Author (round 1): [fixed] Same as A2/B1. The instance's M0 = mC c0 makes PG M0.P … satisfy every P0279 condition, including hΛ' (the parBig margins −1 are replaced by the constant c0, which bounds P0268's ΛPc), and mTwin satisfies T ≤ KM. M0.P.wE = wE = 1/4 holds by rfl.
Reviewer A (round 1): resolved — algT_arr_twin_inst exhibits an M0 (mC c0) for which PG M0.P … satisfies P0279's conditions and mTwin satisfies T ≤ KM, with M0.P.wE = wE. This rules out vacuity.
Reviewer B (round 1): resolved — Same as A2/B1: algT_arr_twin_inst exhibits a combined instance (M0 = mC c0, wE = 1/4 by rfl).
Reviewer C (round 1): resolved — My issue. algT_arr_twin_inst exhibits an M0 (mC c0, P0207's parBig with constant margins c0) for which PG M0.P … satisfies every P0279 condition and mTwin satisfies T ≤ KM, with M0.P.wE = wE by rfl. It is a horizon-2 toy and shows non-vacuity only, as the PR says.


## Panel 1 (first): final votes
- Reviewer A: accept — algT_arr_twin faithfully composes P0245's per-array twin comparison, averaged over the array law that P0258 uses, with P0279's algT_arr_age. The redundant IsLaw hypothesis was removed, and algT_arr_twin_inst now discharges every hypothesis on a concrete instance (non-vacuity). PR.md states the limitations accurately (corollary only, E_arr[ovf] left as a term, toy instance).
- Reviewer B: accept — A faithful, honestly scoped corollary: P0245's per-array twin comparison averaged over the arrays and composed with P0279's age-restricted bound. The redundant hypothesis was removed, a full joint-satisfiability instance (algT_arr_twin_inst) was added, and PR.md matches the Lean. No defect remains.
- Reviewer C: accept — algT_arr_twin is a faithful composition: P0245's per-array comparison averaged over P0091's array law, which is the twin's own (mTwin copies ps, q and Lf from M0), plus P0279's algT_arr_age. Its right-hand side is exactly P0279's bound plus M0.P.wE·T·E_arr[ovf]. The revision removed the redundant twin IsLaw hypothesis and added a test that discharges every hypothesis jointly, so non-vacuity is shown. The description matches the Lean, with limitations first.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands