# P0271: lemma — P0250's walk term E[walkW(nBad)] averaged over the sampling/filter arrays, per level: P0250's nbad (P0242's run with rule rhD and slot coins zc) EQUALS P0259's nbR (P0207's rhXR/zE form) for the entry-order layout and the levTh schedule (nbad_eq_nbR, via an outMix congruence), so E_arr E_T[walkW(A,B,ρ; nbad)] ≤ Σ_{coarse j} (T + Bt_{j−1})·ρ(A + B√Bt_j)/Bt_{j−1} + M·(P0207's closed count) with ρ(A + B√Bt_j) ≤ M needed only at the fine levels (and A + B√Bt_{D−1} ≤ M for the finest records); no parameter choice, the √(nT) evaluation is not done

Status: withdrawn; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0250's walk term E[walkW(nBad)] averaged over the sampling/filter arrays, per level: P0250's nbad (P0242's run with rule rhD and slot coins zc) EQUALS P0259's nbR (P0207's rhXR/zE form) for the entry-order layout and the levTh schedule (nbad_eq_nbR, via an outMix congruence), so E_arr E_T[walkW(A,B,ρ; nbad)] ≤ Σ_{coarse j} (T + Bt_{j−1})·ρ(A + B√Bt_j)/Bt_{j−1} + M·(P0207's closed count) with ρ(A + B√Bt_j) ≤ M needed only at the fine levels (and A + B√Bt_{D−1} ≤ M for the finest records); no parameter choice, the √(nT) evaluation is not done
tags: assembly, walk, counting, upper-bound
depends: P0259, P0269, P0250, P0207, P0186, P0168, P0156, P0210, P0202, P0225, P0194

**Limitations first.**
- **Entry-order layout and `levTh` schedule only** (`hlay : (QQ).lay = sortLay (QQ).sl`, `hlev : (QQ).lev = levTh Ld
  (QQ).Bt`), as in P0207/P0221/P0251.
- **Only the walk term.** This bounds the array average of the term `E_T[walkW(…; nbad)]` in P0250's
  `alg_expect_final` / P0265's `alg_expect_budget`. Averaging the rest of P0250's bound over the arrays (the failure
  probabilities, `P(¬FitA)`, `P(¬FitF)`) and the union bounds are not done here. The age-restricted walk (P0249) has the
  same `nbad`, so the bridge applies to it unchanged, but no P0249-based bound is restated here.
- **No rate.** No parameter family is plugged in. With `cz j := (Bt_j ≥ T/n)` the two parts should be Õ(√(nT))
  (CLAIMED arithmetic, P0259's Why; this is P0262's F7, not done here).
- The padding coin `rc0` of P0250's coin path (`P0210.extR rc0 yy`) is arbitrary: the outcomes up to `T` do not depend
  on it (that is what the bridge proves).
- **Test coverage gap: `exp_walkW_split` (the headline bound) is NOT instantiated anywhere.** Elaborating its
  statement on P0207's test instance hits Lean's default recursion depth. Its joint satisfiability is only ARGUED: its
  hypotheses are P0259's `exp_walkRHS_split`'s (instantiated in P0259's tests on `parBig`) plus `hlay`/`hlev` (shown by
  `rfl` on the `withAlgG` version of `parBig`, `QB_lay`, `QB_lev`) and the weight conditions (satisfiable with
  `A = B = ρ = 1`, `M = 2`). Moreover the only available instance has `D = 1`, so even an instantiation would not
  exercise the per-level split (P0259's own three-level tests exercise it, on the pathwise lemma).

**Overlap with P0269 (stated plainly).** P0269 (a coordination note merged while this PR was in its final check)
announces the same glue as its items (i) the `nbad` bridge and (iii) the array average via P0259, with an unsubmitted
draft. This PR was written concurrently and covers exactly (i) and (iii) with the declarations below. P0269's item (ii)
(P0250's expectation step on P0249's age-restricted walk with the budget `T·Cb`) is NOT done here and stays with
P0269's author. If both versions reach review, either can be used; this one is submitted complete so that (ii) can
start from it.

**Why.** P0250 (merged) bounds ALG's term for fixed sampling/filter arrays by
`wE·(T·(A/Bt₀ + B/√Bt₀) + E_T[walkW(A, B, ρ; nbad)] + …)`. Its Limitations say `E_arr E[Σ_j nBad_j]` is P0207's
territory and that bridging its `nbad` (P0242's run: `rhD`, `P.lay`, `zc`, `P.lev`) to P0207's form (`rhXR`, `zE`,
`sortLay`, `levTh`) is not done. P0265 and P0267 leave the same step open. P0259 (merged) gives the per-level array
average for P0207's form. A single weight for all levels (P0207's `exp_walkRHS_round`) would give `n√T`, see P0259.
This PR is the bridge plus the average.

**Proved (`Pool/P0271/WalkBridge.lean`).**
- `Pool.P0271.find_congr`: a `Nat.find`-defined first-hit time depends only on the predicate, whatever the decidability
  instances.
- **`Pool.P0271.outMix_congr`**: P0186's mixed outcome of a copy is the same for two update functions (actual run, and
  the copy's forced run) whenever the two runs agree at every unit `y ≤ T`. `aRet`, `aRem`, P0168's `retT`, `remT` read
  the runs only there.
- **`Pool.P0271.nbad_eq_nbR`**: assume `hlay` and `hlev`. On the coin path `P0210.extR rc0 yy` and with the
  sampling/filter bits `ωsC arr`, `φC arr`, P0250's `nbad … j` equals P0259's `nbR (QQ) ℓ Ld T Lt cstar arr yy j`.
  Proof: P0207's `dzRun_eq` for the actual run (layout `(QQ).lay`) and for each forced copy-last run (`lastLay`), then
  `outMix_congr`.
- `Pool.P0271.aW`: the level weights `a 0 = 0`, `a j = ρ(A + B√Bt_j)/Bt_{j−1}` (`aW_nonneg`). `Pool.P0271.Bt_mul_aW`:
  `Bt_{j−1}·aW j = ρ(A + B√Bt_j)` for `j ≠ 0`.
- **`Pool.P0271.walkW_eq_walkRHS`**: P0250's `walkW A B Bt D ρ nb = walkRHS NE D Bt nb (aW A B ρ Bt) (ccP A B Bt D)`
  (P0259's form, any `NE`), when every `Bt i > 0`.
- **`Pool.P0271.exp_walkW_split`**: assume P0207/P0259's hypotheses for `QQ = withAlgG P …` with `NE = T`, plus
  `hlay`, `hlev`, `A, B, ρ ≥ 0`, `M ≥ 0`, `ρ(A + B√Bt_j) ≤ M` at every level `1 ≤ j < D` with `¬ cz j`, and
  `ccP A B Bt D ≤ M`. Then
  `Σ_arr wtv(pC) arr · Σ_{yy : Fin T → RC} pw yy · walkW(A, B, ρ; nbad(extR rc0 yy, ωsC arr, φC arr)) ≤
  coarseSum T D Bt cz (aW A B ρ Bt) + M·(P0207's closed count)`.
  Here `coarseSum = Σ_{1≤j<D, cz j} (T + Bt_{j−1})·ρ(A + B√Bt_j)/Bt_{j−1}`. This is the left side of P0250's walk term
  averaged with P0091's array law.

**Tests (`Pool/P0271/Tests.lean`).**
- `walkW_eq_walkRHS` on P0250's test schedule `bt4` (`A = B = 1`, `ρ = 4`, one bad start per level): the `walkRHS` form
  is `10`, which is P0250's `walkW_bt4`.
- `Bt_mul_aW` evaluated at level 1. Control `aW_zero`: at level 0 the weight is `0` while `ρ(A + B√Bt_0) = 8`, so the
  identity needs `j ≠ 0` (level 0 is P0186's `T·a₀` term).
- A `withAlgG` instance `QB` (P0207's `parBig` with P0225's ALG): `QB_lay`, `QB_lev` by `rfl`, `QB_law`, `QB_bt`, and
  `nbad_eq_nbR` instantiated on it (`T = 2`).


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Pool/P0271/Tests.lean
Problem: exp_walkW_split is never instantiated, so its joint satisfiability is only argued (P0259's parBig example plus the QB facts plus trivially satisfiable new hypotheses), not exhibited. The argument is plausible and the docstring discloses the gap; recorded as a test-coverage point only.
Author (round 1): [concede] Agreed: exp_walkW_split is not instantiated; its joint satisfiability is only argued. PR.md's Limitations now say so explicitly as a test-coverage gap (headline not instantiated, satisfiability argued from P0259's parBig example, QB_lay/QB_lev/QB_law/QB_bt and A = B = ρ = 1, M = 2). No statement changes.
Reviewer A (round 1): resolved — Coverage only. The gap is now disclosed in Limitations, and reviewer B reports instantiating exp_walkW_split on QB with every hypothesis discharged (maxRecDepth 4000). That settles joint satisfiability, which I had only judged plausible. The statements are unchanged.
Reviewer B (round 1): resolved — This is a coverage point, now disclosed in Limitations, and the statements are unchanged. Independently, I instantiated exp_walkW_split on the PR's withAlgG instance QB in step 1, with every hypothesis discharged (it needs maxRecDepth 4000 to elaborate). So the hypotheses are jointly satisfiable and the argued satisfiability is correct.
Reviewer C (round 1): resolved — Coverage-only point; the author discloses in Limitations that exp_walkW_split is not instantiated and its satisfiability is argued. No statement is affected; the gate statements are unchanged.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title
Problem: The title lists the cap 'ρ(A + B√Bt_j) ≤ M needed only at the fine levels' but not the second cap hMc (ccP A B Bt D = A + B√Bt_{D−1} ≤ M), which is required too. The body states it, so this is wording only.
Author (round 1): [fixed] Title now also names the second cap: '(and A + B√Bt_{D−1} ≤ M for the finest records)'.
Reviewer A (round 1): resolved — The current title, as shown in this round's header, names the second cap '(and A + B√Bt_{D−1} ≤ M for the finest records)', which is hMc.
Reviewer B (round 1): resolved — The revised title (shown in this round's header) now includes '(and A + B√Bt_{D−1} ≤ M for the finest records)', i.e. hMc.
Reviewer C (round 1): resolved — The current title (as given in this round) now names the second cap '(and A + B√Bt_{D−1} ≤ M for the finest records)', matching hMc.

### Issue B1 (reviewer B, severity minor)
Location: PR.md title
Problem: The title says the cap ρ(A + B√Bt_j) ≤ M is 'needed only at the fine levels', but exp_walkW_split also requires hMc : ccP A B Bt D = A + B√Bt_{D−1} ≤ M (the finest-record cost). The body lists it; the title should mention it too, e.g. '… needed only at the fine levels (and A + B√Bt_{D−1} ≤ M)'.
Author (round 1): [fixed] Same fix as A2: the title now mentions hMc, A + B√Bt_{D−1} ≤ M.
Reviewer A (round 1): resolved — Same fix as A2: the title now mentions the hMc cap.
Reviewer B (round 1): resolved — Fixed: the title now names the hMc cap A + B√Bt_{D−1} ≤ M alongside the fine-level cap.
Reviewer C (round 1): resolved — Same fix as A2: the title now mentions A + B√Bt_{D−1} ≤ M.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / exp_walkW_split
Problem: exp_walkW_split (the headline statement) is never instantiated; joint satisfiability of its hypotheses on a withAlgG instance is only argued (inherited from P0259's parBig example plus QB_lay/QB_lev/QB_law/QB_bt). Moreover the only available instance has D = 1, so the per-level split would not be exercised anyway. This is a coverage gap, not a defect in the statement; the description should say so explicitly.
Author (round 1): [concede] Agreed. Limitations now state that the headline bound is not instantiated, that satisfiability is argued not exhibited, and that the only available instance has D = 1, so the per-level split would not be exercised there (it is exercised by P0259's three-level tests on the pathwise lemma).
Reviewer A (round 1): resolved — Coverage gap only, now disclosed: the headline is not instantiated, and the D = 1 instance would not exercise the per-level split, which P0259's three-level tests exercise pathwise. No statement is affected.
Reviewer B (round 1): resolved — This is a coverage gap, disclosed now in Limitations (not instantiated; D = 1 on the available instance, so the split is not exercised there; the split itself is exercised by P0259's pathwise tests). No statement is affected, and my own instantiation in step 1 confirms joint satisfiability.
Reviewer C (round 1): resolved — My coverage point; conceded and disclosed in Limitations (not instantiated, satisfiability argued, D = 1 instance would not exercise the split). Not a statement defect.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean / exp_walkW_split
Problem: Coverage only: the headline averaged bound is not instantiated, and the available test instance has D = 1 so the per-level split would not be exercised anyway. Disclosed in PR.md's Limitations; not a defect of any statement.
Author (round 1): [concede] Same as C1: disclosed explicitly in Limitations as a coverage gap; no statement is affected.
Reviewer A (round 1): resolved — Duplicate of C1, disclosed; coverage only.
Reviewer B (round 1): resolved — Same as C1: disclosed explicitly, coverage only, no defect in any statement.
Reviewer C (round 1): resolved — Duplicate of C1; disclosed, coverage only.


## Decision: withdrawn — withdrawn by the author