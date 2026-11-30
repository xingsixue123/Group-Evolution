# P0270: lemma — The walk's bad-start counts of P0242/P0249/P0250 (mixed outcomes on P0194's run: rule rhD, layout P.lay, slot coins zc, schedule P.lev, round-coin path extR rc0 yy) EQUAL P0207/P0259's prefix-driven counts (rule rhXR of the prefix's external history, sortLay, zE, levTh Ld) when P.lay = sortLay and P.lev = levTh Ld (nBad_eq), because P0186's mixed outcomes read their update rules (actual and forced) only at units before the horizon (outMix_congr); this is the identification needed to average P0250's walk term over the arrays with P0207's exp_walkRHS_round or P0259's exp_walkRHS_split

Status: withdrawn; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: The walk's bad-start counts of P0242/P0249/P0250 (mixed outcomes on P0194's run: rule rhD, layout P.lay, slot coins zc, schedule P.lev, round-coin path extR rc0 yy) EQUAL P0207/P0259's prefix-driven counts (rule rhXR of the prefix's external history, sortLay, zE, levTh Ld) when P.lay = sortLay and P.lev = levTh Ld (nBad_eq), because P0186's mixed outcomes read their update rules (actual and forced) only at units before the horizon (outMix_congr); this is the identification needed to average P0250's walk term over the arrays with P0207's exp_walkRHS_round or P0259's exp_walkRHS_split
tags: walk, assembly, design-z, upper-bound
depends: P0207, P0186, P0168, P0181, P0176, P0250, P0259, P0210

**Limitations first.**
- Only the identification is done here. The array average itself (P0259's `exp_walkRHS_split` applied to
  P0250/P0249's walk term with this rewrite) is not.
- The layout and schedule must be the entry-order layout and P0085's `levTh Ld` (`hlay`, `hlev`). This is the same
  restriction as P0207's `pool_eq_sort`.
- The round-coin path is a prefix of length `T` extended by `rc0`, written `P0210.extR` (P0207's `extω` is the same
  function).

**Why.** P0250 (merged) bounds ALG's term for fixed arrays by `E_coins[walkW(nbad)] + …`. Its Limitations name the
missing step. P0250's `nbad` is P0135's `nBadB` of P0186's `outMix` for P0194's actual and forced runs. P0207's
`exp_walkRHS_round` and P0259's `exp_walkRHS_split` average the counts of the PREFIX-DRIVEN runs. Those runs have the
rule `rhXR` read from the prefix's external history, the slot coins `zE` of the prefix, `sortLay` and `levTh Ld`.
P0207's `dzRun_eq` identifies the two RUNS. The walk outcomes also read the forced copy-last runs, through the
update rule passed to `outMix`, so the RUN identity is not enough. The update RULES agree before `T`, and
outcomes up to `T` read nothing later.

**Proved.**
`Pool/P0270/Congr.lean` (generic):
- `gRun_le_congr`: P0156's `gRun` up to `T` reads the update only at units `< T` (P0181's `gRun_congr_upd`).
- `find_congr`: the `Nat.find` option is the same for equal predicates.
- `aRet_congr`, `aRem_congr`, **`outA_congr`** (actual-run outcomes), `retT_congr`, `remT_congr`, **`outZ_congr`**
  (forced-run outcomes, P0168).
- **`outMix_congr`**: if `upd a = upd' a` and `U c a = U' c a` for all `a < T`, the mixed outcomes at horizon `T`
  are equal.

`Pool/P0270/Bridge.lean`:
- `dzUpd_congr_at`: P0176's `dzUpd` at unit `a` reads only the rule and the slot coins at `a`.
- `upd_agree`: before `T`, the update with P0194's `rhD`, `zc` on `extR rc0 yy` equals the update with `rhXR`,
  `zE` of `yy`, for any layout. The proof uses P0207's `rhD_eq` and `causal_rhXR`, as in `dzRun_eq`.
- **`nBad_eq`**: with `P.lay = sortLay P.sl` and `P.lev = levTh Ld P.Bt`, for every prefix `yy`, bits `ωs`, `φ`,
  comparator choice `cstar` and thread `j`, P0250's count expression equals the expression inside P0207's
  `exp_walkRHS_round`, with `NE = T`.

**Tests (`Pool/P0270/Tests.lean`).**
- An `example` of `nBad_eq` on P0207's entry-order instance `parBig`. The layout and schedule hypotheses hold by
  `rfl`, at `T = 2`.
- An `example` of `outMix_congr` at `T = 0`, where any two update rules give the same outcome.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / second example (outMix_congr at T = 0)
Problem: The docstring claims the example shows outMix_congr 'is not vacuous about the horizon' (two update rules differing only at units ≥ T), but it is instantiated at T = 0, where the agreement hypotheses hold vacuously for ANY two rules. A test at a positive horizon with rules that agree below T and differ at T (e.g. upd' := fun a => if a < T then upd a else junk) would document the intended content. Coverage/wording only; the statements are correct.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / second example (outMix_congr)
Problem: The only test of outMix_congr is at T = 0, where the agreement hypotheses are vacuous; no test exercises two update rules that agree before a positive horizon T but differ at units ≥ T (the case the lemma is about). nBad_eq is only instantiated, not exercised on rules that actually differ after T. Coverage only; the Lean statements are correct.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean / outMix_congr example
Problem: (from step 1) The only outMix_congr test is at T = 0 (vacuous agreement hypotheses); no test with rules agreeing before a positive T and differing after. The PR.md describes the test accurately, so this is coverage only.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean, second example (outMix_congr at T = 0)
Problem: The docstring says it shows outMix_congr is 'not vacuous about the horizon', but at T = 0 the agreement hypothesis is empty, so the example only exercises the degenerate case. A test where upd and upd' genuinely differ at some unit ≥ T > 0 would show the horizon restriction is used. Cosmetic; does not affect any statement.


## Decision: withdrawn — withdrawn by the author