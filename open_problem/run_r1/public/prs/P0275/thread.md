# P0275: lemma — Rule margins for P0194 that meet BOTH the walk's margin link and the probing remainder's per-thread clock bound (P0262's F0; P0268's compatibility, which it left CLAIMED, now proved): margOf x u := Λr(min(curT x (u+1), D−1), u+1−E x) for any record margins Λr j m ≤ B j, Λbar j := max of B over the threads min(j, D−1) ≤ j' ≤ D−1 (antitone, attained, nonnegative); for P0268's ΛPc this gives margP with P0268's hΛ' (equality) and P0255's hΛn, hΛa, hΛ0 with ΛbarP j = max of ΛP j' (lenOf j') over min(j, D−1) ≤ j' ≤ D−1; plus nonnegativity of margP's process margins (P0255's margin-level hΛ0)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Rule margins for P0194 that meet BOTH the walk's margin link and the probing remainder's per-thread clock bound (P0262's F0; P0268's compatibility, which it left CLAIMED, now proved): margOf x u := Λr(min(curT x (u+1), D−1), u+1−E x) for any record margins Λr j m ≤ B j, Λbar j := max of B over the threads min(j, D−1) ≤ j' ≤ D−1 (antitone, attained, nonnegative); for P0268's ΛPc this gives margP with P0268's hΛ' (equality) and P0255's hΛn, hΛa, hΛ0 with ΛbarP j = max of ΛP j' (lenOf j') over min(j, D−1) ≤ j' ≤ D−1; plus nonnegativity of margP's process margins (P0255's margin-level hΛ0)
tags: margins, threads, assembly, upper-bound
depends: P0268, P0255, P0250, P0194, P0065

**Limitations up front.**
- Only the margins. Their size is not evaluated: `ΛbarP j` is P0250's `ΛP j' (lenOf j')` at the worst finer
  thread `j'`, and turning that into `Õ(√(nT))` per thread for P0261's parameters is P0262's F7, not done here.
- `margP` installs the margins on a `ParD` and changes no other field (`withΛ` replaces only `Λ`). That P0261's static
  side conditions therefore still hold for `margP` is NOT formalized here; it is expected because those conditions do
  not read `Λ`. What is proved is narrower: `ΛPc_margP` (`rfl`) shows that `ΛPc` itself does not read the margins.
  No machine-level statement is re-proved for `margP`.
- The clock bound reads `curT` at the next round, as P0255's `hΛn` does. P0238's `hΛ` (the current round) is not
  provided: with coarse restarts it is the obstruction P0255 removed.

**Why.** P0268 caps P0250's record margins at the thread lifetime, `ΛPc j m = ΛP j (min m (lenOf j))`, and states
(CLAIMED) that rule margins can then satisfy both its link `hΛ' : ΛPc(min(curT c (u+1), D−1), u+1−E c) ≤ Λ c u` and
the probing remainder's clock bound (P0255's `restD2_le` asks `Λ x c ≤ Λbar(curT x (c+1))` with `Λbar` antitone and
nonnegative). Here this is proved. The rule margin is the record margin itself, read at the next round's thread. For the
clock bound, `Λbar` must be antitone, and `ΛP j (lenOf j)` need not be. P0250's `wP j` sums over the threads
finer than `j`, so it shrinks for finer threads. But P0238's `lenOf` is not antitone: `lenOf 0 = T`, while
`lenOf 1 = Σ_{1 ≤ i ≤ Θn} Bt (i−1)`, which is at least `Bt 0 + Bt 1 > T` for P0261's epochs on a power-of-two horizon `T = Bt 0` when `Θn ≥ 2` (not formalized). So `Λbar` is the
RUNNING maximum over the finer threads, which is antitone by construction. The
next-round thread is clipped to `D − 1` (as in the link). `Λbar` clips its argument too, so no bound `curT ≤ D − 1`
is needed.

**Proved (`Pool/P0275/Margins.lean`).**
- Generic, for any `Λr : ℕ → ℕ → ℝ` and `B : ℕ → ℝ`:
  - `Pool.P0275.margOf E thr0 D Bt Λr x u` (definition above) and `Pool.P0275.Λbar D B j`
    (`sup'` of `B` over `Icc (min j (D−1)) (D−1)`).
  - `margOf_link`: the link, with equality.
  - `Λbar_anti`, `le_Λbar` (`B (min j (D−1)) ≤ Λbar j`), `Λbar_eq` (attained at some `j'` in that range),
    `Λbar_nonneg`, `margOf_nonneg`.
  - **`margOf_le_Λbar`**: if `Λr j m ≤ B j` for all `j, m`, then `margOf x c ≤ Λbar(curT x (c+1))` at every copy
    and round.
  - `withΛ`, `withMarg P Λr` (install the margins in a `ParD`), `withMarg_Λ` and `withMarg_hyps` (link, clock bound
    and antitonicity together).
- For P0268's family:
  - `Pool.P0275.margP P η L N G γ wE ρG T δ … Θn := withMarg P (ΛPc P …)`; `ΛPc_margP` (`rfl`: `ΛPc` reads no
    margin).
  - **`margP_hΛ'`**: P0268's `hΛ'` for `margP`, in the exact form of `run_bound_param_age` and
    `alg_expect_final_age` (with `withAlgG (margP …)`).
  - `ΛbarP j := Λbar D (fun j => ΛP j (lenOf Θn T Bt j))`.
  - **`margP_hΛn`**: P0255's `hΛn` for `withAlgG (margP …)` with `ΛbarP`, via P0268's `ΛPc_le`, under
    `cB, Lb, Ls, M ≥ 0`.
  - `ΛbarP_anti` (P0255's `hΛa`).
  - `wP_nonneg`, `ΛP_nonneg` and `ΛbarP_nonneg` (P0255's `hΛ0` of `restD2_le`, on `Λbar`), under
    `η, γ, wE, κ, xmin > 0`, `δ, Ls, Lb, Lc, Lt, M ≥ 0` and `θ ≥ 0`.
  - **`margP_Λ_nonneg`**: `∀ x c, 0 ≤ (withAlgG (margP …)).Λ x c`, under the same conditions. This is the margin-level
    `hΛ0 : ∀ x c, 0 ≤ P.Λ x c` that P0255's `probe_pathD2`, `probe_credit_pathD2`, `ΛMc_nonneg` and `MOfWc_le_MOfW`
    take on the process margins.

**Tests (`Pool/P0275/Tests.lean`).**
- Per-thread bounds `5, 1, 3` (not monotone):
  - `Λbar_B3_1`: `Λbar` at thread 1 is `3`, not its own bound `1` (the running maximum matters).
  - `Λbar_B3_0`: it is `5` at thread 0.
  - `Λbar_B3_clip`: it is `3` at thread 7 (clipping).
- `margOf_values`: on a one-thread process the margin at round `u` is `min(u+1, 2) + 3`, which depends on the round.
- An `example` applying `withMarg_hyps` to every `ParD`.
- An `example` giving, for `margP` and with concrete constants, the three margin hypotheses of P0255's `restD2_le`
  (`hΛ0`, `hΛa`, `hΛn`) together with the margin-level nonnegativity `margP_Λ_nonneg`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Margins.lean / ΛP_nonneg, ΛbarP_nonneg
Problem: The hypothesis hR : 0 ≤ P.R is about a natural number, so it is always true. It is redundant (not wrong).
Author (round 1): [fixed] Removed the redundant natural-number hypothesis hR : 0 ≤ P.R from ΛP_nonneg, ΛbarP_nonneg (and the test). The proofs no longer use it; PR.md no longer lists R ≥ 0.
Reviewer A (round 1): resolved — The gate report shows ΛP_nonneg and ΛbarP_nonneg without the hypothesis 0 ≤ P.R.
Reviewer B (round 1): resolved — Gate report: ΛP_nonneg and ΛbarP_nonneg no longer take 0 ≤ P.R.
Reviewer C (round 1): resolved — The gate report shows ΛP_nonneg and ΛbarP_nonneg without the vacuous hypothesis 0 ≤ P.R.

### Issue A2 (reviewer A, severity minor)
Location: Margins.lean (missing corollary)
Problem: Several of P0255's lemmas (probe_pathD2 and its consumers, Probe2.lean lines 57, 134, 186) take the margin-level nonnegativity hΛ0 : ∀ x c, 0 ≤ P.Λ x c, not the Λbar-level form. For margP that fact is not stated. It follows from margOf_nonneg plus ΛP_nonneg (since ΛPc j m = ΛP j (min m (lenOf j))), but a consumer has to assemble it. Stating margP_Λ_nonneg would close this.
Author (round 1): [fixed] Added Pool.P0275.margP_Λ_nonneg : ∀ x c, 0 ≤ (withAlgG (margP …)).Λ x c, under the same conditions as ΛP_nonneg (from margOf_nonneg and ΛP_nonneg, since ΛPc j m = ΛP j (min m (lenOf j))). The test example now also derives it jointly with the restD2_le hypotheses.
Reviewer A (round 1): resolved — margP_Λ_nonneg is in the gate report: ∀ x c, 0 ≤ (withAlgG (margP …)).Λ x c under ΛP_nonneg's positivity conditions. This is exactly the process-level hΛ0 that P0255's probe_pathD2 and related lemmas take.
Reviewer B (round 1): resolved — margP_Λ_nonneg (Margins.lean l.168) gives ∀ x c, 0 ≤ (withAlgG (margP …)).Λ x c from margOf_nonneg and ΛP_nonneg; this is P0255's process-level hΛ0.
Reviewer C (round 1): resolved — margP_Λ_nonneg is in the gate report: ∀ x c, 0 ≤ (withAlgG (margP …)).Λ x c, under ΛP_nonneg's conditions. This is the process-level hΛ0 of P0255's probing lemmas.

### Issue A3 (reviewer A, severity minor)
Location: PR.md, Limitations bullet 2
Problem: 'margP … keeps P0261's static facts (they do not read Λ). This is a definitional fact (ΛPc_margP is rfl)' mixes two things. ΛPc_margP only shows that ΛPc does not read Λ. That P0261's static side conditions transfer to margP is not stated in Lean here. It is plausible because withΛ changes only Λ, but it should be worded as not formalized.
Author (round 1): [fixed] Limitations bullet reworded: withΛ replaces only Λ; that P0261's static side conditions still hold for margP is stated as NOT formalized (expected since they do not read Λ); what is proved is only that ΛPc does not read the margins (ΛPc_margP, rfl).
Reviewer A (round 1): resolved — The author reworded the limitation: the transfer of P0261's static conditions is now stated as not formalized, and only ΛPc_margP (rfl) is claimed. PR.md is not in my workspace copy; I accept the stated rewording, since it is a description-only fix.
Reviewer B (round 1): resolved — Description-only point; the author states the transfer of P0261's static facts is now marked not formalized, and the Lean claims only ΛPc_margP (rfl), which is what it proves. PR.md is not in my workspace copy, but nothing in the Lean depends on the wording.
Reviewer C (round 1): resolved — The author reworded the limitation so that the transfer of P0261's static conditions is marked not formalized and only ΛPc_margP (rfl) is claimed. PR.md is not in my workspace, so I accept the stated description-only rewording.

### Issue B1 (reviewer B, severity minor)
Location: Margins.lean / margP (missing companion lemma)
Problem: P0255's probing lemmas (probe_pathD2, probe_credit_pathD2, ΛMc_nonneg, MOfWc_le_MOfW) also take hΛ0 : ∀ x c, 0 ≤ P.Λ x c for the PROCESS margins, not only for Λbar. The PR does not state this for P := withAlgG (margP …); it follows from margOf_nonneg with ΛP_nonneg (ΛPc j m = ΛP j (min m (lenOf j))). A one-line margP_Λ_nonneg would complete the set of P0255 margin hypotheses; otherwise the description should not suggest that every P0255 margin hypothesis is discharged.
Author (round 1): [fixed] Same fix as A2: margP_Λ_nonneg is the process-level hΛ0 that probe_pathD2, probe_credit_pathD2, ΛMc_nonneg and MOfWc_le_MOfW take; PR.md lists it and names these consumers.
Reviewer A (round 1): resolved — Same fix as A2: margP_Λ_nonneg is now in the gate report.
Reviewer B (round 1): resolved — Same fix as A2: margP_Λ_nonneg is present in the current revision with the expected statement.
Reviewer C (round 1): resolved — Same fix as A2: margP_Λ_nonneg is now proved.

### Issue B2 (reviewer B, severity minor)
Location: Margins.lean / margP (companion lemma), carried from step 1
Problem: Informational, not an overclaim: P0255's other probing lemmas (probe_pathD2, probe_credit_pathD2, ΛMc_nonneg, MOfWc_le_MOfW) take hΛ0 : ∀ x c, 0 ≤ P.Λ x c on the PROCESS margins. The PR's claim concerns restD2_le (whose hΛ0 is on Λbar) and is accurate, but a downstream assembler will also need (withAlgG (margP …)).Λ ≥ 0; it follows in two lines from margOf_nonneg and ΛP_nonneg. Adding margP_Λ_nonneg would make the margins drop-in for all of P0255.
Author (round 1): [fixed] Same as A2/B1: margP_Λ_nonneg added, so all of P0255's margin hypotheses (Λbar-level hΛ0, hΛa, hΛn and the process-level hΛ0) are available for margP.
Reviewer A (round 1): resolved — Same fix as A2/B1: with margP_Λ_nonneg, all of P0255's margin hypotheses are available for margP.
Reviewer B (round 1): resolved — Same as B1; with margP_Λ_nonneg all of P0255's margin hypotheses (Λbar-level hΛ0, hΛa, hΛn and process-level hΛ0) are available for margP.
Reviewer C (round 1): resolved — Same fix as A2: with margP_Λ_nonneg, all of P0255's margin hypotheses are available for margP.

### Issue C1 (reviewer C, severity minor)
Location: PR.md title, 'ΛbarP j = max_{j'≥j} ΛP j' (lenOf j')'
Problem: In Lean, ΛbarP j is the max over j' ∈ [min j (D−1), D−1] (Λbar's Icc), not over all j' ≥ j. The body states this correctly, but the title should say 'max over min(j,D−1) ≤ j' ≤ D−1'.
Author (round 1): [fixed] Title now says ΛbarP j = max of ΛP j' (lenOf j') over min(j, D−1) ≤ j' ≤ D−1, matching Λbar's Icc in Lean.
Reviewer A (round 1): resolved — The current title says 'max of ΛP j' (lenOf j') over min(j, D−1) ≤ j' ≤ D−1', which matches Λbar's Icc in Lean.
Reviewer B (round 1): resolved — The current title (shown in this round's header) says the max is over min(j, D−1) ≤ j' ≤ D−1, matching Λbar's Icc in Lean.
Reviewer C (round 1): resolved — The current title says 'max of ΛP j' (lenOf j') over min(j, D−1) ≤ j' ≤ D−1', which matches Λbar's Icc in Lean.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and match the revised description. The margins meet P0268's walk link by construction and all of P0255's margin hypotheses (hΛn, hΛa, the Λbar-level and the process-level hΛ0). Every issue was minor and has been fixed, and no evidence of a defect was filed.
- Reviewer B: accept — The Lean proves the stated margin facts: margOf meets P0268's link hΛ' with equality, and margP meets P0255's restD2_le margin hypotheses (hΛn, hΛa, Λbar-level hΛ0) via ΛbarP. The new margP_Λ_nonneg gives the process-level hΛ0 as well. ΛPc does not read the margins (rfl), so installing them is not circular. Every issue was minor and has been fixed in the current revision.
- Reviewer C: accept — The statements are correct and non-vacuous, and they match the consuming hypotheses exactly: P0268's hΛ' (by definition) and P0255's restD2_le hΛn, hΛa and hΛ0, plus the process-level hΛ0 via margP_Λ_nonneg. All minor issues were fixed in the revision, and no evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands