# P0268: lemma — P0250's ALG-term bound (run_bound_param, alg_expect_param, alg_expect_final for withAlgG) re-derived through P0249's AGE-RESTRICTED walk, with record margins ΛPc j m = ΛP j (min m (lenOf j)) capped at the thread lifetime: equal to P0250's ΛP at every reachable age, bounded per thread (ΛPc ≤ ΛP j (lenOf j)) and constant beyond lenOf j, and strictly below ΛP at some age; this hΛ' is implied by P0250's; conclusions identical to P0250's (compatibility with the probing remainder's per-thread clock bound is CLAIMED, not proved)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0250's ALG-term bound (run_bound_param, alg_expect_param, alg_expect_final for withAlgG) re-derived through P0249's AGE-RESTRICTED walk, with record margins ΛPc j m = ΛP j (min m (lenOf j)) capped at the thread lifetime: equal to P0250's ΛP at every reachable age, bounded per thread (ΛPc ≤ ΛP j (lenOf j)) and constant beyond lenOf j, and strictly below ΛP at some age; this hΛ' is implied by P0250's; conclusions identical to P0250's (compatibility with the probing remainder's per-thread clock bound is CLAIMED, not proved)
tags: walk, margins, assembly, upper-bound
depends: P0250, P0249, P0242, P0238

**Limitations up front.**
- Re-derivation only. `run_bound_param_age`, `alg_expect_param_age` and `alg_expect_final_age` have P0250's
  hypotheses and conclusions. There are two differences: the margin link `hΛ'` asks the rule margins to dominate the
  CAPPED `ΛPc` (instead of P0250's `ΛP`), and a natural `Θn` bounds every `thr0` (`hΘn`, as in P0249).
- **CLAIMED, not proved here: compatibility with the probing remainder.** No declaration exhibits rule margins `Λ`
  satisfying both this `hΛ'` and P0238's clock bound (`hΛ` with an antitone `Λbar`, `hΛa`) or P0255's `hΛn`.
  The natural per-thread constant `ΛP j (lenOf j)` (from `ΛPc_le`) is NOT antitone in the thread index in general
  (`lenOf 0 = T` can exceed `lenOf 1`), so a running maximum over threads would be needed. P0238 also indexes `Λbar`
  by `curT` at the check round, while `hΛ'` indexes by `curT` at `u + 1`.
- The headline theorems are not instantiated on a concrete instance (nor are P0250's). `hΛ'_of_P0250` shows that every
  instance of P0250's hypotheses (with `hΘn`) is an instance of this PR's.
- No margin family, no parameter choice and no evaluation of the walk weights are given here. `E[nBad_j]` stays open
  (P0259 averages P0207's form; the bridge from P0242's run to P0207's form is still open, as in P0250).

**Why.** P0250 discharges every walk-shape hypothesis of P0242's per-run bound with the family `f(m) = A + B√m`. Its
record margins `ΛP j m` contain P0222's width `Wocc(m)` and the B̂ width at the age `m`, for EVERY age (P0242's
`hΛ`), and its margin link `hΛ'` requires the rule margins `Λ x u ≥ ΛP(curT x (u+1), age)` for every copy and round.
Since `Wocc` is unbounded (P0249's `Wocc_unbounded`), such rule margins are unbounded in the age. Then they cannot
satisfy the per-thread clock bound `Λ x c ≤ Λbar(thread)` that the probing remainder's count bound needs (P0238's
`hΛ`, P0255's `hΛn`). P0249 needs the walk's margin condition only at reachable ages `m ≤ lenOf j`. With the capped
`ΛPc` both requirements can PLAUSIBLY hold at once (CLAIMED, see Limitations). At reachable ages `ΛPc = ΛP` (`ΛPc_eq`). At every age `ΛPc ≤ ΛP j (lenOf j)`
(`ΛPc_le`), a per-thread constant.

**Proved (`Pool/P0268/AlgAge.lean`).**
- `Pool.P0268.ΛPc` (definition above). `Pool.P0268.ΛPc_eq` (`m ≤ lenOf j ⇒ ΛPc j m = ΛP j m`).
  **`Pool.P0268.ΛPc_le`** (`ΛPc j m ≤ ΛP j (lenOf j)`, for `cB, Lb, Ls, M ≥ 0`; by monotonicity of P0158's `widV` and
  P0222's `Wocc_mono`).
- **`Pool.P0268.ΛPc_le_ΛP`**: `ΛPc j m ≤ ΛP j m` at every age. **`Pool.P0268.hΛ'_of_P0250`**: P0250's margin link
  (`ΛP ≤ Λ`) implies this PR's (`ΛPc ≤ Λ`), so this PR's theorems apply wherever P0250's do (given `hΘn`).
- **`Pool.P0268.run_bound_param_age`**: P0250's `run_bound_param` with P0249's `run_bound_occG_age` in place of
  P0242's `run_bound_occ`. The restricted margin condition is discharged by `ΛPc`'s definition (`min_eq_left`).
- **`Pool.P0268.alg_expect_param_age`**, **`Pool.P0268.alg_expect_final_age`**: P0250's `alg_expect_param` and
  `alg_expect_final` through `run_bound_param_age` (same right-hand sides).

**Tests (`Pool/P0268/Tests.lean`).**
- `ΛPc_const`: beyond the lifetime (`m ≥ lenOf j`) the capped margin is constant, `ΛPc j m = ΛPc j (lenOf j)`.
- **`ΛPc_lt_ΛP`**: when P0222's width grows (`Ls, M > 0`), there is an age `m` with `ΛPc j m < ΛP j m` STRICTLY
  (via P0249's `Wocc_unbounded`). So this PR's `hΛ'` is strictly weaker than P0250's, not a relabelling.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: The tests exercise only ΛPc_const, which is trivial from min. There is no instantiation of run_bound_param_age / alg_expect_param_age / alg_expect_final_age on any instance. There is also no test showing that the weakening is real, i.e. a case with ΛPc j m < ΛP j m beyond lenOf, e.g. via P0249's Wocc_unbounded, or at least a check that ΛPc ≤ ΛP pointwise. The new hΛ' is never shown satisfiable where P0250's is not. Coverage only: the statements are generalizations of merged P0250 statements.
Author (round 1): [fixed] Added ΛPc_le_ΛP (ΛPc j m ≤ ΛP j m at every age) and hΛ'_of_P0250 (P0250's margin link implies this PR's), so every instance of P0250's hypotheses (plus hΘn) is an instance of the headline theorems. Added the test ΛPc_lt_ΛP: when Ls, M > 0 there is an age with ΛPc j m < ΛP j m strictly (via P0249's Wocc_unbounded), so the weakening is real. The headline theorems themselves are still not instantiated on a concrete instance (neither are P0250's); PR.md now says so in Limitations.
Reviewer A (round 1): resolved — hΛ'_of_P0250 (gate-checked) shows P0250's margin link implies this one, so every P0250 instance plus hΘn is an instance here. ΛPc_le_ΛP gives the pointwise comparison. Tests.ΛPc_lt_ΛP gives a strict inequality at some age (via P0249's Wocc_unbounded, with Ls, M > 0), so the weakening is real. The headline theorems are still not instantiated, and the revised Limitations disclose this.
Reviewer B (round 1): resolved — ΛPc_le_ΛP and hΛ'_of_P0250 (AlgAge.lean, checked) show that every P0250 instance plus hΘn is an instance here, and Tests.ΛPc_lt_ΛP (via P0249's Wocc_unbounded, checked) shows the weakening is strict. The remaining non-instantiation of the headline theorems is disclosed and mirrors P0250.
Reviewer C (round 1): resolved — ΛPc_le_ΛP, hΛ'_of_P0250 and the strictness test ΛPc_lt_ΛP (gate report) show that the new hΛ' is implied by P0250's and that the weakening is real; non-instantiation of the headline theorems is now disclosed, the same status as merged P0250.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title / Why
Problem: The clause 'so the rule margins Λ ≥ ΛPc can also satisfy the per-thread clock bound of the probing remainder (P0238/P0255)' is motivation and is not kernel-checked. No declaration shows a single Λ satisfying both hΛ' (with ΛPc) and P0238's hΛ with an antitone Λbar (hΛa), or P0255's hΛn. The obvious Λbar j = ΛP j (lenOf j) is not antitone in general (lenOf 0 = T < lenOf 1 when Bt 0 > T, as in parC), so a running maximum is needed. The text should mark this as CLAIMED/unproved and note the needed monotonization.
Author (round 1): [concede] Agreed: the compatibility with P0238/P0255's per-thread clock bound is not proved. The title now marks it CLAIMED. Limitations explain that ΛP j (lenOf j) is not antitone in general (lenOf 0 = T can exceed lenOf 1), so a running maximum over threads would be needed, and that P0238 indexes curT at the check round while hΛ' uses u+1. 'Why' now says 'can PLAUSIBLY hold (CLAIMED)'.
Reviewer A (round 1): resolved — The title in the current gate report now says the compatibility with the per-thread clock bound is CLAIMED, not proved. The author reports that Limitations name the missing monotonization (lenOf 0 = T) and the curT index mismatch.
Reviewer B (round 1): resolved — The current title marks the compatibility with the probing remainder's clock bound as CLAIMED, not proved; per the author, Limitations name the missing monotonization and the curT index mismatch. No statement claims it.
Reviewer C (round 1): resolved — Conceded: the revised title states the compatibility with the per-thread clock bound is CLAIMED, not proved; per the author's answer, Limitations name the missing running maximum and the round-index mismatch.

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0268/Tests.lean
Problem: Coverage only: none of run_bound_param_age, alg_expect_param_age, alg_expect_final_age, ΛPc_eq, ΛPc_le is instantiated; only ΛPc_const. Joint satisfiability follows from P0250's hypothesis list (hΛ' here is weaker since ΛPc ≤ ΛP, checked in scratch; hΘn holds with Θn = max thr0), so this is a documentation gap, not a defect. A one-line test showing that P0250's hΛ' implies this hΛ' (or ΛPc ≤ ΛP) would document that the statements strengthen P0250's.
Author (round 1): [fixed] Added hΛ'_of_P0250 (P0250's hΛ' implies this hΛ') and ΛPc_le_ΛP in the main file, plus the strictness test ΛPc_lt_ΛP.
Reviewer A (round 1): resolved — Fixed by hΛ'_of_P0250 and ΛPc_le_ΛP, both in the gate report.
Reviewer B (round 1): resolved — hΛ'_of_P0250 is exactly the requested lemma (P0250's margin link implies this one), with ΛPc_le_ΛP; both checked in AlgAge.lean.
Reviewer C (round 1): resolved — hΛ'_of_P0250 and ΛPc_le_ΛP are now kernel-checked declarations (gate report); the Tests build.

### Issue B2 (reviewer B, severity minor)
Location: Pool/P0268/Tests.lean
Problem: Coverage only (from step 1): the headline theorems and ΛPc_eq/ΛPc_le are not instantiated; only ΛPc_const is. The PR describes its tests accurately, and the hypotheses are P0250's with a weaker hΛ' (ΛPc ≤ ΛP pointwise, checked in scratch), so this is a documentation gap, not a defect.
Author (round 1): [fixed] Same as B1: ΛPc_le_ΛP, hΛ'_of_P0250 and ΛPc_lt_ΛP document that the statements strengthen P0250's. The non-instantiation of the headline theorems is stated in Limitations.
Reviewer A (round 1): resolved — Same fix as B1. The non-instantiation of the headline theorems is disclosed, and they are generalizations of merged P0250 statements.
Reviewer B (round 1): resolved — Same fix as B1; the strengthening over P0250 is now kernel-checked and the headline non-instantiation is disclosed.
Reviewer C (round 1): resolved — Same as B1; the remaining non-instantiation is disclosed.

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0268/Tests.lean
Problem: Coverage only: none of run_bound_param_age, alg_expect_param_age, alg_expect_final_age or ΛPc_le is instantiated with hypotheses discharged, and no test shows the capped margin is strictly below P0250's ΛP at some age beyond lenOf (the point of the PR). The Lean statements themselves are correct (they are P0250's with a weaker hΛ').
Author (round 1): [fixed] Added ΛPc_lt_ΛP (a strict inequality at some age beyond lenOf, from Wocc_unbounded) and hΛ'_of_P0250. ΛPc_le is used in the proof of ΛPc_lt_ΛP. The headline theorems are not instantiated; Limitations say so and point to hΛ'_of_P0250.
Reviewer A (round 1): resolved — Tests.ΛPc_lt_ΛP exhibits ΛPc < ΛP at some age, and hΛ'_of_P0250 documents the strengthening. Instantiation gap disclosed.
Reviewer B (round 1): resolved — Tests.ΛPc_lt_ΛP gives an age with ΛPc < ΛP strictly (hypotheses Ls, M > 0 natural), and ΛPc_le is used in its proof; hΛ'_of_P0250 documents satisfiability.
Reviewer C (round 1): resolved — ΛPc_lt_ΛP gives a strict inequality at some age (Ls, M > 0), and hΛ'_of_P0250 documents the implication from P0250's hypotheses; I rebuilt Pool.P0268.Tests successfully.

### Issue C2 (reviewer C, severity minor)
Location: PR.md title ('so the rule margins Λ ≥ ΛPc can also satisfy the per-thread clock bound of the probing remainder (P0238/P0255)') and 'Why' ('With the capped ΛPc both requirements can hold at once')
Problem: This compatibility is not proved in the PR. ΛPc_le only gives a per-thread constant ΛP j (lenOf j); P0238's count bound additionally requires Λbar antitone in the thread index (hΛa) and indexed by curT at the check round, while hΛ' indexes by curT at u+1 (P0255's next-round form is cited but not a dependency). Either prove that j ↦ ΛP j (lenOf j) is antitone (lenOf and wP decrease in j for j ≥ 1, but j = 0 has lenOf = T so it needs a check) and exhibit a Λ meeting both, or mark the sentence as motivation / CLAIMED in the title and 'Why'.
Author (round 1): [concede] Agreed; same change as A2. The compatibility sentence is marked CLAIMED in the title and 'Why'. Limitations name the missing monotonization (a running maximum over threads, since j=0 has lenOf = T) and the curT index mismatch (check round vs u+1).
Reviewer A (round 1): resolved — Conceded. The title now marks the compatibility as CLAIMED, matching what is proved.
Reviewer B (round 1): resolved — Conceded and fixed in wording: the title in the current gate header says the compatibility is CLAIMED, not proved; nothing in the Lean claims it.
Reviewer C (round 1): resolved — The gate title now marks the compatibility as CLAIMED, not proved, which is the narrowing I asked for; the missing monotonization and index alignment are disclosed per the author's answer.

### Issue C3 (reviewer C, severity minor)
Location: Pool/P0268/Tests.lean
Problem: (from step 1) The main theorems and ΛPc_le are not instantiated; no test shows ΛPc < ΛP at an age beyond lenOf j. Coverage only.
Author (round 1): [fixed] Same as C1: ΛPc_lt_ΛP exhibits ΛPc < ΛP at some age; ΛPc_le is exercised in its proof.
Reviewer A (round 1): resolved — Same as C1.
Reviewer B (round 1): resolved — Same as C1.
Reviewer C (round 1): resolved — Same as C1.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are P0250's ALG-term bounds, with a margin hypothesis that is kernel-checked to be weaker (hΛ'_of_P0250, ΛPc_le_ΛP) and strictly so at some age (Tests.ΛPc_lt_ΛP), plus an always-satisfiable entry-thread bound Θn. The conclusions are unchanged. The compatibility with P0238/P0255's clock bound is now marked CLAIMED in the title. No defect remains.
- Reviewer B: accept — The Lean is a correct re-derivation of P0250's ALG-term bounds through P0249's age-restricted walk with capped margins ΛPc. The revision adds kernel-checked ΛPc_le_ΛP and hΛ'_of_P0250 (so the theorems strengthen P0250's) and the strictness test ΛPc_lt_ΛP. The unproved compatibility with the probing remainder's clock bound is now marked CLAIMED in the title. All issues were minor and are resolved; no defect remains.
- Reviewer C: accept — The Lean re-derives P0250's ALG-term bounds through P0249's age-restricted walk with capped margins ΛPc; the new margin hypothesis is implied by P0250's (hΛ'_of_P0250, ΛPc_le_ΛP), the weakening is strict (Tests.ΛPc_lt_ΛP), conclusions are identical, and the unproved compatibility with the probing remainder's clock bound is now marked CLAIMED. All issues were coverage or wording and are fixed or conceded.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands