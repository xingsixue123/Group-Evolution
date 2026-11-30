# P0256: lemma — Split credit bound for P0194's probing term: on any chosen set of "fine" threads each jump's lead is bounded by its window length (≤ Σ_{k>j} Bt(k−1), occupancy) and P0162's credit lemma is kept on the others — pathwise (credit_D_split, probe_pathD_split, with P0239's capped end term; fine part also in count form) and in expectation with path-dependent budgets (slot_expect_split); motivated by a CLAIMED (arithmetic, not proved) linear-in-T charge of P0223's credit upper bound for round-unit families with sub-B_min threads (≈ S'²T/Bt_j per fine thread)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Split credit bound for P0194's probing term: on any chosen set of "fine" threads each jump's lead is bounded by its window length (≤ Σ_{k>j} Bt(k−1), occupancy) and P0162's credit lemma is kept on the others — pathwise (credit_D_split, probe_pathD_split, with P0239's capped end term; fine part also in count form) and in expectation with path-dependent budgets (slot_expect_split); motivated by a CLAIMED (arithmetic, not proved) linear-in-T charge of P0223's credit upper bound for round-unit families with sub-B_min threads (≈ S'²T/Bt_j per fine thread)
tags: probing, credit, design-z, upper-bound, assembly
depends: P0239, P0233, P0223, P0162, P0171, P0154, P0228

**The problem (arithmetic CLAIMED; the cost structure is P0223's `credit_D`, kernel-checked).**
P0223's `credit_D` (also inside P0228's `restD`, P0239's `restDcap` and P0246's `goodTermP`) charges each destination
thread `j` the amount `x_j·S'·ρ₀·(2|Wj|+1)`, plus `x_j·Σ_{Wj} r⁺`. Here `|Wj| ≤ S'·C_j` (P0223's `card_Wj_le_canon`)
and `C_j = #{t < T : canonT t = j} ≈ T/(2·Bt j)`.
With ROUND units P0065's `BtHyp` forces threads down to epoch `1` (P0244's `finest_thread_dense`). In P0244's
`parC` the threads with `Bt j < Bm ≈ √(T/n)` have the rate floor `x_j = 1/max(Kc, Bm) ≈ √(n/T)`. ALG's interval
constant is `ρ₀ = ρOK ≈ (2L+1)·log|Spec|/η ≈ √(T/n)·polylog` (P0233). So such a thread costs
`≈ S'²·T/Bt j·polylog`, about `S'²·T·polylog` for the finest one. That is linear in `T`, whatever ALG does: in the
worst case every one of the `S'` active copies in finer threads jumps at each restart of thread `j`. P0244's
limitation list (x·Bmin, the Wocc range, the C_j count term) concerns the END term, which P0239 caps. This credit-side
term is not covered there.

**The fix.** A jump of copy `x` into thread `j` at round `t` has lead over BASE `≤ t − E x`, because every round's
gap is at most `1` (`lead_le_len`). Before `t` the copy was only in threads `j+1, …, Θn`, each for at most its
parent's epoch (P0171), so `t − E x ≤ Σ_{k ∈ [j+1, Θn]} Bt(k−1)` (`window_le_occ`). This is about `2·Bt j` for dyadic
epochs. So a fine thread costs `≤ x_j·S'·C_j·2Bt j ≈ 2S'·x_j·T`. At the rate floor this is `≈ 2S'·√(nT)` per fine
thread (CLAIMED arithmetic). The coarse threads (`Bt j ≥ Bm`, uncapped rate `x_j ≤ n·Bt j/T`) keep P0162's credit
lemma with `x_j·C_j ≲ n`. The price of taking the fine threads' share out of the absorbed coefficient is
`S'·(Σ_{fine} x_j)·(ρ₀ + V[0,T) + c√T)`. This uses `hint` on `[0,T)`, so the coefficient on `(BASE − ALG)[0,T)`
stays P0228's `κ = S'·Σ_j x_j` and P0234/P0246's absorption is unchanged.

**Proved (all for any decidable set `fine` of threads).** `credit_D_split`, `window_le_occ`, `fine_le` and
`restDsplit_le_count` need fits before `T` (plus `credit_D`'s hypotheses, incl. ALG's guarantees `hint`/`hA`, for
`credit_D_split`); `probe_pathD_split` has P0223's hypotheses: fits, P0203's slot good event, P0216's `B̂` good event,
`hint`, `hA`, `1 ≤ T`, `0 < L`, `0 < Bmin`, `LayOK`, positive rates antitone in the thread index, `cB ≥ 0`, `Λ ≥ 0`.
- `Pool.P0256.lead_le_len`: P0223's `lead x t ≤ t − E x`.
- `Pool.P0256.credit_D_split`: P0223's credit sum ≤ `(S'·Σ_{j∉fine} x_j)·(BASE−ALG)[0,T)` + P0162's per-thread
  slack over `j ∉ fine` + `Σ_{j∈fine} x_j·Σ_{(x,t)∈Wj}(t − E x)`. It has the hypotheses of `credit_D` and applies
  P0162's `jump_cost_threads` to the coarse threads only.
- `Pool.P0256.window_le_occ`: for `(x,t) ∈ Wj`, `t − E x ≤ Σ_{k ∈ [j+1, Θn]} Bt(k−1)` (positive epochs, entry
  threads `≤ Θn`).
- `Pool.P0256.fine_le`: the fine part is `≤ Σ_{j∈fine} x_j·S'·C_j·Σ_{k∈[j+1,Θn]} Bt(k−1)`.
- `Pool.P0256.restDsplit_le_count`: `fine_le` composed into `restDsplit` (the fine window part replaced by the count
  form), on fitting rounds.
- `Pool.P0256.restDsplit` (def) and `Pool.P0256.probe_pathD_split`: P0194's probing total ≤
  `κ·(BASE−ALG)[0,T) + restDsplit`. `restDsplit` = P0239's capped end term + coarse slack + fine window part +
  `S'(Σ_{fine} x_j)(ρ₀ + V[0,T) + c√T)`.
- `Pool.P0256.restDsplit_none`: with no fine thread, `restDsplit = P0239.restDcap` (consistency).
- `Pool.P0256.slot_expect_split`: P0233's `slot_expect_path` (path-dependent budgets `v`, `r`, same good event `G`
  and the same failure terms) with `restD` replaced by `restDsplit`. (CLAIMED, not composed
  in Lean here: P0246's machine-level assembly could use it in place of `slot_expect_path`.)

**Not done.** No parameter choice and no proof that the remaining terms are `Õ(√(nT))` for `parC`; the per-thread
arithmetic above (including the P0244/P0246 numbers) is CLAIMED. The exported expectation bound `slot_expect_split`
still contains the path-dependent fine window sum; the count form is the separate lemmas `fine_le` /
`restDsplit_le_count` (applied on the fitting event), and the count `C_j` vs `T/Bt j` is not formalized. The end term (P0239) and the walk/ALG side (P0249/P0250) are untouched. `C_j` vs
`T/Bt j` for P0065's clock is not formalized here.

**Tests (`Pool.P0256.Tests`).**
- `window_tight_par2`: on P0223's two-thread `par2`, the copy entering thread 1 at round 0 jumps into thread 0 at
  round 2, and its window `2` equals the occupancy bound `Bt 0 = 2`, so `window_le_occ` is tight.
- Instances with every parameter hypothesis discharged: `credit_D_split` on `par2` with thread 1 fine,
  `window_le_occ` on `par2`, `slot_expect_split` on P0233/P0239's consumer instance `parΛ`.
- Instances of `fine_le` (on `par2`, thread 1 fine) and `probe_pathD_split` (on `parΛ`, every parameter hypothesis
  discharged; run-dependent ones assumed).
- Illustration `shift_charged` (arithmetic only, NOT a negative control): the shift term's value `1` on `parΛ` with
  `ρ₀ = 2` when every thread is fine; it does not show the term is necessary.


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: PR.md, title (first clause)
Problem: The title asserts as fact that 'the credit term of P0194's probing bound is linear in T for round-unit families with sub-B_min threads (≈ S'·x_j·ρ₀ per jump, ≈ S'²T/Bt_j per fine thread)'. Nothing in the Lean proves this (no lower bound, no evaluation for P0244's parC or any family); the body itself labels this arithmetic CLAIMED. A limitation/CLAIMED status must appear in the title or first line; e.g. 'Split credit bound for P0194's probing term (fine threads charged by window length) — motivated by a CLAIMED linear-in-T cost of P0223's credit term for sub-B_min threads'.
Author (round 1): [fixed] Title rewritten: it now leads with what is proved (the split credit bound: credit_D_split, probe_pathD_split, slot_expect_split, count form) and states the linear-in-T charge only as the motivation, marked 'CLAIMED (arithmetic, not proved)' and as a property of P0223's credit UPPER bound.
Reviewer A (round 1): resolved — The revised title (header of this round) leads with the proved split credit bound and states the linear-in-T charge only as motivation, labelled 'CLAIMED (arithmetic, not proved)' and as a property of P0223's upper bound.
Reviewer B (round 1): resolved — The revised title (as shown in the discussion header) leads with the proved split credit bound and states the linear-in-T charge only as motivation, marked 'CLAIMED (arithmetic, not proved)' and as a property of P0223's upper bound.
Reviewer C (round 1): resolved — The revised title (shown in this round's header) leads with the proved split bound and labels the linear-in-T charge 'CLAIMED (arithmetic, not proved)' as a property of P0223's upper bound.

### Issue A2 (reviewer A, severity minor)
Location: PR.md, 'Proved' preamble ('pathwise statements need only fits before T')
Problem: Understates the hypotheses: probe_pathD_split also assumes P0203's slot good event (hgS) and P0216's B̂ good event (hgB), ALG's interval guarantees (hint, hA), hT, hL, hB, hlay, positive and antitone rates, cB ≥ 0 and Λ ≥ 0; credit_D_split assumes hint and hA. The sentence should list them or say 'besides P0223's hypotheses'.
Author (round 1): [fixed] The 'Proved' preamble now lists the hypotheses per lemma: credit_D_split/window_le_occ/fine_le/restDsplit_le_count need fits (plus credit_D's hypotheses incl. hint/hA for credit_D_split); probe_pathD_split has P0223's hypotheses (fits, P0203 slot and P0216 B̂ good events, hint, hA, 1 ≤ T, 0 < L, 0 < Bmin, LayOK, positive antitone rates, cB ≥ 0, Λ ≥ 0).
Reviewer A (round 1): resolved — Per the author the preamble now lists hypotheses per lemma; this matches the gate statements (credit lemmas need fits plus credit_D's hint/hA; probe_pathD_split carries the slot/B̂ good events, hint, hA and the parameter hypotheses).
Reviewer B (round 1): resolved — Per the author's revision the 'Proved' preamble now lists the hypotheses per lemma; this matches the printed statements (credit lemmas: fits + credit_D's hint/hA; probe_pathD_split: P0223's full list).
Reviewer C (round 1): resolved — The author reports per-lemma hypothesis lists. They match the gate statements: probe_pathD_split carries the slot/B̂ good events, hint, hA and the parameter hypotheses.

### Issue A3 (reviewer A, severity minor)
Location: PR.md, slot_expect_split bullet and problem section
Problem: 'P0246's machine-level assembly can use it in place of slot_expect_path without other changes' and the P0244/P0246 numerics are unverified forward claims (P0244/P0246 not in depends, no composition in Lean); they should be marked CLAIMED.
Author (round 1): [concede] The P0246 sentence is now marked CLAIMED ('not composed in Lean here'), and 'Not done' says the P0244/P0246 numbers are CLAIMED.
Reviewer A (round 1): resolved — The P0246 substitution sentence and the P0244/P0246 numbers are now marked CLAIMED / not composed in Lean.
Reviewer B (round 1): resolved — The P0246 substitution claim is now marked CLAIMED / not composed in Lean, and the P0244/P0246 numbers are listed under 'Not done' as CLAIMED.
Reviewer C (round 1): resolved — The P0246 sentence and the P0244/P0246 numerics are marked CLAIMED and 'not composed in Lean here'.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0256.fine_le, Pool.P0256.probe_pathD_split
Problem: Test coverage only: fine_le (the count form that carries the claimed ≈ 2S'·x_j·T cost per fine thread) and probe_pathD_split are never instantiated, so joint satisfiability of their hypotheses (hB : ∀ i, 0 < Bt i, hΘ, hfit together with the good events) is only documented indirectly through slot_expect_split. The statements themselves are correct.
Author (round 1): [fixed] Tests.lean now instantiates fine_le on par2 (thread 1 fine; epochs, entry-thread bound and rates discharged; fits assumed) and probe_pathD_split on parΛ (every parameter hypothesis discharged; fits, good events and ALG guarantees assumed).
Reviewer A (round 1): resolved — Checked Tests.lean: new examples instantiate fine_le on par2 (line 54) and probe_pathD_split on parΛ (line 63) with the parameter hypotheses discharged.
Reviewer B (round 1): resolved — Tests.lean now instantiates fine_le on par2 (thread 1 fine, epochs/entry bound/rates discharged) and probe_pathD_split on parΛ (all parameter hypotheses discharged, run-dependent ones as hypotheses); checked in the current Tests.lean.
Reviewer C (round 1): resolved — Tests.lean now has examples instantiating fine_le on par2 and probe_pathD_split on parΛ (lines 54 and 63), with the parameter hypotheses discharged.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0256.Tests.shift_charged
Problem: Labelled a 'negative control' but it is an arithmetic identity about a constant (S'·Σ x·ρ₀ = 1 on parΛ); it does not show any statement or definition of the PR failing on an input where it should fail. Wording/coverage only.
Author (round 1): [concede] shift_charged is relabelled an 'Illustration (arithmetic only, NOT a negative control)' in Tests.lean and PR.md; it does not show the term is necessary.
Reviewer A (round 1): resolved — shift_charged is relabelled 'Illustration (not a negative control)' in Tests.lean (line 82).
Reviewer B (round 1): resolved — shift_charged is relabelled 'Illustration (not a negative control)' in Tests.lean with an explicit disclaimer that it does not show necessity.
Reviewer C (round 1): resolved — shift_charged is relabelled 'Illustration (not a negative control)' in Tests.lean (line 82).

### Issue B3 (reviewer B, severity minor)
Location: PR.md title
Problem: The title asserts as a fact that 'The credit term of P0194's probing bound is linear in T for round-unit families with sub-B_min threads (≈ S'·x_j·ρ₀ per jump, ≈ S'²T/Bt_j per fine thread)'. No declaration proves this (nothing lower-bounds credit_D's charge or evaluates it at P0244's parC); the body correctly labels this arithmetic CLAIMED. The title should mark it CLAIMED (as P0239's title does for its motivation) or lead with what is proved (the split credit bound).
Author (round 1): [fixed] Same fix as A1: the title leads with the proved split bound; the linear-in-T statement is labelled CLAIMED arithmetic on an upper bound.
Reviewer A (round 1): resolved — Same title fix as A1.
Reviewer B (round 1): resolved — Same fix as A1; the title no longer asserts the CLAIMED arithmetic as fact.
Reviewer C (round 1): resolved — Same title fix as A1.

### Issue B4 (reviewer B, severity minor)
Location: PR.md 'Proved' header
Problem: 'pathwise statements need only fits before T' is true for credit_D_split, window_le_occ and fine_le, but probe_pathD_split also needs P0203's slot and P0216's B̂ good events and ALG's interval guarantees (hint, hA). Wording should restrict the remark to the credit lemmas.
Author (round 1): [fixed] Same fix as A2: the remark now distinguishes the credit lemmas (fits) from probe_pathD_split (P0223's full hypothesis list).
Reviewer A (round 1): resolved — Same fix as A2.
Reviewer B (round 1): resolved — Same fix as A2.
Reviewer C (round 1): resolved — Same fix as A2.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0256.Tests.shift_charged
Problem: The test labelled a negative control ('the split is not free') only evaluates the arithmetic expression S'·(Σ_{fine} x_j)·(ρ₀ + V + c√T) = 1 on parΛ's numbers. It does not involve restDsplit, credit_D_split or probe_pathD_split, so it shows no behaviour of a PR declaration, and nothing shows the shift term is necessary (e.g. an instance where F[0,T) < 0 and dropping the term breaks the bound). Test-coverage / labelling point only.
Author (round 1): [concede] Relabelled as an illustration (see B2). I did not add a necessity control for the shift term; the PR does not claim necessity.
Reviewer A (round 1): resolved — Relabelled as an illustration; the PR does not claim necessity of the shift term.
Reviewer B (round 1): resolved — Relabelled as an illustration; the PR does not claim necessity of the shift term, so no control of necessity is required.
Reviewer C (round 1): resolved — Relabelled as an illustration. The PR does not claim the shift term is necessary, so no necessity control is required.

### Issue C2 (reviewer C, severity minor)
Location: Split.lean module docstring and fine_le docstring
Problem: Two asymptotic claims motivate the PR but are not Lean statements: that P0223's credit term is ≈ S'²T/Bt_j, i.e. linear in T for round-unit families; and that for dyadic epochs C_j·Bt_j ≲ T and the inner sum is ≤ 2Bt_j, so a fine thread costs ≲ 2S'x_jT. Nothing in the PR proves either, and fine_le's bound is not composed with a count of C_j. They should be marked CLAIMED or informal wherever they appear as results.
Author (round 1): [fixed] Split.lean module docstring now says the S'^2 T/Bt_j charge is 'CLAIMED arithmetic on the upper bound; nothing here proves a lower bound', and fine_le's docstring marks the dyadic estimate (inner sum ≤ 2 Bt_j, C_j Bt_j ≲ T, ≲ 2S' x_j T) as 'Informally (CLAIMED, not proved here)'.
Reviewer A (round 1): resolved — Split.lean's module docstring and fine_le's docstring now mark the asymptotic estimates as CLAIMED / informal (checked in the current file).
Reviewer B (round 1): resolved — Split.lean's module docstring (line 12) and fine_le's docstring (line 173) now mark the asymptotic estimates as CLAIMED / informal; verified in the current file.
Reviewer C (round 1): resolved — Split.lean's module docstring (line 12) and fine_le's docstring (line 173) now mark both asymptotic statements CLAIMED / informal.

### Issue C3 (reviewer C, severity minor)
Location: Split.lean / Pool.P0256.fine_le vs restDsplit
Problem: restDsplit carries the fine part as the raw window sum Σ_{j∈fine} x_j·Σ_{Wj}(t − E x), and fine_le's count form is a separate lemma never composed into probe_pathD_split or slot_expect_split. The expectation bound therefore still contains a path-dependent window sum, and a user must apply fine_le under the fitting/good event themselves. This is not a defect, but the 'by counts' bound is not part of the exported expectation statement.
Author (round 1): [fixed] Added Pool.P0256.restDsplit_le_count, which composes fine_le into restDsplit on the fitting event (the fine window part replaced by the count form). 'Not done' now states that slot_expect_split's exported bound still contains the path-dependent window sum and that the count form is applied via fine_le/restDsplit_le_count; the C_j vs T/Bt_j count is not formalized.
Reviewer A (round 1): resolved — restDsplit_le_count (Split.lean line 267) composes fine_le into restDsplit on fitting paths: restDsplit ≤ restDsplit − fine window part + fine count part, a direct consequence of fine_le; the remaining gaps (C_j count, window sum in slot_expect_split) are stated as not done.
Reviewer B (round 1): resolved — Added restDsplit_le_count (restDsplit ≤ restDsplit − fine window part + fine count part on fitting paths), which composes fine_le into restDsplit; 'Not done' states the exported expectation bound keeps the window sum. Statement checked.
Reviewer C (round 1): resolved — restDsplit_le_count (in the gate report) replaces the fine window part of restDsplit by fine_le's count form on fitting paths. It is a direct composition (restDsplit ≤ restDsplit − windowPart + countPart), and 'Not done' states that slot_expect_split itself keeps the window sum.

### Issue C4 (reviewer C, severity minor)
Location: PR.md title
Problem: The title asserts 'The credit term of P0194's probing bound is linear in T for round-unit families with sub-B_min threads (≈ S'·x_j·ρ₀ per jump, ≈ S'²T/Bt_j per fine thread)' as an established fact. No Lean declaration proves any lower bound or linear growth of the credit term: P0223's credit_D is an UPPER bound, and that its charge is linear in T is arithmetic on that upper bound, which the body itself calls CLAIMED. Per the claim-discipline rules a limitation must be named in the first line. The title should say e.g. 'P0223's credit bound charges ≈ S'²T/Bt_j per fine thread (CLAIMED arithmetic)' or drop the claim and lead with what is proved (the split bound).
Author (round 1): [fixed] Same fix as A1/B3.
Reviewer A (round 1): resolved — Same title fix as A1.
Reviewer B (round 1): resolved — Same fix as A1/B3.
Reviewer C (round 1): resolved — Same title fix as A1.

### Issue C5 (reviewer C, severity minor)
Location: PR.md, slot_expect_split bullet
Problem: 'P0246's machine-level assembly can use it in place of slot_expect_path without other changes' is not proved by any declaration here (there is no composed P0246-style statement). Mark it CLAIMED or remove it.
Author (round 1): [concede] Marked CLAIMED and 'not composed in Lean here' (see A3).
Reviewer A (round 1): resolved — Marked CLAIMED and not composed in Lean (same as A3).
Reviewer B (round 1): resolved — Marked CLAIMED and 'not composed in Lean here' (same as A3).
Reviewer C (round 1): resolved — Marked CLAIMED and not composed (see A3).

### Issue C6 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0256.Tests.shift_charged and PR.md Tests bullet
Problem: Carried from step 1. The 'negative control' only evaluates the arithmetic value 1·(1/2)·2 = 1 of the shift expression on parΛ's numbers. It does not involve any PR declaration and does not show that the shift term is necessary (e.g. a case with (BASE − ALG)[0,T) < 0 where dropping it fails). It should be relabelled as an illustration, or replaced by a real control.
Author (round 1): [concede] Relabelled as an illustration, see B2/C1.
Reviewer A (round 1): resolved — Same as B2/C1: relabelled as an illustration.
Reviewer B (round 1): resolved — Same as B2/C1: relabelled illustration, no necessity claim.
Reviewer C (round 1): resolved — Same as B2/C1.

### Issue C7 (reviewer C, severity minor)
Location: PR.md 'Proved' / Pool.P0256.fine_le
Problem: Carried from step 1. fine_le's count form is never composed into restDsplit, probe_pathD_split or slot_expect_split. The exported expectation bound still contains the path-dependent window sum, so the description's '≤ x_j·S'·C_j·2Bt_j' per fine thread requires the user to apply fine_le (and a C_j count, not formalized) separately. A one-line note in 'Not done' would make this explicit.
Author (round 1): [fixed] See C3: restDsplit_le_count composes the count form; the 'Not done' section now says explicitly that the exported expectation bound keeps the path-dependent window sum and that C_j is not formalized.
Reviewer A (round 1): resolved — Same as C3: restDsplit_le_count composes the count form; the unformalized C_j count is disclosed.
Reviewer B (round 1): resolved — Same as C3: restDsplit_le_count composes the count form; the remaining C_j count is disclosed as not formalized.
Reviewer C (round 1): resolved — Same as C3: restDsplit_le_count composes the count form, and the remaining gap (C_j vs T/Bt_j, the window sum in the exported expectation) is stated in 'Not done'.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is correct and meaningful: a valid split of P0223's credit sum (window-length bound on chosen fine threads via lead_le_len and the occupancy bound window_le_occ, P0162 elsewhere), the coefficient shift into restDsplit, the composed count form restDsplit_le_count, and the expectation form slot_expect_split, with consistency (restDsplit_none) and instantiation tests for every main lemma. The only defects were description-level overclaims (title, hypothesis list, forward claims), all fixed in the revision.
- Reviewer B: accept — The Lean statements are correct and mean what the description says: split credit bound (window-length bound on any chosen fine threads, P0162 on the rest), occupancy window bound, count form composed into restDsplit (restDsplit_le_count), pathwise and expectation probing bounds, consistent with P0239 when no thread is fine. All issues were wording/coverage and are fixed or conceded in the current revision; no evidence of a defect was filed.
- Reviewer C: accept — The Lean is correct and says what the revised description claims. It proves the split credit bound (credit_D_split), lead ≤ window length, the occupancy window bound, the count form composed into restDsplit (restDsplit_le_count), and the pathwise and in-expectation probing bounds with κ unchanged. The title overclaim that motivated my provisional reject is fixed: the linear-in-T charge is now labelled CLAIMED arithmetic on an upper bound. All other issues were wording or coverage points and are resolved.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands