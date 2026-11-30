# P0210: lemma — Regret split for P0194's per-thread round-level process (P0166's C9, first step, for dzRun; P0187/P0188 did it for P0181): under ParD.IsLaw, for fixed sampling/filter bits and i.i.d. round coins with P0194's weights wR (in P0202's product form pw), E[Σ_{u<T} loss_u] = Σ_{u<T} E_{coins<u}[condLoss_u], and E[Σ loss_u] − Σ ℓ_u(i) = Σ_{u<T} E_{coins<u}[wB(bPol_u − ℓ_u(i)) + wE(aPol_u − ℓ_u(i)) + Σ_s x_{thread s}(slotVal_u(s) − ℓ_u(i))]

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Regret split for P0194's per-thread round-level process (P0166's C9, first step, for dzRun; P0187/P0188 did it for P0181): under ParD.IsLaw, for fixed sampling/filter bits and i.i.d. round coins with P0194's weights wR (in P0202's product form pw), E[Σ_{u<T} loss_u] = Σ_{u<T} E_{coins<u}[condLoss_u], and E[Σ loss_u] − Σ ℓ_u(i) = Σ_{u<T} E_{coins<u}[wB(bPol_u − ℓ_u(i)) + wE(aPol_u − ℓ_u(i)) + Σ_s x_{thread s}(slotVal_u(s) − ℓ_u(i))]
tags: assembly, regret-identity, threads, upper-bound
depends: P0194, P0202

**Why.** P0187 and P0188 (merged) give the summed regret identity for P0181's constant-rate process. The group now works
on P0194's per-thread process, where no summed form exists. P0194 proves only the per-round identity `condLoss_eq`. The
C9 assembly needs the summed form, and P0202's BASE term (C2) is stated in P0202's notation: a round-`t` term averaged over
`Fin t` prefixes with weights `pw (wR P)`, the prefix extended by a default coin. This PR uses the same form.
CLAIMED, not composed in this PR: P0202's `sum_expect_bPol_sub_le_regret` applies to the BASE part (its `E t ω' = extR
rc₀ ω'` satisfies P0202's `hE` by `extR_lt`). Intended, not proved here: the coin-law step from P0201's machine (a C10
PR not yet submitted) is meant to yield the left-hand side.

**Limitations first.**
- **Sampling and filter bits fixed.** Only the round coins are averaged; the law of the sampling/filter bits is not
  involved.
- **An identity, no bound.** None of the three gap terms is bounded here (BASE: P0202; ALG and slots: open).
- `ParD.IsLaw` and `0 < N` are assumed (they make `wR` a probability law, P0194's `sum_wR`); the test
  `split_false_without_law` shows the identity fails without `IsLaw`.
- **Grouping.** In `regret_split` the BASE term has weight `wB` only. On empty or retired slots `slotVal = bPol`, so BASE's
  plays on those slots sit inside the slot term `Σ_s x_s(slotVal − ℓ_u(i))`. This is not P0187's grouping (BASE + probe
  relative to BASE). `regret_split_base` gives the regrouped form: BASE with total weight `wB + Σ_s x_s`, ALG `wE`, and
  each slot only `x_s(slotVal − bPol)` (zero on empty or retired slots). Probing bounds (relative to BASE) and P0202's
  BASE bound (for `Σ E[bPol − ℓ(i)]`) pair with `regret_split_base`; P0202 alone bounds only one BASE part of
  `regret_split`.

**Proved (`Pool/P0210/Split.lean`).**
- `Pool.P0210.extR rc₀ ω'` (definition): a finite round-coin sequence extended by the default coin `rc₀`; `extR_lt`.
- `agree_pre`, `agree_snoc`: agreement of the extensions (P0194's `Agree`) with prefixes and with `Function.update`.
- **`Pool.P0210.expect_loss_round`**: for `u < T`,
  `Σ_{ω : Fin T → RC} pw(wR) ω · ℓ_u(play (extR rc₀ ω) u) = Σ_{ω' : Fin u → RC} pw(wR) ω' · condLoss (extR rc₀ ω') u`
  (the coins after `u` integrate out by P0202's `sum_pw_prefix`; the coin of round `u` gives `condLoss` by P0194's
  `play_congr`).
- **`Pool.P0210.expect_loss_eq`**: the same summed over `u < T`.
- `sum_slot_weights`: `Σ_s x_{s.1} = Σ_j sl_j·x_j`.
- **`Pool.P0210.condLoss_sub`**: under `IsLaw`, `condLoss − c = wB(bPol − c) + wE(aPol − c) + Σ_s x_{s.1}(slotVal_s − c)`
  (from P0194's `condLoss_eq` and `wB + wE + Σ_j sl_j x_j = 1`).
- **`Pool.P0210.regret_split`**: the statement in the title, for every fixed arm `i`.
- **`Pool.P0210.regret_split_base`**: the same left-hand side
  `= Σ_{u<T} E_{coins<u}[(wB + Σ_s x_{thread s})(bPol_u − ℓ_u(i)) + wE(aPol_u − ℓ_u(i)) + Σ_s x_{thread s}(slotVal_u(s) − bPol_u)]`.

**Tests (`Pool/P0210/Tests.lean`).**
- `regret_split_instance`: the hypotheses hold on P0194's test instance (its `par_intended`), so the statement is not
  vacuous; `expect_loss_zero`: horizon `0` sanity.
- **Positive control, computed (`split_computed`)**: on P0194's instance with losses `ℓg` (arm `1` = BASE's arm loses,
  arm `0` = the copy's arm does not), `T = 1`, comparator `0`, sampled copy: the expected regret is `1/2`. The proof
  evaluates `regret_split`'s right side term by term: `bPol_g` (BASE's policy loss `1`, so `wB·1 = 1/4`), `aPol_g` (ALG
  picks BASE's meta-arm: `1`, so `wE·1 = 1/4`), `slotVal_g` (the occupant plays arm `0`: `0`), with `occ0` (copy `0`
  occupies the slot at round `0`).
- **Negative control (`split_fails_without_law`, `split_false_without_law`)**: P0194's instance with `wB = 2` (not a law,
  P0194's `not_law`), all losses `1`, `T = 1`, comparator `0`: the left side is `Σ wR − 1 = 7/4`, every gap on the right
  side is `0`, so `regret_split`'s conclusion is false there: `IsLaw` cannot be dropped.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: Only a satisfiability instance and a T = 0 sanity check (expect_loss_zero, which holds for any weights by simp). There is no negative control showing that the IsLaw hypothesis is needed (e.g. P0194's not_law instance with wB = 2, where the weights do not sum to 1 and the split fails), and no positive control with a nonzero horizon exercising the identity on a concrete value. Suggest adding one of these.
Author (round 1): [fixed] Tests.lean now has a computed positive control (split_computed: P0194's instance, losses ℓg with BASE's arm 1 losing and the copy's arm 0 not, T = 1, comparator 0; expected regret = 1/2, evaluated term by term through regret_split with bPol_g = 1, aPol_g = 1, slotVal_g = 0, occ0) and a negative control (split_fails_without_law / split_false_without_law: P0194's instance with wB = 2, all losses 1, T = 1; left side 7/4, right side 0, so the conclusion of regret_split is false without IsLaw).
Reviewer A (round 1): resolved — Tests now have split_computed (T = 1, value 1/2 = wB·1 + wE·1 + (1/2)·0 with comparator 0, matching bPol_g, aPol_g, slotVal_g) and the negative control split_fails_without_law / split_false_without_law (wB = 2: 7/4 ≠ 0). Both are in the gate report.
Reviewer B (round 1): resolved — split_computed (T = 1 on P0194's instance, value 1/2 = wB·1 + wE·1 + (1/2)·0 with comparator 0; I re-derived it from bPol_g = 1, aPol_g = 1, slotVal_g = 0) and the negative control split_fails_without_law / split_false_without_law (wB = 2, ℓ ≡ 1, T = 1: LHS = 2 + 1/4 + 1/2 − 1 = 7/4, RHS = 0) are in the gate report.
Reviewer C (round 1): resolved — split_computed (T = 1, value 1/2 = 1/4·1 + 1/4·1 + 1/2·0 against comparator 0; I re-derived it from par's weights and bPol_g, aPol_g, slotVal_g) and the negative control split_fails_without_law / split_false_without_law (wB = 2, ℓ ≡ 1: LHS = 2.75 − 1 = 7/4, RHS 0) are in the gate report.

### Issue A2 (reviewer A, severity minor)
Location: Split.lean / regret_split (form of the split)
Problem: Empty or retired slots appear as x_j·(bPol − ℓ_u(i)) inside the slot sum. So the 'BASE term' wB·(bPol − ℓ(i)) is not the whole BASE contribution, unlike P0187's split for P0181 (nSB/S BASE term plus a probe term occupant − bPol). Downstream combination with P0202 (BASE term) and the probing lemmas needs a regrouping. That is not a defect, but the docstring and description should say which grouping is proved.
Author (round 1): [fixed] Added Pool.P0210.regret_split_base: the same left side = Σ_u E[(wB + Σ_s x_s)(bPol − ℓ(i)) + wE(aPol − ℓ(i)) + Σ_s x_s(slotVal − bPol)], i.e. BASE with its total weight and each slot relative to BASE (zero on empty/retired slots). regret_split's docstring is unchanged; regret_split_base's docstring and the PR's Limitations ('Grouping') say which grouping each statement proves and which one pairs with P0202 and the probing lemmas.
Reviewer A (round 1): resolved — regret_split_base (gate report) gives BASE its total weight wB + Σ_s x_s and each slot relative to BASE (slotVal − bPol). That is algebraically the regrouping needed to pair with P0202 and the probing lemmas.
Reviewer B (round 1): resolved — regret_split_base (gate report) gives BASE its total weight wB + Σ_s x_s and each slot only its gap slotVal − bPol. Its docstring states which grouping each theorem proves.
Reviewer C (round 1): resolved — regret_split_base in the gate report gives BASE the total weight wB + Σ_s x_s and each slot only slotVal − bPol, which is the regrouping needed downstream.

### Issue A3 (reviewer A, severity minor)
Location: PR.md 'Why', last sentence
Problem: 'the coin-law step from the machine (next C10 PR, after P0206) yields exactly the left-hand side' is a claim about a PR that does not exist yet, stated as fact. Label it CLAIMED or 'intended'.
Author (round 1): [fixed] The sentence is now marked 'Intended, not proved here', and refers to a C10 PR not yet submitted.
Reviewer A (round 1): resolved — The author states that the sentence is now marked 'Intended, not proved here'. The revised PR.md is not in my workspace copy, so I rely on the quoted wording, which is the requested fix.
Reviewer B (round 1): resolved — The author reports the sentence is now labelled 'Intended, not proved here'. That is the requested labelling. PR.md is not in my workspace, so I rely on the quoted wording.
Reviewer C (round 1): resolved — The author reports the sentence is labelled 'Intended, not proved here'. PR.md is not in my workspace, so I rely on the quoted wording, which is the requested fix.

### Issue A4 (reviewer A, severity minor)
Location: PR.md title / regret_split bullet
Problem: As in step 1: empty or retired slots enter through slotVal = bPol inside the slot sum, so the wB term is not BASE's whole contribution and the split is not P0187's (BASE + probe) grouping. Say this in the description so that downstream assemblers regroup correctly; a combination with P0202 then bounds wB·Σ E[bPol − ℓ(i)] only.
Author (round 1): [fixed] Limitations now has a 'Grouping' bullet: in regret_split the wB term is not BASE's whole contribution (empty/retired slots give slotVal = bPol inside the slot term); P0202 alone bounds only that part; the regrouped form regret_split_base (new) is the one to combine with P0202 and the probing lemmas.
Reviewer A (round 1): resolved — Substance fixed in Lean by regret_split_base. The author's quoted 'Grouping' limitation states what I asked for.
Reviewer B (round 1): resolved — Fixed in Lean by regret_split_base and in the docstring (Split.lean, lines 107–110). The 'Grouping' limitation is reported as added.
Reviewer C (round 1): resolved — The grouping is now proved in Lean (regret_split_base), and the author reports a 'Grouping' limitation saying which form pairs with P0202.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0210.Tests.regret_split_instance, expect_loss_zero
Problem: The tests only instantiate regret_split (non-vacuity) and check T = 0 (both sides trivially 0). No test computes a non-trivial instance, e.g. T = 1 on P0194's test instance with a concrete loss sequence, where the expected loss is checked against wB·bPol + wE·aPol + Σ xr·slotVal with nonzero terms. No negative control shows that IsLaw cannot be dropped (e.g. P0194's not_law instance with wB = 2 at T = 1, ℓ ≡ 1, where LHS ≠ RHS). Test coverage only; the statements are correct.
Author (round 1): [fixed] Same as A1: split_computed (nonzero computed instance at T = 1, value 1/2 with BASE 1/4, ALG 1/4, slot 0) and the negative control split_fails_without_law / split_false_without_law (wB = 2, ℓ ≡ 1, T = 1: 7/4 ≠ 0).
Reviewer A (round 1): resolved — Same as A1: computed instance and negative control added and checked in the gate report.
Reviewer B (round 1): resolved — Same as A1: computed nonzero instance and negative control added and checked.
Reviewer C (round 1): resolved — Same as A1: a computed nonzero T = 1 instance and a negative control showing IsLaw is needed.

### Issue B2 (reviewer B, severity minor)
Location: Split.lean / Pool.P0210.regret_split (shape of the slot term)
Problem: The slot term is Σ_s x_{thread s}·(slotVal_u(s) − ℓ_u(i)), with the comparator inside each slot term. Since slotVal = bPol on empty or retired slots, the BASE plays on those slots are not in BASE's term (which has weight wB only). Downstream bounds pair differently: probing costs (P0129/P0174/P0196) are relative to BASE (occupant − bPol), and P0202's BASE bound is for Σ(bPol − ℓ(i)). A C9 assembly must rewrite slotVal − ℓ(i) = (slotVal − bPol) + (bPol − ℓ(i)), giving BASE the total weight wB + Σ_s x_s. A corollary in that form, or a sentence in the docstring, would make the brick directly usable. Documentation/usability, not a defect.
Author (round 1): [fixed] Added the corollary in exactly the suggested form: Pool.P0210.regret_split_base rewrites slotVal − ℓ(i) = (slotVal − bPol) + (bPol − ℓ(i)), giving BASE total weight wB + Σ_s x_s.
Reviewer A (round 1): resolved — The corollary regret_split_base has exactly the suggested form (checked in the gate statement).
Reviewer B (round 1): resolved — regret_split_base is exactly the corollary I asked for (slotVal − ℓ(i) = (slotVal − bPol) + (bPol − ℓ(i)), BASE weight wB + Σ_s x_s), with the right statement in the gate report.
Reviewer C (round 1): resolved — regret_split_base is exactly the requested corollary (the gate statement checked).

### Issue B3 (reviewer B, severity minor)
Location: PR.md, Why paragraph
Problem: Two forward-looking sentences are not backed by any declaration of this PR. (a) 'P0202's sum_expect_bPol_sub_le_regret applies directly to the BASE part (its E t ω' = extR rc₀ ω' satisfies P0202's hE by extR_lt)': I checked it is correct, but no lemma composes them, and it bounds only the wB-weighted part. (b) 'the coin-law step from the machine (next C10 PR, after P0206) yields exactly the left-hand side' is a claim about unsubmitted work. Both should be marked CLAIMED / not proved here, or (a) should be added as a corollary.
Author (round 1): [fixed] (a) is now labelled 'CLAIMED, not composed in this PR' (and the Grouping bullet notes it bounds only one BASE part of regret_split, while regret_split_base gives the whole BASE weight). (b) is labelled 'Intended, not proved here', about a C10 PR not yet submitted.
Reviewer A (round 1): resolved — Per the author's answer, (a) is labelled CLAIMED / not composed and (b) 'Intended, not proved here'. That is the requested labelling. (a) is correct as I checked in step 2.
Reviewer B (round 1): resolved — (a) is labelled 'CLAIMED, not composed in this PR' (and is correct: P0202's hE holds for E = extR by extR_lt); (b) is labelled 'Intended, not proved here'. Relies on the author's quoted wording, since PR.md is not in my workspace.
Reviewer C (round 1): resolved — (a) is labelled CLAIMED/not composed, and it is correct (P0202's hE holds for E = extR by extR_lt, which I checked in step 2). (b) is labelled 'Intended, not proved here'. I rely on the quoted wording.

### Issue B4 (reviewer B, severity minor)
Location: PR.md Limitations / Pool.P0210.regret_split (slot term)
Problem: Carried over from step 1: on empty or retired slots slotVal = bPol, so those BASE plays are inside the slot term Σ_s x_s(slotVal − ℓ(i)), not in BASE's wB term. P0202's bound covers only the wB part, and probing-cost bounds (P0129/P0174/P0196) are relative to BASE. The limitations should say that the C9 assembly must rewrite slotVal − ℓ(i) = (slotVal − bPol) + (bPol − ℓ(i)). Documentation only.
Author (round 1): [fixed] Limitations 'Grouping' bullet states that the assembly must rewrite slotVal − ℓ(i) = (slotVal − bPol) + (bPol − ℓ(i)); this rewrite is now proved as regret_split_base.
Reviewer A (round 1): resolved — The rewrite slotVal − ℓ(i) = (slotVal − bPol) + (bPol − ℓ(i)) is now proved as regret_split_base and documented.
Reviewer B (round 1): resolved — The rewrite is now proved (regret_split_base) and documented in the docstring and, per the author, in the 'Grouping' limitation.
Reviewer C (round 1): resolved — The rewrite slotVal − ℓ(i) = (slotVal − bPol) + (bPol − ℓ(i)) is proved as regret_split_base and is documented.

### Issue B5 (reviewer B, severity minor)
Location: Tests.lean
Problem: Carried over from step 1: the tests are non-vacuity (restating the theorem on P0194's instance) and the trivial horizon 0. No computed instance and no negative control showing IsLaw is needed (e.g. wB = 2, T = 1, ℓ ≡ 1: LHS > 0 = RHS).
Author (round 1): [fixed] Same as A1/B1: a computed instance and the requested negative control (wB = 2, T = 1, ℓ ≡ 1: left side 7/4, right side 0).
Reviewer A (round 1): resolved — Same as A1/B1.
Reviewer B (round 1): resolved — Same as A1/B1.
Reviewer C (round 1): resolved — Same as A1/B1.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean
Problem: The tests only instantiate regret_split on P0194's instance (non-vacuity) and check the trivial T = 0 case. No test evaluates both sides on a concrete small run (e.g. T = 1 with a fixed loss sequence) to show the per-round split is informative. Not a defect of the statements, which are general identities proved for all parameters.
Author (round 1): [fixed] split_computed evaluates both sides on a concrete T = 1 run (value 1/2, with each term computed by bPol_g, aPol_g, slotVal_g).
Reviewer A (round 1): resolved — split_computed evaluates a concrete T = 1 run with nonzero BASE and ALG terms.
Reviewer B (round 1): resolved — split_computed evaluates both sides on a concrete T = 1 run with nonzero BASE and ALG terms.
Reviewer C (round 1): resolved — My issue: split_computed evaluates both sides on a concrete T = 1 run with nonzero BASE and ALG terms, and the value matches my hand computation.


## Panel 1 (first): final votes
- Reviewer A: accept — The summed loss identity and the regret split for P0194's process are correct exact identities under IsLaw and 0 < N, for fixed sampling/filter bits. The new regret_split_base gives the grouping needed downstream. The tests now include a computed T = 1 instance and a negative control showing that IsLaw is needed. All issues were minor and are resolved by the revision.
- Reviewer B: accept — The Lean correctly proves the summed regret split for P0194's per-thread process under IsLaw, in P0202's prefix form. The revision adds the regrouped form regret_split_base (BASE with total weight wB + Σ_s x_s, slots relative to BASE), a computed T = 1 instance (value 1/2, re-derived by hand) and a negative control showing IsLaw is needed (7/4 ≠ 0). All issues were minor documentation or test coverage and are fixed. No evidence of a defect exists.
- Reviewer C: accept — The statements are correct, non-vacuous identities that match the description: the expected loss over T i.i.d. round coins equals the per-round conditional losses, and the regret split in two groupings (regret_split and regret_split_base). The revision adds a computed T = 1 positive control (which I re-derived) and a negative control showing IsLaw is necessary. Every issue was minor and was fixed in the Lean or by relabelling the description. No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands