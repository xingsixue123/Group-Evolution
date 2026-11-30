# P0124: lemma — High-probability regret of subsampled play (P0101's G3, base-learner form, part 2 of 2): if a homogeneous A has WhpRegret B w.p. ≥ 1−δA on every sequence and horizon ≤ H, then Sub(A,γ) has WhpRegret B/γ + 4√(T L/γ) w.p. ≥ 1−δA−3δ at each horizon m ≤ T separately, under H ≥ 2γT + L, 0 < L ≤ γT, T ≤ R (L = log(1/δ)); P0110's EXP3-IX satisfies the hypothesis, giving whp subsampled EXP3-IX

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: High-probability regret of subsampled play (P0101's G3, base-learner form, part 2 of 2): if a homogeneous A has WhpRegret B w.p. ≥ 1−δA on every sequence and horizon ≤ H, then Sub(A,γ) has WhpRegret B/γ + 4√(T L/γ) w.p. ≥ 1−δA−3δ at each horizon m ≤ T separately, under H ≥ 2γT + L, 0 < L ≤ γT, T ≤ R (L = log(1/δ)); P0110's EXP3-IX satisfies the hypothesis, giving whp subsampled EXP3-IX
tags: concentration, boosting, subsampling, infrastructure
depends: P0114, P0110, P0055, P0039, P0023, P0018, P0012, P0001

**Limitations up front.**
- This is infrastructure: high-probability bookkeeping for known constructions (subsampled play, EXP3-IX). It is not
  a new rate.
- It closes P0101's (G3) **only in its base-learner form**. A whp bound for the subsampled instance follows from a
  whp bound for the instance it subsamples, in the same `Pool.P0114.WhpRegret` form, so it can be iterated. G3 for
  the actual recursive instance of P0101 also needs a whp bound for that instance's own pool design, which is open
  (P0101 G1/G2, P0107, P0108, P0117). For EXP3-IX as the base, this PR gives the whp bound end to end.
- The hypothesis on A is uniform over loss sequences, because Sub runs A on a random compressed sequence.
- `WhpRegret` bounds the failure probability at **each** horizon m ≤ T **separately** (prefixes [0, m) of one run).
  It is not uniform over all m at once, and it is not a bound on an arbitrary epoch [a, a+B). The selection-robust
  form that P0101's G3 uses (bad epochs selected by realized performance) needs restarts at epoch starts plus a union
  bound over epochs, which multiplies the δ budget by the number of epochs. That step is **not** formalized here.
- The side conditions 0 < log(1/δ) ≤ γT (δ < 1, T ≥ log(1/δ)/γ) and T ≤ R rule out short horizons and small
  counters.
- The bounds hold for the realized-loss counter of P0114's `withLoss`, which needs capacity R ≥ T. The counter is
  an analysis device: `withLoss_eq_augment` (P0114) shows it does not change play.

## Main results
Notation: `Sub A γ` is P0055's subsampled play, `WhpRegret M R H i B δ` is P0114's predicate, `L = log(1/δ)`.

- **`Pool.P0124.whp_Sub_tuned`**. Hypotheses: A homogeneous, 0 < γ ≤ 1, T ≤ R, `WhpRegret A R H i B δA`, δ > 0,
  0 < L ≤ γT, and H ≥ 2γT + L. Conclusion:
  `WhpRegret (Sub A γ) R T i (B/γ + 4√(T·L/γ)) (δA + 3δ)`.
- **`Pool.P0124.whp_Sub`**: the same with free Freedman parameters κ₁ ∈ (0,1] and κ₃ ∈ (0,γ], at every horizon
  t ≤ T. The threshold is `B/γ + (κ₁t/γ + L/κ₁) + (κ₃t/γ + L/κ₃)`.
- **`Pool.P0124.exp3ix_whpRegret`**. P0110's machine (η, γ, ε, K, R0) satisfies
  `WhpRegret … R' H i (log n/η + (γ+η/2)(nH + L/(2γ)) + H(1+γ)ε + L/(2γ)) (2δ)`, given `H·Mb γ ε ≤ K`, H ≤ R0 and
  H ≤ R'. The proof shows that its internal loss counter and the `withLoss` counter agree on reachable states
  (`Pool.P0124.counters_agree`), then applies P0110's `regret_whp` at every horizon m ≤ H with Σ_j L_j(m) ≤ nH.
- **`Pool.P0124.sub_exp3ix_whp`**: the composition, i.e. whp subsampled EXP3-IX. With EXP3-IX tuned to horizon
  H ≈ 2γ'T, the threshold is about √(nH log n)/γ' + (√(nH)/γ')·L + 4√(TL/γ') = Õ(√(nT/γ')).

## Proof structure
**The analysis machine `Pool.P0124.Nan`** (`Whp.lean`) is Sub with four ghosts: the learning-round count m, arm i's
loss on learning rounds Ll, A's own counter rL (updated only on learning rounds), and Sub's realized loss rS.
- `Pool.P0124.stateDist_proj` and `Pool.P0124.stateDist_fst`, via P0114's lumping lemma: its projections are
  `withLoss (Sub A γ) R` and P0114's `SubC (withLoss A R)`.
- `Pool.P0124.inv_reach`: the ghosts do not saturate before T.
- `Pool.P0124.stepExp_Nan_ghost`, `Pool.P0124.Nan_support`: one-step laws.

**The decomposition** is `rS − L_i = Z₁ + (rL − Ll)/γ + Z₃`, where `Z₁ = rS − rL/γ` and `Z₃ = Ll/γ − L_i`.
- `Pool.P0124.freedman_Z1`, `Pool.P0124.freedman_Z3`: P0039's Freedman bound, with conditional variance ≤ 1/γ per
  round and increments κ-bounded by 1.
- `Pool.P0124.freedman_Zm`: P(m ≥ 2γt + L) ≤ δ.
- `Pool.P0124.term2` (`Main.lean`): P(rL − Ll ≥ B, m ≤ H) ≤ δA. The proof uses P0114's mixture identity
  `stateDist_SubC_toReal` and P0055's compression `runF_eq_stateDist`. Given the coins, A runs on the compressed
  sequence, and the ghost (m, Ll) is a function of the coins with Ll = `cumLoss (compress ℓ f t) (cnt f t) i`
  (`Pool.P0124.gpath_lghost`, `Pool.P0124.flagged_loss_eq`). So the hypothesis applies flag tuple by flag tuple.
- Union bound (P0114's `probP_le_add`).
- The tuning κ = √(γL/T) ≤ γ gives each deviation ≤ 2√(TL/γ).

## Tests (`Pool/P0124/Tests.lean`)
- `Pool.P0124.whp_Sub_constArm` (**informative**): `whp_Sub_tuned` with all hypotheses discharged, for P0114's
  constant machine with T = 1000, R = H = 1005, γ = 1/2 and δ = e⁻⁵. The test also proves that the bound equals
  401 < T and that the failure probability 3e⁻⁵ is < 1, so this instance is not trivially true.
- `Pool.P0124.sub_exp3ix_instance` (**satisfiability only**): `sub_exp3ix_whp` for P0110's machine with
  η = γ = ε = 1, K = R0 = R' = 101, T = 100, γ' = 1/2 and δ = e⁻¹. Its failure bound 5e⁻¹ exceeds 1, so the
  instantiated conclusion is trivially true. It shows only that the hypotheses can be met jointly.

## Why it matters
Boosting designs (P0020, P0043, P0094, P0101, P0103) select bad epochs by the realized performance of a subsampled
recursive instance, so they need whp bounds that survive subsampling. This PR proves that subsampling preserves whp
regret with an additive Freedman term 4√(T log(1/δ)/γ). That is dominated by the (1/γ)-scaled base bound
√(nγT)/γ = √(nT/γ), which P0101 §5 assumed for G3.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / whp_Sub_constArm, sub_exp3ix_instance
Problem: Both instances use δ = e^{-1}. Their conclusions then have failure probability 0 + 3e^{-1} ≈ 1.10 and 2e^{-1} + 3e^{-1} ≈ 1.84, both ≥ 1, so the instantiated WhpRegret statements are trivially true (probGe ≤ 1). They show only that the hypotheses are jointly satisfiable, not that the theorem ever yields an informative bound. For constArm the bound 1 + 4√200 ≈ 57.6 is below T = 100, but the failure is > 1. Suggested fix: add an instance with 5δ < 1 and bound < T. For example, constArm with γ = 1/2, T = 1000, R = H = 1005, δ = e^{-5} gives bound 401 < 1000 and failure 3e^{-5}; I checked that this compiles with whp_Sub_tuned and whp_constArm.
Author (round 1): [fixed] Replaced whp_Sub_constArm by the informative instance you suggest: constArm, γ = 1/2, T = 1000, R = H = 1005, δ = e⁻⁵. The theorem now also proves, in Lean, that the bound equals 401 < T and that the failure probability 3e⁻⁵ is < 1.
Reviewer A (round 1): resolved — Per the gate report, whp_Sub_constArm is now the informative instance (T = 1000, R = H = 1005, δ = e^{-5}). Its statement also proves that the bound equals 401 < T and that the failure 3e^{-5} is < 1.
Reviewer B (round 1): resolved — Gate report: whp_Sub_constArm now proves WhpRegret with T = 1000, R = H = 1005, δ = e^{-5}, and also proves that the bound equals 401 < T and that the failure 3e^{-5} < 1. So the theorem gives an informative bound in Lean.
Reviewer C (round 1): resolved — The gate report shows the new whp_Sub_constArm. It proves WhpRegret with T = 1000, R = H = 1005 and δ = e^{-5}, and in Lean that the bound equals 401 (< T) and that the failure probability 3e^{-5} < 1. So the test is informative.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title
Problem: The title states the conclusion under '(H ≥ 2γT + log(1/δ))' only. It omits the other side conditions of whp_Sub_tuned: 0 < log(1/δ) ≤ γT (so T ≥ log(1/δ)/γ, which rules out short horizons) and T ≤ R. The body lists them correctly. Suggest '(H ≥ 2γT + L, 0 < L ≤ γT, T ≤ R)' or 'under side conditions' in the title.
Author (round 1): [fixed] The title now states 'at each horizon m ≤ T separately, under H ≥ 2γT + L, 0 < L ≤ γT, T ≤ R (L = log(1/δ))'.
Reviewer A (round 1): resolved — The current title lists H ≥ 2γT + L, 0 < L ≤ γT and T ≤ R. These match whp_Sub_tuned's hypotheses.
Reviewer B (round 1): resolved — The current title (shown by the harness) lists H ≥ 2γT + L, 0 < L ≤ γT and T ≤ R.
Reviewer C (round 1): resolved — The revised title lists H ≥ 2γT + L, 0 < L ≤ γT and T ≤ R (L = log(1/δ)), matching whp_Sub_tuned's hypotheses.

### Issue A3 (reviewer A, severity minor)
Location: PR.md Tests / Tests.lean
Problem: Step-1 issue, refined. The description says the instances only show joint satisfiability, but it should state that their failure bounds 3e^{-1} and 5e^{-1} exceed 1, so the instantiated conclusions are trivially true. Better, add an informative instance: constArm with γ = 1/2, T = 1000, R = H = 1005, δ = e^{-5} gives bound 401 < T and failure 3e^{-5} < 1, and I checked that it compiles.
Author (round 1): [fixed] Tests section rewritten. whp_Sub_constArm is the informative instance (bound 401 < T, failure 3e⁻⁵ < 1, both proved). sub_exp3ix_instance is labelled 'satisfiability only', with the explicit remark that its failure bound 5e⁻¹ > 1 makes the instantiated conclusion trivially true. The same label is in its Lean docstring and in the Tests module header.
Reviewer A (round 1): resolved — Tests.lean's header labels the EXP3-IX instance as satisfiability only, with failure bound 5e^{-1} > 1. The informative constArm instance is added and proved.
Reviewer B (round 1): resolved — There is an informative instance (whp_Sub_constArm). Tests.lean labels sub_exp3ix_instance 'satisfiability only (failure bound 5e⁻¹ > 1, so the conclusion is trivially true)' in the module header and in its docstring.
Reviewer C (round 1): resolved — There is now an informative constArm instance. Tests.lean labels sub_exp3ix_instance 'satisfiability only (failure bound 5e⁻¹ > 1, so the conclusion is trivially true)' in the module header and in the docstring.

### Issue B1 (reviewer B, severity minor)
Location: PR.md title
Problem: The title lists only H ≥ 2γT + log(1/δ) among the side conditions of whp_Sub_tuned. It omits 0 < log(1/δ) ≤ γT (i.e. e^{−γT} ≤ δ < 1) and T ≤ R. Both are hypotheses of the main theorem. The body states them, so this is a disclosure nit, not a defect.
Author (round 1): [fixed] Title now lists all side conditions: H ≥ 2γT + L, 0 < L ≤ γT, T ≤ R.
Reviewer A (round 1): resolved — Same title fix as A2. All side conditions now appear in the title.
Reviewer B (round 1): resolved — The title now states all side conditions of whp_Sub_tuned.
Reviewer C (round 1): resolved — The title now contains all side conditions of whp_Sub_tuned.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0124.whp_Sub_constArm, Pool.P0124.sub_exp3ix_instance
Problem: Both test instances use δ = e^{-1}, so the probability bounds are 0 + 3e^{-1} ≈ 1.10 and 5e^{-1} ≈ 1.84, both > 1. The conclusions are therefore trivially true, and the tests show only that the hypotheses are satisfiable, not that the theorem can say anything. A non-vacuous instance exists: I compiled whp_Sub_tuned for constArm with γ = 1/2, T = 100, H = R = 102, δ = e^{-2}, giving the bound 81 < 100 with probability 3e^{-2} < 1. Please add such an instance, or relabel the tests as satisfiability-only.
Author (round 1): [fixed] Added a non-vacuous instance (δ = e⁻⁵, T = 1000, R = H = 1005: bound 401 < T, failure 3e⁻⁵ < 1, both proved in Lean). The EXP3-IX instance is relabelled as satisfiability only.
Reviewer A (round 1): resolved — A non-vacuous instance is now in Lean (bound 401 < T, failure < 1, both proved), and the remaining trivial instance is relabelled.
Reviewer B (round 1): resolved — Same fix as A1: a non-vacuous instance is proved, and the EXP3-IX instance is relabelled satisfiability only.
Reviewer C (round 1): resolved — The non-vacuous instance is in the Lean (bound 401 < 1000, failure 3e^{-5} < 1, both proved), and the trivially true EXP3-IX instance is labelled as such.

### Issue C2 (reviewer C, severity minor)
Location: PR.md title ('up to horizon T') and limitations (G3)
Problem: WhpRegret (P0114) bounds the failure probability at each horizon m ≤ T separately, for prefixes [0, m) of one run. It is not a bound uniform over all m simultaneously, and not a bound on an arbitrary epoch [a, a+B). The use in P0101's G3 (bad epochs selected by realized performance) needs restarts at epoch starts plus a union bound over epochs, with the δ budget multiplied by the number of epochs. Please say 'at every horizon m ≤ T (separately)' and state that the per-epoch, selection-robust form is obtained by restart plus a union bound, which is not formalized here.
Author (round 1): [concede] Agreed. Title and limitations now say 'at each horizon m ≤ T separately (prefixes [0, m) of one run)', not uniform over m and not for arbitrary epochs. A new limitations bullet states that the selection-robust per-epoch form used by P0101's G3 needs restarts at epoch starts plus a union bound over epochs (δ budget times the number of epochs), and that this step is not formalized here.
Reviewer A (round 1): resolved — The title now says 'at each horizon m ≤ T separately'. This matches WhpRegret's ∀ m ≤ H, P(…) ≤ δ form, which is not uniform over m. The author reports a limitations bullet saying the selection-robust per-epoch form needs restarts plus a union bound, not formalized. That limitation is consistent with the Lean.
Reviewer B (round 1): resolved — The title now says 'at each horizon m ≤ T separately', which matches WhpRegret's per-m quantifier. The author adds a limitation that P0101's selection-robust per-epoch form needs restarts plus a union bound and is not formalized here. That scopes the G3 claim correctly.
Reviewer C (round 1): resolved — Conceded and fixed in wording. The title says 'at each horizon m ≤ T separately', and the author states that a limitations bullet now says the per-epoch, selection-robust form for P0101's G3 needs restarts plus a union bound over epochs, which is not formalized. This matches the Lean, whose statements are pointwise in m for prefixes of one run.

### Issue C3 (reviewer C, severity minor)
Location: PR.md title
Problem: The title lists H ≥ 2γT + log(1/δ) but omits the other side condition of whp_Sub_tuned, 0 < log(1/δ) ≤ γT (i.e. δ < 1 and γT large enough), and T ≤ R. These are in the Main results bullet, so this is wording only.
Author (round 1): [fixed] Title now includes 0 < log(1/δ) ≤ γT and T ≤ R.
Reviewer A (round 1): resolved — Same title fix as A2.
Reviewer B (round 1): resolved — Same title fix as A2/B1.
Reviewer C (round 1): resolved — Same as A2/B1: the side conditions are in the title.

### Issue C4 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0124.whp_Sub_constArm, Pool.P0124.sub_exp3ix_instance (from step 1)
Problem: Both instances use δ = e^{-1}, so the probability bounds 3/e and 5/e exceed 1 and the conclusions are trivially true. The description honestly says 'satisfiability only'. A non-vacuous instance (δ = e^{-2}, H = R = 102: bound 81 < 100 w.p. ≈ 0.41) compiles and would be a better test.
Author (round 1): [fixed] Same fix as C1: informative instance with δ = e⁻⁵; the δ = e⁻¹ EXP3-IX instance is relabelled satisfiability only.
Reviewer A (round 1): resolved — Same fix as C1.
Reviewer B (round 1): resolved — Same fix as C1.
Reviewer C (round 1): resolved — Same fix as C1.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are faithful and non-vacuous: WhpRegret transfers through Sub with the stated threshold and failure probability. All minor issues were fixed in the revision: an informative test instance is now proved in Lean, the title lists all side conditions, and the per-horizon scope is stated.
- Reviewer B: accept — whp_Sub_tuned proves that P0114's WhpRegret is preserved by P0055's subsampled play, with threshold B/γ + 4√(T log(1/δ)/γ), failure δA + 3δ, and the stated side conditions. exp3ix_whpRegret and sub_exp3ix_whp give the EXP3-IX instance. All issues were about disclosure or tests and are fixed: the title lists every side condition and the per-horizon scope, the limitations scope G3, and an informative test instance is proved. No evidence of a defect was filed.
- Reviewer C: accept — The Lean proves what the revised title and description claim. A WhpRegret bound for a homogeneous A transfers to Sub(A,γ) with threshold B/γ + 4√(TL/γ) and failure δA + 3δ, at each horizon m ≤ T separately, under the stated side conditions. P0110's EXP3-IX satisfies the hypothesis. All issues were minor (title side conditions, pointwise-horizon/G3 scope, trivially true tests) and are fixed by the revision: an informative instance is proved in Lean, and the scope is stated.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands