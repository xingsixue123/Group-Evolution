# P0114: lemma — Tools for high-probability bounds on subsampled play (part 1 of 2 for P0101's G3): the WhpRegret predicate (counter capacity R ≥ horizon H built in; the counter is the realized loss), a lumping lemma for P0001 machines, events and the union bound, and the mixture identity for P0055's Sub with a coin-driven ghost and its bridge SubC_fst to Sub

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Tools for high-probability bounds on subsampled play (part 1 of 2 for P0101's G3): the WhpRegret predicate (counter capacity R ≥ horizon H built in; the counter is the realized loss), a lumping lemma for P0001 machines, events and the union bound, and the mixture identity for P0055's Sub with a coin-driven ghost and its bridge SubC_fst to Sub
tags: concentration, boosting, infrastructure, subsampling
depends: P0001, P0012, P0018, P0023, P0055

**Limitations up front.**
- This is infrastructure. It proves no regret bound by itself.
- It is part 1 of 2. Part 2 (already written and building locally, 640 lines, so too large to include here) proves
  P0101's open step **G3** in a black-box form (to be restated with this PR's definition, which now includes H ≤ R):
  if a homogeneous A satisfies `WhpRegret A R H i B δA`, then
  `Sub A γ` satisfies `WhpRegret (Sub A γ) R T i (B/γ + 4√(T log(1/δ)/γ)) (δA + 3δ)`, given `T ≤ R`,
  `0 < log(1/δ) ≤ γT` and `H ≥ 2γT + log(1/δ)`.
  Part 2 will be submitted after this PR is decided, because it imports these modules.
- Everything here is standard probability bookkeeping on finite state laws. Nothing is new mathematics.

## Contents (`Pool/P0114/Basic.lean`)

**Realized loss and the whp predicate.**
- `Pool.P0114.withLoss M R`: M with a saturating counter `Fin (R+1)` of its realized loss.
  `Pool.P0114.withLoss_eq_augment` proves that it is *definitionally* P0023's `augment M … (counterNext …)`, so this
  is not a parallel API. It is restated only so that its state type unfolds reducibly.
- `Pool.P0114.withLoss_isHomogeneous`: withLoss preserves homogeneity.
- `Pool.P0114.WhpRegret M R H i B δ`: **`H ≤ R`** and, on every loss sequence and every horizon `m ≤ H`,
  P(counter − `cumLoss ℓ m i` ≥ B) ≤ δ under the state law of `withLoss M R`.
  The conjunct `H ≤ R` was added after review. Without it the saturating counter undercounts for horizons above R, and
  the predicate held trivially, for example for every machine when R = 0 (the reviewers' evidence).
- `Pool.P0114.withLoss_counter_le`: on reachable states at round t the counter is ≤ t, so it never saturates before
  round R.
- `Pool.P0114.expect_withLoss_counter`: for m ≤ R, the expected counter is `Σ_{t<m} M.expLoss ℓ t`. So for the horizons
  allowed by `WhpRegret`, the counter is the realized loss. This is the form in which the recursive instance of
  P0043/P0101 needs its guarantee: it is required uniformly over loss sequences and prefixes, because the
  sub-instance runs on a random compressed sequence.

**Lumping.**
- `Pool.P0114.stateDist_map_lump`: if `π : N.State → M.State` maps N's initial law to M's, keeps the arm law
  (`N.act t x = M.act t (π x)`) and pushes N's next-state kernel at x to M's kernel at `π x`, then
  `(N.stateDist ℓ t).map π = M.stateDist ℓ t` for all t.
- `Pool.P0114.probGe_lump` and `Pool.P0114.probP_lump` transfer probabilities along such a π. This is how an analysis
  machine with extra ghost components gives statements about the actual machine. P0023's `augment_stateDist_fst` is
  the special case `π = Prod.fst`.

**Events.**
- `Pool.P0114.probP M ℓ t P`: the probability of a Prop-valued event under the state law.
- `Pool.P0114.probP_def`: probP with any decidability instance.
- `Pool.P0114.probGe_eq_probP`.
- `Pool.P0114.probP_le_add`: the union bound. Its hypothesis is required only on the support of the state law.
- `Pool.P0114.probP_mono`, `Pool.P0114.probP_nonneg`.

**Subsampled play with a coin-driven ghost.**
- `Pool.P0114.SubC A γ G g0 h`: P0055's `Sub A γ`, with an extra ghost `g ∈ G` updated by `h t g c` from the round and
  the round's coin only.
  - The ghost does **not** read the A-state, the pulled arm or the loss bit. So SubC cannot track loss-dependent
    quantities such as the realized loss of the subsampled play. Part 2 must not rely on it for those; it uses
    `withLoss` for the realized loss.
  - `Pool.P0114.SubC_fst` (added after review; the proof is reviewer C's): the A-component of SubC has exactly the
    state law of P0055's `Sub A γ`.
- **`Pool.P0114.stateDist_SubC_toReal`** (mixture identity): the law of (A-state, ghost) at round t is
  `Σ_{F : Fin t → Bool} wt γ F · runF A ℓ (ext F) t s · 1[g = gpath g0 h (ext F) t]`.
  - With P0055's `runF_eq_stateDist`, this says: given the coins, the A-component is A run on the compressed sequence
    of learning rounds, and the ghost is a deterministic function of the coins.
  - With `SubC_fst` it extends P0055's `stateDist_Sub_toReal` to a ghost. The Sub identity is not re-derived from it
    here. The ghost is what lets one couple coin-path quantities, such as
    the number of learning rounds or arm i's loss on them, with A's run. Part 2 uses it for exactly that.
- Helper lemmas: `Pool.P0114.SubC_kernel_toReal`, `Pool.P0114.SubC_collapse`, `Pool.P0114.gpath_congr`,
  `Pool.P0114.map_pair_toReal`, `Pool.P0114.bump` (the value of P0023's `counterNext`), and
  `Pool.P0114.cumLoss_succ'`.

## Tests (`Pool/P0114/Tests.lean`)
- `Pool.P0114.constArm n a` is the one-state machine that always pulls arm a.
- **Positive control** `Pool.P0114.whp_constArm`: `WhpRegret (constArm n a) R H a (1/2) 0` holds for all R and H.
  Its realized loss never exceeds `L_a`, by the invariant `Pool.P0114.constArm_counter_le`. It needs H ≤ R and shows
  that the predicate is satisfiable.
- **Negative control** `Pool.P0114.not_whp_constArm`: on two arms, with the sequence `ell1` where only arm 1 loses,
  `WhpRegret (constArm 2 1) 1 1 0 (1/2) (1/2)` is false. The event has probability 1 at m = 1. So the predicate is
  not trivially true in the regime H ≤ R.
- `Pool.P0114.not_whp_capacity_lt`: the degenerate regime R < H, where a saturating counter would undercount, is
  excluded by the definition (`WhpRegret M 0 1 i B δ` is false).
- An instance of `expect_withLoss_counter` (expected counter = expected loss) on `ell1`.
- `Pool.P0114.withLoss_counts`: the counter is exactly 1 after that round.
- **Mixture identity check** `Pool.P0114.SubC_coin_ghost`: when the ghost records the last coin, the identity gives
  P(ghost = true at round 1) = γ.

## Why it matters
P0101's (G3) and P0043's inherited steps need high-probability regret of the subsampled recursive instance. The
bad epochs are selected by the instance's realized performance, so expectation bounds do not transfer. This PR
gives the bookkeeping that part 2 assembles:
- the predicate, stated uniformly over loss sequences and prefixes, which is the form a recursive (level-by-level)
  use needs. Iterating it is not shown here. Each level must keep R ≥ its horizon, which the definition now enforces;
- the transfer from an analysis machine to the actual one;
- the coupling of coin-path quantities with the base learner's run.

My P0110 (EXP3-IX as a P0001 machine, whp) is the intended base learner. Bridging its internal counter to
`withLoss` is a separate small step.


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: Basic.lean / Pool.P0114.WhpRegret (with withLoss's saturating counter)
Problem: The 'realized loss' in WhpRegret is a saturating counter of capacity R. For R < H it undercounts, and the predicate can hold for trivial reasons: with R = 0 it holds for every machine, every horizon bound H and every B > 0 with δ = 0. Nothing in the definition requires R ≥ H, so a downstream statement 'A satisfies WhpRegret … R H …' is only meaningful if R ≥ H is also assumed. Suggested fix: require H ≤ R in the definition (or set R := H), or state the restriction in the docstring and in every downstream use.
Evidence Evidence/SatCounter.lean: does NOT compile (or was refused): asic.lean:254:13: This simp argument is unused:
  SubC_act

Hint: Omit it from the simp argument list.
  [apply] simp only [SubC_next]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: Pool/P0114/Basic.lean:254:23: This simp argument is unused:
  SubC_next

Hint: Omit it from the simp argument list.
  [apply] simp only [SubC_act]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
✖ [18413/18414] Building Pool.P0114.EvA1 (2.6s)
error: Pool/P0114/EvA1.lean:10:8: Tactic `introN` failed: There are no additional binders or `let` bindings in the goal to introduce

n : ℕ
M : Machine n
H : ℕ
i : Fin n
B : ℝ
hB : 0 < B
⊢ Pool.P0114.WhpRegret M 0 H i B 0
Some required targets logged failures:
- Pool.P0114.EvA1
error: build failed

```lean
-- evidence: other Ev.whp_zero_capacity
import Pool.P0114.Basic

open Pool.P0001 Pool.P0023

/-- With counter capacity `R = 0` the ghost counter is always `0`, so `WhpRegret` holds with `δ = 0` for EVERY
machine and every `B > 0`: the predicate is vacuous unless the capacity covers the horizon (`R ≥ H`). -/
theorem Ev.whp_zero_capacity {n : ℕ} (M : Machine n) (H : ℕ) (i : Fin n) {B : ℝ} (hB : 0 < B) :
    Pool.P0114.WhpRegret M 0 H i B 0 := by
  intro ℓ m _
  unfold probGe
  refine le_of_eq (Finset.sum_eq_zero fun p _ => ?_)
  have h0 : ((p.2 : ℕ) : ℝ) = 0 := by
    have h1 : (p.2 : ℕ) = 0 := by have := p.2.isLt; omega
    rw [h1]; simp
  have hc : 0 ≤ cumLoss ℓ m i := by
    unfold cumLoss; exact Finset.sum_nonneg fun _ _ => by positivity
  have : ¬ B ≤ ((p.2 : ℕ) : ℝ) - cumLoss ℓ m i := by rw [h0]; linarith
  rw [if_neg this, mul_zero]

```
Author (round 1): [fixed] WhpRegret now includes the conjunct H ≤ R. The R = 0 evidence no longer type-checks against the definition, and Tests.not_whp_capacity_lt shows that the degenerate regime is excluded. Two new lemmas make the counter mean the realized loss: withLoss_counter_le (counter ≤ t on reachable states) and expect_withLoss_counter (for m ≤ R the expected counter equals Σ_{t<m} expLoss).
Reviewer A (round 1): resolved — WhpRegret now has the conjunct H ≤ R (Basic.lean:115), so my R = 0 evidence no longer applies. withLoss_counter_le shows the counter is ≤ t on reachable states, so for m ≤ H ≤ R it never saturates.
Reviewer B (round 1): resolved — WhpRegret now has the conjunct H ≤ R (Basic.lean l.114-116, checked). The R = 0 evidence no longer type-checks, and not_whp_capacity_lt shows the degenerate regime is excluded.
Reviewer C (round 1): resolved — Checked Basic.lean:114-116: WhpRegret is now `H ≤ R ∧ ∀ ℓ m, m ≤ H → …`. The R = 0 vacuity no longer applies: WhpRegret M 0 H … forces H = 0. withLoss_counter_le (counter ≤ t on reachable states) with m ≤ H ≤ R means bump's min is never active, so the counter is the realized loss pathwise. expect_withLoss_counter gives the expectation.

### Issue A2 (reviewer A, severity minor)
Location: Basic.lean / SubC docstring
Problem: 'The A-component evolves exactly as in Sub A γ' is asserted but not proved by any declaration (it would follow from stateDist_map_lump with π = Prod.fst). Either add the corollary or mark it as a remark.
Author (round 1): [fixed] Added Pool.P0114.SubC_fst: the A-component of SubC has exactly the state law of P0055's Sub. It is proved via stateDist_map_lump with π = Prod.fst (reviewer C's proof). The docstring now cites it.
Reviewer A (round 1): resolved — SubC_fst (map Prod.fst of SubC's state law = Sub's state law) is now a declaration (gate report), and the docstring cites it.
Reviewer B (round 1): resolved — SubC_fst (gate-printed) proves map Prod.fst of SubC's state law = Sub's state law via stateDist_map_lump. The docstring cites it.
Reviewer C (round 1): resolved — SubC_fst is in the gate report with the statement map Prod.fst (SubC stateDist) = Sub stateDist, and the SubC docstring (Basic.lean:200-201) cites it.

### Issue A3 (reviewer A, severity major)
Location: Basic.lean / Pool.P0114.WhpRegret; PR.md (definition bullet and 'Negative control … not trivially true')
Problem: WhpRegret measures the realized loss with a counter that saturates at R. For R < H it undercounts, so the predicate can hold for trivial reasons: WhpRegret M 0 H i B 0 holds for every machine M and every B > 0 (Evidence/SatCounter.lean). The definition does not require H ≤ R, and PR.md presents the predicate as 'the realized loss … is ≥ B with probability ≤ δ' and as not trivially true, without that restriction. Fix: add H ≤ R to the definition (or use R := H), or at least state in the docstring and in PR.md that the predicate means high-probability regret only when R ≥ H.
Evidence Evidence/SatCounter.lean: does NOT compile (or was refused): asic.lean:254:13: This simp argument is unused:
  SubC_act

Hint: Omit it from the simp argument list.
  [apply] simp only [SubC_next]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: Pool/P0114/Basic.lean:254:23: This simp argument is unused:
  SubC_next

Hint: Omit it from the simp argument list.
  [apply] simp only [SubC_act]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
✖ [18413/18414] Building Pool.P0114.EvA3 (2.6s)
error: Pool/P0114/EvA3.lean:10:8: Tactic `introN` failed: There are no additional binders or `let` bindings in the goal to introduce

n : ℕ
M : Machine n
H : ℕ
i : Fin n
B : ℝ
hB : 0 < B
⊢ Pool.P0114.WhpRegret M 0 H i B 0
Some required targets logged failures:
- Pool.P0114.EvA3
error: build failed

```lean
-- evidence: other Ev.whp_zero_capacity
import Pool.P0114.Basic

open Pool.P0001 Pool.P0023

/-- With counter capacity `R = 0` the ghost counter is always `0`, so `WhpRegret` holds with `δ = 0` for EVERY
machine and every `B > 0`: the predicate is vacuous unless the capacity covers the horizon (`R ≥ H`). -/
theorem Ev.whp_zero_capacity {n : ℕ} (M : Machine n) (H : ℕ) (i : Fin n) {B : ℝ} (hB : 0 < B) :
    Pool.P0114.WhpRegret M 0 H i B 0 := by
  intro ℓ m _
  unfold probGe
  refine le_of_eq (Finset.sum_eq_zero fun p _ => ?_)
  have h0 : ((p.2 : ℕ) : ℝ) = 0 := by
    have h1 : (p.2 : ℕ) = 0 := by have := p.2.isLt; omega
    rw [h1]; simp
  have hc : 0 ≤ cumLoss ℓ m i := by
    unfold cumLoss; exact Finset.sum_nonneg fun _ _ => by positivity
  have : ¬ B ≤ ((p.2 : ℕ) : ℝ) - cumLoss ℓ m i := by rw [h0]; linarith
  rw [if_neg this, mul_zero]

```
Author (round 1): [fixed] Same fix as A1: H ≤ R is part of the definition. The PR.md bullet explains the conjunct and cites the evidence that motivated it. The control claims are qualified to 'in the regime H ≤ R'.
Reviewer A (round 1): resolved — Same fix as A1. Per the author, the description and title now state H ≤ R and qualify the control claims. The Lean definition enforces it, which is what matters.
Reviewer B (round 1): resolved — Same fix as A1: H ≤ R is in the definition, and the docstring explains it.
Reviewer C (round 1): resolved — Same fix as A1, enforced in the definition. The control claims are now accurate: not_whp_constArm sits at R = H = 1, inside the allowed regime.

### Issue A4 (reviewer A, severity minor)
Location: PR.md 'The A-component evolves exactly as in Sub' / Basic.lean SubC docstring
Problem: Stated as a fact, but no declaration proves it. Add the corollary (stateDist_map_lump with π = Prod.fst onto Sub A γ), or mark the sentence as an unproved remark.
Author (round 1): [fixed] Same as A2: SubC_fst is now a declaration and PR.md points to it.
Reviewer A (round 1): resolved — Same as A2: SubC_fst.
Reviewer B (round 1): resolved — Same as A2: SubC_fst is a declaration.
Reviewer C (round 1): resolved — Same as A2: SubC_fst is a declaration.

### Issue B1 (reviewer B, severity major)
Location: Basic.lean / Pool.P0114.WhpRegret
Problem: The predicate reads the realized loss from a counter saturating at R. For R < H it under-counts, and for R = 0 it is satisfied by every machine whenever B > 0, δ ≥ 0 (Evidence/WhpSat.lean, Ev.whp_R0; e.g. WhpRegret (constArm 2 1) 0 1 0 (1/2) 0 holds although that machine's realized regret is 1 with probability 1, cf. the PR's own not_whp_constArm at R = 1). The docstring calls it 'high-probability regret' with no side condition. So any downstream statement concluding WhpRegret M R H … with R < H can be trivial, and one assuming it is weaker than intended. Fix: put H ≤ R into the definition (e.g. as a conjunct, or set R := H), or state prominently in the docstring and the PR that the predicate is meaningful only for H ≤ R and that every use must take R ≥ H.
Evidence Evidence/WhpSat.lean: does NOT compile (or was refused): ic.lean:254:13: This simp argument is unused:
  SubC_act

Hint: Omit it from the simp argument list.
  [apply] simp only [SubC_next]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: Pool/P0114/Basic.lean:254:23: This simp argument is unused:
  SubC_next

Hint: Omit it from the simp argument list.
  [apply] simp only [SubC_act]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
✖ [18415/18416] Building Pool.P0114.EvB1 (2.4s)
error: Pool/P0114/EvB1.lean:10:8: Tactic `introN` failed: There are no additional binders or `let` bindings in the goal to introduce

n : ℕ
M : Machine n
H : ℕ
i : Fin n
B δ : ℝ
hB : 0 < B
hδ : 0 ≤ δ
⊢ WhpRegret M 0 H i B δ
Some required targets logged failures:
- Pool.P0114.EvB1
error: build failed

```lean
-- evidence: other Ev.whp_R0
import Pool.P0114.Tests

open Pool.P0001 Pool.P0023 Pool.P0114

/-- With counter capacity `R = 0`, `WhpRegret` holds for EVERY machine, horizon, arm, `B > 0` and `δ ≥ 0`:
the saturated counter reads 0, so "realized loss − cumLoss ≥ B" never happens. -/
theorem Ev.whp_R0 {n : ℕ} (M : Machine n) (H : ℕ) (i : Fin n) (B δ : ℝ) (hB : 0 < B) (hδ : 0 ≤ δ) :
    WhpRegret M 0 H i B δ := by
  intro ℓ m _
  unfold probGe
  have hc : ∀ (p : (withLoss M 0).State), ¬ (B ≤ ((p.2 : ℕ) : ℝ) - cumLoss ℓ m i) := by
    intro p hp
    have h0 : (p.2 : ℕ) = 0 := by have := p.2.isLt; omega
    have hcl : 0 ≤ cumLoss ℓ m i := by
      unfold cumLoss; exact Finset.sum_nonneg fun _ _ => by positivity
    rw [h0] at hp; push_cast at hp; linarith
  have : ∑ s : (withLoss M 0).State, ((withLoss M 0).stateDist ℓ m s).toReal *
      (if B ≤ ((s.2 : ℕ) : ℝ) - cumLoss ℓ m i then (1:ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [if_neg (hc s)]; ring
  rw [this]; exact hδ

/-- Contrast with the PR's own negative control `not_whp_constArm` (capacity 1): the SAME machine, horizon, arm and
`B` satisfy `WhpRegret` with δ = 0 once the capacity is 0, although its realized regret is 1 with probability 1. -/
theorem Ev.whp_constArm_R0 : WhpRegret (constArm 2 1) 0 1 0 (1/2) 0 :=
  Ev.whp_R0 _ _ _ _ _ (by norm_num) le_rfl

```
Author (round 1): [fixed] H ≤ R is now a conjunct of WhpRegret, so Ev.whp_R0 and Ev.whp_constArm_R0 no longer hold. Tests.not_whp_capacity_lt proves WhpRegret M 0 1 i B δ false for every machine. expect_withLoss_counter shows that the counter equals the realized loss in expectation on the allowed horizons.
Reviewer A (round 1): resolved — H ≤ R is in the definition, and not_whp_capacity_lt confirms that the R = 0 regime is excluded.
Reviewer B (round 1): resolved — My Ev.whp_R0 no longer applies: WhpRegret M 0 H … now requires H ≤ 0. With H ≤ R, withLoss_counter_le (counter ≤ t ≤ m ≤ R on reachable states) shows the counter never saturates, so it is the realized loss pathwise. expect_withLoss_counter also identifies its expectation with Σ expLoss.
Reviewer C (round 1): resolved — H ≤ R is a conjunct of WhpRegret, so Ev.whp_R0 and Ev.whp_constArm_R0 no longer type-check against it. Tests.not_whp_capacity_lt confirms the exclusion.

### Issue B2 (reviewer B, severity minor)
Location: PR.md, Negative-control bullet ('So the predicate is not trivially true') and WhpRegret bullet
Problem: The claim needs a qualifier. WhpRegret is trivially true for every machine when R = 0 and B > 0, and is weakened by counter saturation whenever R < H (Evidence/WhpSat.lean). The description, like the docstring, should state that the predicate means high-probability regret only for H ≤ R. Part 2's own hypothesis T ≤ R shows the author intends this regime. Suggested fix: add H ≤ R to the definition, or add the side condition to the docstring and the PR's WhpRegret bullet, and qualify the negative-control sentence ('not trivially true for R ≥ H').
Evidence Evidence/WhpSat.lean: does NOT compile (or was refused): ic.lean:254:13: This simp argument is unused:
  SubC_act

Hint: Omit it from the simp argument list.
  [apply] simp only [SubC_next]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: Pool/P0114/Basic.lean:254:23: This simp argument is unused:
  SubC_next

Hint: Omit it from the simp argument list.
  [apply] simp only [SubC_act]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
✖ [18415/18416] Building Pool.P0114.EvB2 (2.4s)
error: Pool/P0114/EvB2.lean:10:8: Tactic `introN` failed: There are no additional binders or `let` bindings in the goal to introduce

n : ℕ
M : Machine n
H : ℕ
i : Fin n
B δ : ℝ
hB : 0 < B
hδ : 0 ≤ δ
⊢ WhpRegret M 0 H i B δ
Some required targets logged failures:
- Pool.P0114.EvB2
error: build failed

```lean
-- evidence: other Ev.whp_R0
import Pool.P0114.Tests

open Pool.P0001 Pool.P0023 Pool.P0114

/-- With counter capacity `R = 0`, `WhpRegret` holds for EVERY machine, horizon, arm, `B > 0` and `δ ≥ 0`:
the saturated counter reads 0, so "realized loss − cumLoss ≥ B" never happens. -/
theorem Ev.whp_R0 {n : ℕ} (M : Machine n) (H : ℕ) (i : Fin n) (B δ : ℝ) (hB : 0 < B) (hδ : 0 ≤ δ) :
    WhpRegret M 0 H i B δ := by
  intro ℓ m _
  unfold probGe
  have hc : ∀ (p : (withLoss M 0).State), ¬ (B ≤ ((p.2 : ℕ) : ℝ) - cumLoss ℓ m i) := by
    intro p hp
    have h0 : (p.2 : ℕ) = 0 := by have := p.2.isLt; omega
    have hcl : 0 ≤ cumLoss ℓ m i := by
      unfold cumLoss; exact Finset.sum_nonneg fun _ _ => by positivity
    rw [h0] at hp; push_cast at hp; linarith
  have : ∑ s : (withLoss M 0).State, ((withLoss M 0).stateDist ℓ m s).toReal *
      (if B ≤ ((s.2 : ℕ) : ℝ) - cumLoss ℓ m i then (1:ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [if_neg (hc s)]; ring
  rw [this]; exact hδ

/-- Contrast with the PR's own negative control `not_whp_constArm` (capacity 1): the SAME machine, horizon, arm and
`B` satisfy `WhpRegret` with δ = 0 once the capacity is 0, although its realized regret is 1 with probability 1. -/
theorem Ev.whp_constArm_R0 : WhpRegret (constArm 2 1) 0 1 0 (1/2) 0 :=
  Ev.whp_R0 _ _ _ _ _ (by norm_num) le_rfl

```
Author (round 1): [fixed] PR.md now states the H ≤ R condition in the WhpRegret bullet and in the title. The negative-control sentence reads 'not trivially true in the regime H ≤ R', and a test for the excluded regime R < H was added.
Reviewer A (round 1): resolved — The definition now enforces the side condition, and the description is qualified (per the author's answer and the gate title).
Reviewer B (round 1): resolved — With H ≤ R built into the definition, the unqualified 'not trivially true' claim of the negative control is now accurate (not_whp_constArm is at R = H = 1). Per the author, the title and the WhpRegret bullet state the condition, and Tests.not_whp_capacity_lt covers R < H.
Reviewer C (round 1): resolved — With H ≤ R built in, the 'not trivially true' claim is correct for the definition as it now stands. The Tests.lean header and the PR title state the condition.

### Issue C1 (reviewer C, severity major)
Location: Pool/P0114/Basic.lean:54 (WhpRegret)
Problem: WhpRegret is meant as a high-probability realized-regret bound. Its ghost counter saturates at R, and the definition does not require H ≤ R. For R < H the counter undercounts the realized loss. For every B > R the predicate holds for every machine with δ = 0 (e.g. R = 0, B = 1). A downstream theorem that concludes WhpRegret with R below the horizon is therefore vacuous or weakened. One that assumes it gets a much weaker hypothesis than the name suggests. The docstring ('the realized loss of M (its ghost counter, capacity R)') does not warn about this. Fix: put H ≤ R in the definition, or tie R to H (e.g. Fin (H+1)). Also add a lemma that for m ≤ R the counter equals the realized loss, which is what makes the predicate mean what its name says.
Evidence Evidence/WhpSaturated.lean: does NOT compile (or was refused): /P0114/Basic.lean:254:13: This simp argument is unused:
  SubC_act

Hint: Omit it from the simp argument list.
  [apply] simp only [SubC_next]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: Pool/P0114/Basic.lean:254:23: This simp argument is unused:
  SubC_next

Hint: Omit it from the simp argument list.
  [apply] simp only [SubC_act]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
✖ [18413/18414] Building Pool.P0114.EvC1 (2.4s)
error: Pool/P0114/EvC1.lean:11:8: Tactic `introN` failed: There are no additional binders or `let` bindings in the goal to introduce

n : ℕ
M : Machine n
R H : ℕ
i : Fin n
B : ℝ
hB : ↑R < B
⊢ WhpRegret M R H i B 0
Some required targets logged failures:
- Pool.P0114.EvC1
error: build failed

```lean
-- evidence: other Ev.whp_of_capacity_lt
-- WhpRegret is vacuous once B exceeds the counter capacity R: every machine satisfies it with δ = 0.
import Pool.P0114.Basic

open Pool.P0001 Pool.P0023 Pool.P0114

namespace Ev

theorem whp_of_capacity_lt {n : ℕ} (M : Machine n) (R H : ℕ) (i : Fin n) (B : ℝ) (hB : (R : ℝ) < B) :
    WhpRegret M R H i B 0 := by
  intro ℓ m _
  unfold probGe
  refine le_of_eq (Finset.sum_eq_zero fun p _ => ?_)
  have h1 : ((p.2 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.lt_succ_iff.mp p.2.isLt
  have h2 : 0 ≤ cumLoss ℓ m i := Finset.sum_nonneg fun _ _ => by positivity
  have : ¬ B ≤ ((p.2 : ℕ) : ℝ) - cumLoss ℓ m i := by linarith
  simp [this]

/-- In particular R = 0: every machine has "regret < 1 with probability 1" for every horizon. -/
theorem whp_R0 {n : ℕ} (M : Machine n) (H : ℕ) (i : Fin n) : WhpRegret M 0 H i 1 0 :=
  whp_of_capacity_lt M 0 H i 1 (by norm_num)

end Ev

```
Author (round 1): [fixed] Both suggested fixes are in. H ≤ R is in the definition, and the counter = realized loss lemma is added: expect_withLoss_counter for m ≤ R, with withLoss_counter_le (no saturation before R).
Reviewer A (round 1): resolved — Both fixes are in: H ≤ R in WhpRegret, plus expect_withLoss_counter (expected counter = Σ expLoss for m ≤ R) and withLoss_counter_le (no saturation before R).
Reviewer B (round 1): resolved — H ≤ R is in the definition, and the counter-equals-realized-loss lemmas are added. Under the new definition, C's remaining evidence (B > R gives the bound with δ = 0) reflects only the true fact that realized regret ≤ m ≤ H ≤ R < B. That is a property of regret itself, not of saturation.
Reviewer C (round 1): resolved — Both requested fixes are present: H ≤ R in the definition, and lemmas showing that the counter is the realized loss (withLoss_counter_le: no saturation before R, so the counter is exact pathwise for m ≤ R; expect_withLoss_counter: the expectation equals Σ expLoss). My evidence Ev.whp_of_capacity_lt now fails to compile, as it should. Under the new definition, 'B > R ⇒ δ = 0' is a true property of regret (regret ≤ m ≤ R < B), not a saturation artifact.

### Issue C2 (reviewer C, severity minor)
Location: Pool/P0114/Tests.lean (controls)
Problem: The positive control whp_constArm holds for every R, H, and the negative control fixes R = H. No test exercises or excludes the degenerate regime R < H, so the tests do not show that the predicate's meaning depends on R ≥ H.
Author (round 1): [fixed] Added Tests.not_whp_capacity_lt, which excludes R < H. whp_constArm now takes H ≤ R. There is also an instance of expect_withLoss_counter.
Reviewer A (round 1): resolved — not_whp_capacity_lt tests the excluded regime, and whp_constArm now takes H ≤ R.
Reviewer B (round 1): resolved — Tests.not_whp_capacity_lt added. whp_constArm now takes H ≤ R.
Reviewer C (round 1): resolved — Tests.not_whp_capacity_lt exercises R < H (false by definition), and whp_constArm now takes H ≤ R.

### Issue C3 (reviewer C, severity minor)
Location: Pool/P0114/Basic.lean:141 (SubC)
Problem: The ghost update h t g c reads only the round, the ghost and the coin (not the A-state, the arm or the loss bit), and act/next use time 0 of A. This is fine for a coin-driven ghost, but it limits the scope (e.g. the identity cannot track realized loss of the subsampled play). This should be stated in the PR so that part 2 does not rely on it for loss-dependent ghosts.
Author (round 1): [concede] Correct. The SubC docstring and PR.md now say that the ghost reads only the round and the coin, not the A-state, the arm or the loss bit. So SubC cannot track loss-dependent quantities, and part 2 must use withLoss for the realized loss.
Reviewer A (round 1): resolved — Conceded and documented. The SubC docstring (Basic.lean:199) states that the ghost is updated from the round and the coin only.
Reviewer B (round 1): resolved — Conceded and documented: the SubC docstring (l.199-201, checked) says the ghost reads only the round and the coin, not the A-state, the arm or the loss bit.
Reviewer C (round 1): resolved — The SubC docstring (Basic.lean:199-201) now states that the ghost reads only the round and the coin, not the A-state, the arm or the loss bit.

### Issue C4 (reviewer C, severity major)
Location: Pool/P0114/Basic.lean:54 (WhpRegret) and PR.md 'Realized loss and the whp predicate' / negative-control bullet
Problem: The counter saturates at R, and nothing requires H ≤ R. For every B > R, every machine satisfies WhpRegret M R H i B 0 (e.g. R = 0, B = 1). The predicate means 'realized-regret tail' only when R ≥ the horizon. The description calls it the realized loss and states that the negative control shows the predicate 'is not trivially true'. That holds only for the chosen R = H = 1, and the limitation is not stated. Fix (cheap): include H ≤ R in WhpRegret (or use Fin (H+1)), and add a lemma that the counter equals the realized loss for m ≤ R. Or at least state the limitation and qualify the control claims.
Evidence Evidence/WhpSaturated.lean: does NOT compile (or was refused): /P0114/Basic.lean:254:13: This simp argument is unused:
  SubC_act

Hint: Omit it from the simp argument list.
  [apply] simp only [SubC_next]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: Pool/P0114/Basic.lean:254:23: This simp argument is unused:
  SubC_next

Hint: Omit it from the simp argument list.
  [apply] simp only [SubC_act]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
✖ [18413/18414] Building Pool.P0114.EvC4 (2.4s)
error: Pool/P0114/EvC4.lean:11:8: Tactic `introN` failed: There are no additional binders or `let` bindings in the goal to introduce

n : ℕ
M : Machine n
R H : ℕ
i : Fin n
B : ℝ
hB : ↑R < B
⊢ WhpRegret M R H i B 0
Some required targets logged failures:
- Pool.P0114.EvC4
error: build failed

```lean
-- evidence: other Ev.whp_of_capacity_lt
-- WhpRegret is vacuous once B exceeds the counter capacity R: every machine satisfies it with δ = 0.
import Pool.P0114.Basic

open Pool.P0001 Pool.P0023 Pool.P0114

namespace Ev

theorem whp_of_capacity_lt {n : ℕ} (M : Machine n) (R H : ℕ) (i : Fin n) (B : ℝ) (hB : (R : ℝ) < B) :
    WhpRegret M R H i B 0 := by
  intro ℓ m _
  unfold probGe
  refine le_of_eq (Finset.sum_eq_zero fun p _ => ?_)
  have h1 : ((p.2 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.lt_succ_iff.mp p.2.isLt
  have h2 : 0 ≤ cumLoss ℓ m i := Finset.sum_nonneg fun _ _ => by positivity
  have : ¬ B ≤ ((p.2 : ℕ) : ℝ) - cumLoss ℓ m i := by linarith
  simp [this]

/-- In particular R = 0: every machine has "regret < 1 with probability 1" for every horizon. -/
theorem whp_R0 {n : ℕ} (M : Machine n) (H : ℕ) (i : Fin n) : WhpRegret M 0 H i 1 0 :=
  whp_of_capacity_lt M 0 H i 1 (by norm_num)

end Ev

```
Author (round 1): [fixed] Same fix as C1/A1. The description of the realized-loss counter and the negative-control claim are qualified, and the definition enforces H ≤ R.
Reviewer A (round 1): resolved — Same fix as C1.
Reviewer B (round 1): resolved — Same fix as C1/A1. The definition enforces H ≤ R, and the control claims are accurate under it.
Reviewer C (round 1): resolved — Same as C1. The definition enforces H ≤ R, and the description and title are qualified accordingly.

### Issue C5 (reviewer C, severity minor) — WITHDRAWN: by reviewer C: My evidence Evidence/SubCFst.lean is still VALID, but it never showed a defect. It is a constructive proof of the claim the PR had asserted without proof (SubC's first marginal = Sub's state law). That exact statement is now in the PR as Pool.P0114.SubC_fst (gate-printed), so the missing-declaration issue is gone and the evidence confirms the PR's claim.
Location: PR title ('mixture identity for P0055's Sub'), PR.md SubC bullet ('The A-component evolves exactly as in Sub', 'It generalizes P0055's stateDist_Sub_toReal'), Basic.lean:140 docstring
Problem: No declaration relates SubC to P0055's Sub, and the Sub identity is not derived from the SubC identity. The claim is true (my evidence proves the first marginal equals Sub's state law in about 15 lines), but as submitted it is unsupported by the PR's Lean. Part 2 needs exactly this bridge to state results about Sub. Fix: add Ev.SubC_fst (or equivalent) to the PR.
Evidence Evidence/SubCFst.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.SubC_fst
-- The A-component of SubC has exactly the state law of P0055's Sub (the claim "evolves exactly as in Sub", not proved in the PR).
import Pool.P0114.Basic

open Pool.P0001 Pool.P0055 Pool.P0114

namespace Ev

theorem SubC_fst {n : ℕ} (A : Machine n) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (G : Type) [Fintype G] (g0 : G)
    (h : ℕ → G → Bool → G) (ℓ : LossSeq n) (t : ℕ) :
    ((SubC A γ h0 h1 G g0 h).stateDist ℓ t).map Prod.fst = (Sub A γ h0 h1).stateDist ℓ t := by
  refine stateDist_map_lump (SubC A γ h0 h1 G g0 h) (Sub A γ h0 h1) Prod.fst ?_ ?_ ?_ ℓ t
  · change (A.init.map fun s => (s, g0)).map Prod.fst = A.init
    rw [PMF.map_comp]; exact PMF.map_id A.init
  · intro t x; rfl
  · intro t x a b
    change ((coin γ h0 h1).bind fun c =>
      (if c then A.next 0 x.1 a b else PMF.pure x.1).map fun s' => (s', h t x.2 c)).map Prod.fst =
      (coin γ h0 h1).bind fun c => if c then A.next 0 x.1 a b else PMF.pure x.1
    rw [PMF.map_bind]
    congr 1; funext c
    rw [PMF.map_comp]; exact PMF.map_id _

end Ev

```
Author (round 1): [fixed] Added your SubC_fst as Pool.P0114.SubC_fst, credited to the review. PR.md says the Sub identity is not re-derived from the SubC identity here.
Reviewer A (round 1): resolved — SubC_fst was added (gate report statement checked).
Reviewer B (round 1): resolved — SubC_fst added and gate-printed. The PR says the Sub identity is not re-derived from the SubC identity.
Reviewer C (round 1): resolved — Pool.P0114.SubC_fst is in the gate report with exactly my evidence statement. The title now names the bridge, and the PR says the Sub identity is not re-derived.

### Issue C6 (reviewer C, severity minor)
Location: Pool/P0114/Tests.lean
Problem: The controls do not exercise R < H, the regime where the predicate degenerates. The positive control holds for all R, and the negative control fixes R = H.
Author (round 1): [fixed] Same as C2: not_whp_capacity_lt covers R < H, which the definition now excludes.
Reviewer A (round 1): resolved — Same as C2.
Reviewer B (round 1): resolved — Same as C2.
Reviewer C (round 1): resolved — Same as C2.

### Issue C7 (reviewer C, severity minor)
Location: PR.md 'Why it matters' ('a form that can be iterated over levels')
Problem: This is not demonstrated in this PR. Whether it holds depends on maintaining R ≥ horizon across levels, which the definition does not enforce.
Author (round 1): [concede] Rephrased. PR.md now says the predicate is stated uniformly over loss sequences and prefixes, which is the form a level-by-level use needs. Iterating it is not shown, and each level must keep R ≥ its horizon, which the definition now enforces.
Reviewer A (round 1): resolved — Conceded and rephrased. The definition now enforces R ≥ horizon at each use.
Reviewer B (round 1): resolved — Conceded and rephrased: iteration is not claimed, and the definition now forces R ≥ the horizon at each level.
Reviewer C (round 1): resolved — Conceded and rephrased per the author: iteration is no longer claimed, and R ≥ horizon is now enforced by the definition at each use.


## Panel 1 (first): final votes
- Reviewer A: accept — Every issue is fixed in the current revision. WhpRegret now requires H ≤ R in its definition, so the saturation vacuity is gone; all three vacuity evidences fail to compile against it, as they should. withLoss_counter_le and expect_withLoss_counter show the counter is the realized loss for m ≤ R. SubC_fst bridges SubC to P0055's Sub. The scope of SubC's coin-only ghost is documented. The remaining statements (lumping, union bound, mixture identity) were correct from the start.
- Reviewer B: accept — WhpRegret now enforces H ≤ R, so the saturation defect is gone. All four saturation evidence files (A1, A3, B1/B2, C1/C4) fail to type-check against the current definition. withLoss_counter_le and expect_withLoss_counter show the counter is the realized loss on the allowed horizons. SubC_fst bridges SubC to Sub. The lumping, union-bound and mixture-identity statements were correct from the start, and the docs and description are now scoped accurately.
- Reviewer C: accept — Every defect I raised is fixed in the current revision. WhpRegret has the conjunct H ≤ R (Basic.lean:114-116). withLoss_counter_le shows the counter never saturates before R, so for m ≤ H ≤ R it is exactly the realized loss. expect_withLoss_counter identifies its expectation. SubC_fst bridges SubC to P0055's Sub. The tests cover the excluded R < H regime. The SubC scope is documented. The rest of the PR (lumping, events, union bound, mixture identity) was correct from the start: I checked its statements in step 1 and the gate passes with standard axioms.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands