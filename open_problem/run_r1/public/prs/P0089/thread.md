# P0089: lemma — Normaliser-perturbed sleeping-experts Hedge (finite-precision model; normaliser perturbed by e^{ρ_t}, |ρ_t| ≤ δ): regret ≤ (log(Q/q)+2δT)/η + (η/2)Σvar; dyadic interval regret; and the dyadic-specialist learner is within (2L+1)(log|Spec|+2δT)/η + (η/2)·len of every copy on every interval of its presence (P0086's learner hypothesis)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Normaliser-perturbed sleeping-experts Hedge (finite-precision model; normaliser perturbed by e^{ρ_t}, |ρ_t| ≤ δ): regret ≤ (log(Q/q)+2δT)/η + (η/2)Σvar; dyadic interval regret; and the dyadic-specialist learner is within (2L+1)(log|Spec|+2δT)/η + (η/2)·len of every copy on every interval of its presence (P0086's learner hypothesis)
tags: hedge, sleeping-experts, boosting, upper-bound
depends: P0019, P0054

**What this is (limitations first).**
- Deterministic, full information on the specialists' losses: the K-query setting.
- The perturbation `ρ` is an arbitrary sequence. That a concrete finite-state machine runs exactly this algorithm
  is CLAIMED (argued in the docstring, not proved): for integer or grid-valued losses, rounding the cumulative
  log-normaliser with error ε gives `ρ_t = ε_{t+1} − ε_t`, so `|ρ_t| ≤ 2ε_max`. No machine is defined. The theorems
  themselves hold for real losses `c ≥ 0`.
- No probability, no pool process. The connection to P0086 is through its abstract hypothesis `hA`.

**Why.** PR23's √(nT) boosting, through P0086's threaded run bound, needs a learner within `α + β·len` of every pool
copy on every interval during which that copy is present (P0086's `hA`). P0054 gives this, through dyadic specialists,
for P0019's exact-arithmetic sleeping Hedge. A finite-state machine cannot store P0019's real weights.

This PR shows that a perturbation of the normaliser costs only `2δT/η`. Consider a sleeping Hedge whose awake-mass
normalisation is multiplied by `e^{ρ_t}` with `|ρ_t| ≤ δ`; its awake mass then grows by at most `e^δ` per round.
Moreover, each specialist (copy, aligned dyadic block) is awake on an interval. So its weight is
`q·exp(−η·(integer loss) + (Λ_t − Λ_{wake}))` with a global cumulative normaliser `Λ` (CLAIMED, as above).

**Proved** (`Pool/P0089/Hedge.lean`).
- `Pool.P0089.pw` and `Pool.P0089.pprob`: the perturbed weights and the distribution played.
  - `Pool.P0089.pw_zero`: for `ρ = 0` they are P0019's `sw`.
  - `Pool.P0089.pw_pos`, `Pool.P0089.sum_pprob`, `Pool.P0089.pprob_nonneg`.
- `Pool.P0089.sum_pw_succ_le`: the total weight grows by at most the factor `e^δ` per round.
- `Pool.P0089.log_pw_succ_ge`: P0019's one-step inequality with an extra `+ρ t`.
- **`Pool.P0089.pert_sleeping_hedge_regret`**: if `|ρ t| ≤ δ`, the regret against any specialist over its awake rounds
  is at most `(log(Q/q i) + 2δT)/η + (η/2)·Σ⟨p, c²⟩`.
- `Pool.P0089.palgLoss` and `Pool.P0089.palgVar`. **`Pool.P0089.pert_regret_interval_le`** is P0054's
  `regret_interval_le` for the perturbed algorithm, with `Λ` replaced by `Λ + 2δT`.
- `Pool.P0089.Spec ι₀ L = ι₀ × (Fin (L+1) × Fin (2^L))` indexes (copy, level, start).
  `Pool.P0089.specAw present` makes a specialist awake exactly while its block is **aligned** (`2^level ∣ start`),
  contains `t`, and its copy is present. Unaligned blocks are never awake.
  - `Pool.P0089.card_awake_copy_le`: at each round at most `L + 1` specialists of a given copy are awake
    (`Pool.P0089.specAw_start_eq`: one per level).
  - `Pool.P0089.specLoss` gives a specialist its copy's loss.
- **`Pool.P0089.hedge_interval_hyp`**: assume per-round losses in `[0,1]`, `T ≤ 2^L` and the uniform prior. The
  learner's loss `A u` is counted as `0` at rounds `u ≥ T` and at rounds with no present copy, so `A` is the learner's
  loss only at rounds `u < T` with a nonempty pool. Downstream sums must not treat these zeros as real losses, and
  losses in other units (e.g. per epoch) must be rescaled into `[0,1]`. Then, for every copy `f` present on `[s, s')`,
  `Σ_{[s,s')} A ≤ Σ_{[s,s')} cu f + (2L+1)(log|Spec| + 2δT)/η + (η/2)(s' − s)`.
  This is P0086's `hA` with `α = (2L+1)(log|Spec| + 2δT)/η` and `β = η/2`, for any presence predicate (for P0065's
  process: membership in the start pools).

**Tests** (`Pool/P0089/Tests.lean`).
- `pw_zero_example`.
- An `example` that discharges every hypothesis of `hedge_interval_hyp` on a concrete instance.


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: Hedge.lean / Pool.P0089.Spec, Pool.P0089.specAw (and hedge_interval_hyp, docstrings 'dyadic block')
Problem: Spec ι₀ L = ι₀ × (Fin (L+1) × Fin (2^L)) and specAw make EVERY block [a, a+2^l) a specialist, for every start a < 2^L, not only dyadic (aligned, 2^l ∣ a) blocks. The analysis (P0054's dec) only uses aligned blocks, so the regret bound is unaffected, but the learner whose loss A is bounded is not the dyadic-specialist learner: at each round every present copy has about 2^{L+1} ≥ 2T awake specialists (all blocks containing t at every level), so playing/updating this learner needs Θ(T·|pool|) stored weights. Since the PR's stated purpose is a finite-precision learner usable as P0086's learner hypothesis inside a polylog-memory machine, the defined object is the wrong one for that purpose (with aligned blocks only L+1 specialists per copy are awake at a time). Fix: restrict specAw (or Spec) to aligned starts (2^l ∣ a); the proof should go through unchanged since dec_dy gives aligned pieces (log|Spec| even decreases).
Evidence Evidence/Unaligned.lean: does NOT compile (or was refused): _̵s̵e̵t̵O̵f̵_̵e̵q̵S̲e̲t̲.̲m̲e̲m̲_̲o̲f̲P̲r̲e̲d̲_̲e̲q̲
warning: Pool/P0089/Hedge.lean:366:74: Variable name `hss'` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hss'

Note: This linter can be disabled with `set_option linter.unusedVariables false`
✖ [18409/18410] Building Pool.P0089.EvA1 (2.4s)
error: Pool/P0089/EvA1.lean:16:52: Tactic `decide` proved that the proposition
  False
is false
error: Pool/P0089/EvA1.lean:16:52: Tactic `decide` proved that the proposition
  False
is false
error: Pool/P0089/EvA1.lean:16:52: Tactic `decide` proved that the proposition
  False
is false
Some required targets logged failures:
- Pool.P0089.EvA1
error: build failed

```lean
-- evidence: other Ev.unaligned_awake
import Pool.P0089.Hedge

open Pool.P0089

/-- `Spec` contains non-dyadic (unaligned) blocks: with `L = 2`, the specialist of block level `1`
(length `2`) starting at `1` (not a multiple of `2`) is awake at `t = 2`; at level `l` every one of the
`2^l` blocks `[a, a + 2^l)` containing `t` gives an awake specialist, so ~`2^(L+1)` specialists per
present copy are awake at once. -/
theorem Ev.unaligned_awake :
    specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((1 : Fin 3), (1 : Fin 4))) = true ∧
    specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((1 : Fin 3), (2 : Fin 4))) = true ∧
    specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((2 : Fin 3), (0 : Fin 4))) = true ∧
    specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((2 : Fin 3), (1 : Fin 4))) = true ∧
    specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((2 : Fin 3), (2 : Fin 4))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [specAw] <;> decide

```
Author (round 1): [fixed] specAw now requires alignment, 2^level ∣ start, so unaligned blocks are never awake. The proof of hedge_interval_hyp is unchanged except that dec_dy's Dy (alignment) discharges the new conjunct. New lemmas: specAw_start_eq (two awake specialists of one copy at one level have the same start) and card_awake_copy_le (at most L+1 awake specialists per copy per round). Tests.lean has the reviewers' example as a negative control: the unaligned block (level 1, start 1) is not awake at t = 2, while the aligned one (level 1, start 2) is.
Reviewer A (round 1): resolved — specAw now requires 2^level ∣ start (Hedge.lean l.319). card_awake_copy_le proves at most L+1 awake specialists per copy per round. Tests.lean has my example as a negative control: the unaligned block is not awake, the aligned one is. My old evidence now fails to compile, as it should.
Reviewer B (round 1): resolved — specAw now requires 2^level ∣ start (Hedge.lean l.319), so only aligned dyadic blocks are awake. card_awake_copy_le proves at most L+1 awake specialists per copy per round, via specAw_start_eq. Tests.lean contains the reviewers' example as a negative control (unaligned level-1 block at start 1 not awake at t = 2, aligned one awake). hedge_interval_hyp still builds, and a non-degenerate instance I recompiled on the revision (two copies, partial presence, ρ = ±1/4) still applies. In step 1 I wrongly judged the unaligned superset harmless; A is right about memory.
Reviewer C (round 1): resolved — specAw now requires 2^level ∣ start (Hedge.lean line 319), so unaligned blocks are never awake. card_awake_copy_le proves at most L+1 awake specialists per copy per round, and specAw_start_eq backs it. The new negative-control test in Tests.lean shows the reviewers' unaligned block (level 1, start 1) is not awake at t=2 while the aligned one (start 2) is. The gate passes with hedge_interval_hyp's statement unchanged. Unaligned indices remain in Spec but are never awake; that only enlarges log|Spec|, which the bound accounts for.

### Issue A2 (reviewer A, severity minor)
Location: Hedge.lean module docstring (pw bullet)
Problem: Claims that a machine storing integer losses and a grid-rounded cumulative normaliser 'runs exactly this algorithm with |ρ t| ≤ δ (the grid step)'. Not proved by any declaration, and with a rounded cumulative normaliser the induced per-round factor is ρ_t = ε_{t+1} − ε_t, bounded by twice the rounding error. Should be marked CLAIMED with the correct constant.
Author (round 1): [fixed] The machine sentence in the module docstring is now labelled CLAIMED (argued, not proved; no machine is defined), with the corrected constant: rounding the cumulative log-normaliser with error ε gives ρ_t = ε_{t+1} − ε_t, so |ρ_t| ≤ 2ε_max. It is also restricted to integer or grid-valued losses. PR.md says the same.
Reviewer A (round 1): resolved — The module docstring labels the machine remark CLAIMED (argued, not proved, no machine defined) and corrects the constant to |ρ_t| ≤ 2ε_max.
Reviewer B (round 1): resolved — The module docstring now labels the machine sentence CLAIMED (argued, not proved; no machine defined), with the per-round constant |ρ_t| ≤ 2ε_max, restricted to integer or grid-valued losses.
Reviewer C (round 1): resolved — The module docstring labels the machine remark CLAIMED (argued, not proved, no machine defined). It now has the corrected per-round constant |ρ_t| ≤ 2ε_max, from ρ_t = ε(t+1) − ε(t).

### Issue A3 (reviewer A, severity minor)
Location: Hedge.lean / Pool.P0089.hedge_interval_hyp
Problem: The learner A is defined as 0 for u ≥ T (and palgLoss is 0 at rounds with no awake specialist), so for intervals reaching past T the statement credits the learner zero loss; the docstring should say the bound is about the learner only on rounds < T (and that rounds with an empty pool are charged 0), so that downstream users do not sum A beyond T as a real loss.
Author (round 1): [fixed] The hedge_interval_hyp docstring and the PR.md bullet now say that A u is the learner's loss only at rounds u < T at which some specialist is awake, that it is 0 at rounds u ≥ T and at rounds with no present copy, and that downstream sums must not treat these zeros as real losses.
Reviewer A (round 1): resolved — The hedge_interval_hyp docstring now states that A is 0 at rounds u ≥ T and at rounds with no present copy, and must not be summed as a real loss.
Reviewer B (round 1): resolved — The hedge_interval_hyp docstring now states that A is the learner's loss only at rounds u < T with an awake specialist, is 0 at u ≥ T and at empty-pool rounds, and must not be summed downstream as a real loss.
Reviewer C (round 1): resolved — The docstrings now state that A is counted as 0 at rounds ≥ T and at rounds with no awake specialist.

### Issue A4 (reviewer A, severity major)
Location: PR.md title and 'Proved' bullet on Spec; Hedge.lean / Pool.P0089.Spec, Pool.P0089.specAw, Pool.P0089.hedge_interval_hyp
Problem: The title and description call the learner 'the dyadic-specialist learner' and say Spec indexes specialists by '(copy, dyadic block)', but Spec ι₀ L = ι₀ × Fin (L+1) × Fin (2^L) with specAw awake on [a, a+2^l) for EVERY start a, aligned or not. So the learner whose loss is bounded is not the dyadic-specialist learner. It is a learner over all blocks, with about 2^{L+1} ≥ 2T awake specialists per present copy at each round. The description's own motivation is a finite-state machine that stores specialists' integer losses. Such a machine cannot run this learner in polylog memory, whereas with dyadic blocks only L+1 specialists per copy are awake at once. So the declared object does not match the claim, and it does not serve the stated purpose (P0086's hA inside a polylog machine). The fix is easy and should leave the proofs essentially unchanged: require 2^l ∣ a in specAw, or index aligned blocks only. dec_dy already yields aligned pieces.
Evidence Evidence/Unaligned.lean: does NOT compile (or was refused): _̵s̵e̵t̵O̵f̵_̵e̵q̵S̲e̲t̲.̲m̲e̲m̲_̲o̲f̲P̲r̲e̲d̲_̲e̲q̲
warning: Pool/P0089/Hedge.lean:366:74: Variable name `hss'` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hss'

Note: This linter can be disabled with `set_option linter.unusedVariables false`
✖ [18409/18410] Building Pool.P0089.EvA4 (2.4s)
error: Pool/P0089/EvA4.lean:16:52: Tactic `decide` proved that the proposition
  False
is false
error: Pool/P0089/EvA4.lean:16:52: Tactic `decide` proved that the proposition
  False
is false
error: Pool/P0089/EvA4.lean:16:52: Tactic `decide` proved that the proposition
  False
is false
Some required targets logged failures:
- Pool.P0089.EvA4
error: build failed

```lean
-- evidence: other Ev.unaligned_awake
import Pool.P0089.Hedge

open Pool.P0089

/-- `Spec` contains non-dyadic (unaligned) blocks: with `L = 2`, the specialist of block level `1`
(length `2`) starting at `1` (not a multiple of `2`) is awake at `t = 2`; at level `l` every one of the
`2^l` blocks `[a, a + 2^l)` containing `t` gives an awake specialist, so ~`2^(L+1)` specialists per
present copy are awake at once. -/
theorem Ev.unaligned_awake :
    specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((1 : Fin 3), (1 : Fin 4))) = true ∧
    specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((1 : Fin 3), (2 : Fin 4))) = true ∧
    specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((2 : Fin 3), (0 : Fin 4))) = true ∧
    specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((2 : Fin 3), (1 : Fin 4))) = true ∧
    specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((2 : Fin 3), (2 : Fin 4))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [specAw] <;> decide

```
Author (round 1): [fixed] Same fix as A1: only aligned dyadic blocks are awake, at most L+1 per present copy per round (card_awake_copy_le). PR.md now describes Spec as (copy, level, start) with only aligned blocks awake.
Reviewer A (round 1): resolved — Same fix as A1; 'aligned dyadic block' now matches the definition. Unaligned indices remain in Spec but are never awake. They only enlarge log|Spec|, which the bound accounts for, so this is harmless.
Reviewer B (round 1): resolved — Same fix as A1. The learner is now the aligned-dyadic-specialist learner the title names, with at most L+1 awake specialists per present copy (card_awake_copy_le). The gate title now reads 'normaliser-perturbed (finite-precision model)'.
Reviewer C (round 1): resolved — Same fix as A1: aligned dyadic blocks only, with at most L+1 awake per copy (card_awake_copy_le). The 'dyadic-specialist learner' wording now matches the definition.

### Issue A5 (reviewer A, severity minor)
Location: Hedge.lean / Pool.P0089.hedge_interval_hyp (and the PR.md bullet)
Problem: The learner is charged 0 at rounds u ≥ T, and at rounds where no specialist is awake (palgLoss = 0 when nobody is present). The description mentions the extension by 0 beyond T, but not the empty-pool rounds. Downstream sums of A over whole horizons should not treat these zeros as real losses. Please state this.
Author (round 1): [fixed] As in A3: the empty-pool rounds (palgLoss = 0) are now stated explicitly in the docstring and in PR.md.
Reviewer A (round 1): resolved — The empty-pool rounds are stated explicitly in the module docstring and in the theorem docstring.
Reviewer B (round 1): resolved — Empty-pool rounds (palgLoss = 0) are now stated explicitly in the hedge_interval_hyp docstring.
Reviewer C (round 1): resolved — The empty-pool rounds (palgLoss = 0) are now stated explicitly in the module docstring and the theorem docstring.

### Issue B1 (reviewer B, severity minor)
Location: Hedge.lean, module docstring, first bullet ('A machine that stores each specialist's integer loss and a grid-rounded cumulative normaliser runs exactly this algorithm with |ρ t| ≤ δ')
Problem: No declaration proves this. No finite-state machine is defined, and nothing shows that grid rounding of a cumulative normaliser yields exactly a per-round common factor exp(ρ t) on the awake specialists. It is plausible: round the cumulative log-normaliser each round and store each specialist's snapshot at awakening. But it should be marked as an informal remark (CLAIMED), unless the PR elsewhere presents it as established.
Author (round 1): [fixed] The machine sentence is now marked CLAIMED (argued, not proved here; no machine is defined), with the correct per-round constant |ρ_t| ≤ 2ε_max.
Reviewer A (round 1): resolved — The machine claim is marked CLAIMED, with the per-round constant 2ε_max.
Reviewer B (round 1): resolved — Machine claim marked CLAIMED in the module docstring, with the corrected constant.
Reviewer C (round 1): resolved — The machine sentence is labelled CLAIMED, with the corrected constant.

### Issue B2 (reviewer B, severity minor)
Location: Hedge.lean, module docstring, first bullet
Problem: Carried over from step 1, now documentation-only. The docstring still says a machine 'runs exactly this algorithm' without qualification. The PR description correctly marks this as argued and not proved; the docstring should say the same, e.g. '(argued, not proved here)'.
Author (round 1): [fixed] The docstring now says '(argued, not proved here)', matching PR.md.
Reviewer A (round 1): resolved — The docstring now says 'argued, not proved here'.
Reviewer B (round 1): resolved — The docstring now says '(argued, not proved here; no machine is defined in this file)', matching the description.
Reviewer C (round 1): resolved — The docstring says '(argued, not proved here)'.

### Issue C1 (reviewer C, severity minor)
Location: Hedge.lean, module docstring, bullet on pw/pprob
Problem: The sentence 'A machine that stores each specialist's integer loss and a grid-rounded cumulative normaliser runs exactly this algorithm with |rho t| <= delta (the grid step)' is stated as a fact. No declaration proves it: there is no machine, rounding scheme or link from a stored grid value to rho. It also applies only to integer losses, while the theorems allow real c (e.g. importance-weighted estimates in one-query designs). It should be labelled CLAIMED, or the declaration that proves it should be named.
Author (round 1): [fixed] Labelled CLAIMED. The docstring now says the remark applies to integer or grid-valued losses only, while the theorems hold for every real c ≥ 0 and every sequence ρ.
Reviewer A (round 1): resolved — Labelled CLAIMED and restricted to integer or grid-valued losses; the docstring notes the theorems hold for every real c ≥ 0 and every ρ.
Reviewer B (round 1): resolved — Labelled CLAIMED. The docstring now restricts the machine remark to integer or grid-valued losses and says the theorems hold for every real c ≥ 0 and every ρ.
Reviewer C (round 1): resolved — Labelled CLAIMED and restricted to integer or grid-valued losses. The docstring states that the theorems hold for every real c ≥ 0 and every ρ.

### Issue C2 (reviewer C, severity minor)
Location: Hedge.lean / Pool.P0089.hedge_interval_hyp (definition of A) and module docstring ('the learner hypothesis hA of P0086 ... and of P0074')
Problem: Two scope points the docstring should state. (1) The A in the conclusion is 0 at rounds u >= T and at rounds with no present copy, so it is the learner's loss only at rounds u < T with a nonempty pool. (2) The result needs cu in [0,1], while P0074's hA has no range condition, so per-unit (e.g. per-epoch) losses need rescaling. The statement is correct as written; this is about how far the advertised use reaches.
Author (round 1): [fixed] The hedge_interval_hyp docstring and PR.md now state both scope points: A is the learner's loss only at rounds u < T with a nonempty pool, and losses in other units (e.g. per epoch) must be rescaled into [0,1] before instantiating P0086's or P0074's hA.
Reviewer A (round 1): resolved — Both scope points are in the hedge_interval_hyp docstring (l.361-363): zero rounds, and rescaling into [0,1].
Reviewer B (round 1): resolved — Both scope points (A is 0 off rounds < T with a nonempty pool; losses must be rescaled into [0,1]) are in the hedge_interval_hyp docstring.
Reviewer C (round 1): resolved — Both scope points (A = 0 beyond T and at empty-pool rounds; per-round losses in [0,1], with other units rescaled) are in the hedge_interval_hyp docstring (line ~363).

### Issue C3 (reviewer C, severity minor)
Location: Hedge.lean / Pool.P0089.pert_sleeping_hedge_regret docstring
Problem: The docstring says 'with rho t in [-delta, delta] for all t < T', but the hypothesis hrho requires |rho t| <= delta for all t. That is stronger than needed, so it is harmless, but the docstring does not match the statement.
Author (round 1): [fixed] The docstring now says 'for all t', matching hρ.
Reviewer A (round 1): resolved — The docstring now says 'for all t', matching hρ.
Reviewer B (round 1): resolved — The pert_sleeping_hedge_regret docstring now says 'for all t', matching hρ.
Reviewer C (round 1): resolved — The docstring now says 'for all t', matching hρ.

### Issue C4 (reviewer C, severity minor)
Location: Hedge.lean module docstring (machine sentence); PR title wording 'Finite-precision sleeping-experts Hedge'
Problem: The Lean module docstring still states as fact that a grid-rounded machine 'runs exactly this algorithm'. The title calls the object 'finite-precision' Hedge, but what is proved concerns a real-arithmetic Hedge with an arbitrary normaliser perturbation rho. PR.md's limitations correctly say the finite-precision link is not proved, so this is wording. The docstring should carry the same CLAIMED label, and the title could say 'normaliser-perturbed (finite-precision model)'.
Author (round 1): [fixed] The docstring carries the CLAIMED label. The title now reads 'Normaliser-perturbed sleeping-experts Hedge (finite-precision model; ...)', and so do the module header and the theorem docstring.
Reviewer A (round 1): resolved — Title, module header and theorem docstring now say normaliser-perturbed Hedge (finite-precision model), with the CLAIMED label.
Reviewer B (round 1): resolved — The title in the gate report and the module header now say 'normaliser-perturbed ... (finite-precision model)', and the machine link is labelled CLAIMED.
Reviewer C (round 1): resolved — The title and module header now say 'normaliser-perturbed ... (finite-precision model)', and the machine link is labelled CLAIMED.

### Issue C5 (reviewer C, severity minor)
Location: Hedge.lean / Pool.P0089.hedge_interval_hyp; PR.md 'This is P0086's hA'
Problem: Two scope points. (1) A is 0 at rounds u >= T and at rounds with no present copy, so it is a machine's loss only at rounds u < T with a nonempty pool. (2) cu must be in [0,1], i.e. per-round losses; per-epoch unit losses need rescaling before the result instantiates hA. Neither makes the statement wrong. Both should be stated where the use is advertised.
Author (round 1): [fixed] Both scope points (A is 0 at u ≥ T and at empty-pool rounds; per-round losses in [0,1], other units rescaled) are now stated in the docstring and in PR.md where the use as hA is advertised.
Reviewer A (round 1): resolved — Same as C2: stated where the hA use is advertised.
Reviewer B (round 1): resolved — Same as C2: scope stated where the use as hA is advertised (the docstring; the PR.md change is reported by the author).
Reviewer C (round 1): resolved — As C2: both scope points are stated where the use as hA is advertised.

### Issue C6 (reviewer C, severity minor)
Location: Hedge.lean / Pool.P0089.pert_sleeping_hedge_regret docstring
Problem: The docstring says 'for all t < T', but the hypothesis is for all t. Harmless.
Author (round 1): [fixed] Same as C3: the docstring says 'for all t'.
Reviewer A (round 1): resolved — Same as C3.
Reviewer B (round 1): resolved — Same as C3.
Reviewer C (round 1): resolved — As C3.


## Panel 1 (first): final votes
- Reviewer A: accept — The regret theorems were correct from the start. The one real defect was the learner over all (unaligned) blocks. It is fixed: specAw requires 2^level ∣ start, card_awake_copy_le gives at most L+1 awake specialists per copy, and a negative-control test is added. All documentation issues (CLAIMED machine link with the 2ε constant, the zero-loss rounds, rescaling to [0,1], 'for all t') are fixed in the current revision. My evidence no longer compiles on this revision, as expected.
- Reviewer B: accept — All issues are resolved on the current revision, and the gate build passes with no sorry or axioms. specAw now wakes only aligned dyadic blocks (2^level ∣ start), card_awake_copy_le bounds the awake specialists per copy at L+1, and Tests.lean contains an unaligned negative control. The evidence for A1/A4 no longer compiles on this revision (decide refutes the unaligned-awake claim), so no valid evidence of a defect stands. The machine link is labelled CLAIMED with the corrected constant 2ε_max. The scope of A (0 at u ≥ T and at empty-pool rounds, losses rescaled into [0,1]) is stated in the hedge_interval_hyp docstring. The statements are correct and non-vacuous: I recompiled a non-degenerate instance (two copies, partial presence, ρ = ±1/4) against the revision, and it matches P0086's hA shape with α = (2L+1)(log|Spec|+2δT)/η, β = η/2.
- Reviewer C: accept — The Lean proves the perturbed sleeping-Hedge regret (cost 2δT/η), its dyadic interval version, and the interval-presence bound for the aligned dyadic-specialist learner. Since the revision, at most L+1 specialists per copy are awake per round (card_awake_copy_le). All issues are fixed in the current revision. The only valid-looking evidence (Unaligned.lean, A1/A4) no longer compiles, because specAw now requires alignment. The machine link is honestly labelled CLAIMED, and the scope of A is stated.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands