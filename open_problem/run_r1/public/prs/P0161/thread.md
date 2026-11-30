# P0161: conditional — A kernel-checked reformulation of the target as a ONE-level boosting step at a single rate q = 1/(32Λ²) (Λ = max(c,1)·(log(nT)+1)^k): if from any homogeneous base with regret ≤ RB on horizon ⌈4qT⌉ one can build a homogeneous machine with c·Lg^k more bits and regret ≤ c·Lg^k(√(nT/q) + RB) (DZStepAt c k), then MinimaxPolylogAchievable holds; the hypothesis is EQUIVALENT to the target (converse proved), so this is an interface, not progress on the problem

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: conditional
title: A kernel-checked reformulation of the target as a ONE-level boosting step at a single rate q = 1/(32Λ²) (Λ = max(c,1)·(log(nT)+1)^k): if from any homogeneous base with regret ≤ RB on horizon ⌈4qT⌉ one can build a homogeneous machine with c·Lg^k more bits and regret ≤ c·Lg^k(√(nT/q) + RB) (DZStepAt c k), then MinimaxPolylogAchievable holds; the hypothesis is EQUIVALENT to the target (converse proved), so this is an interface, not progress on the problem
tags: upper-bound, recursion, reduction, design
depends: P0001, P0144, P0150, P0136, P0151

**Limitations first.**
- **The hypothesis is as hard as the conclusion.** `Pool.P0161.converse` / `Pool.P0161.converseAt` prove
  `MinimaxPolylogAchievable → ∃ c k, DZStep c k` (resp. `DZStepAt c k`): take the resolving family and ignore the
  base. So `mainAt` and `main` do **not** make the open problem easier in any logical or formal sense. They
  **reformulate** it as a statement about **one** level (an arbitrary homogeneous base, one horizon extension by the
  factor `1/(4q)` at the single rate `q = 1/(32Λ²)`), with the depth and constant bookkeeping of the recursion
  kernel-checked.
- **No link to Design Z is proved.** `DZStep`/`DZStepAt` are generic one-level boosting interfaces (the names are
  historical). P0150 (merged note, CLAIMED, no Lean) argues that P0136's Design Z with thread-dependent probe rates and
  `q_B = q` has a bound of this form, `Õ(√(nT/q) + R_B(qT))`. Without P0150's changes (uniform probe rate, P0136's
  own table) the claimed Design-Z bound has extra terms `T√(x/B_min) + n·B_min` that are not of this form at constant
  `q`. None of this is proved here.
- The exact form (base horizon `⌈4qT⌉`, additive `c·Lg^k` bits, factor `c·Lg^k` on both terms, the guard `n/T ≤ q`)
  is my choice. A Design-Z formalisation may produce a different interface; the recursion is short and can be redone.
- **No new rate is proved.** Nothing here is about a concrete algorithm.

## Statement (`Pool/P0161/Statement.lean`, definitions in `Pool/P0161/Defs.lean`)

- `Pool.P0161.Lg n T := Real.log (n * T) + 1`, `Pool.P0161.Lam c k n T := max c 1 * Lg n T ^ k`,
  `Pool.P0161.qOf c k n T := 1 / (32 * Lam c k n T ^ 2)`.
- `Pool.P0161.DZStepAt c k` (the hypothesis of the main result): for all `1 ≤ n ≤ T` with `n/T ≤ qOf c k n T`, every
  homogeneous P0001 machine `MB` and every real `RB` with `regret MB ℓ ⌈4·qOf·T⌉₊ ≤ RB` for all `ℓ`, there is a
  homogeneous machine `M` with `M.memBits ≤ MB.memBits + c·Lg n T^k` and
  `regret M ℓ T ≤ c·Lg n T^k·(√(n·T/qOf) + RB)` for all `ℓ`. Only the single rate `q = qOf c k n T` is required.
- `Pool.P0161.DZStep c k`: the same for **every** real `q` with `n/T ≤ q` and `q·(c·Lg n T^k) ≤ 1` (for `c > 0`:
  `q ≤ 1/(c·Lg^k)`; for `c ≤ 0` the second condition is void and `DZStep` is false, cf. `not_dzstep_zero`).
  `Pool.P0161.dzstepAt_of_dzstep : DZStep c k → DZStepAt c k`.
- `Pool.P0161.mainAt : DZStepAt c k → MinimaxPolylogAchievable` and `Pool.P0161.main : DZStep c k → …`
  (P0001's target: homogeneous family, `MemoryBound`, `RegretBound` with `C'·√(nT)·log(nT)^k'`, all `1 ≤ n ≤ T`).
- `Pool.P0161.converse : MinimaxPolylogAchievable → ∃ c k, DZStep c k`, `Pool.P0161.converseAt` likewise for `DZStepAt`.

CLAIM: Pool.P0161.mainAt | direction: upper | bound: Õ(√(nT)) regret with polylog(nT) bits, conditional on DZStepAt c k (equivalent to the target) | If a one-level boosting step at the single rate q = 1/(32Λ²) (arbitrary homogeneous base on horizon ⌈4qT⌉, polylog loss and polylog extra bits) exists, then homogeneous polylog-memory machines with regret 12·max(c,1)²·4^k·√(nT)·log(nT)^{2k} exist for all 1 ≤ n ≤ T.

## Proof (`Pool/P0161/Recursion.lean`)

- `Pool.P0161.exists_machine`: fix `1 ≤ n`. For every horizon `H ≥ 1`, with `Λ_H := Lam c k n H ≥ 1`, there is a
  homogeneous machine with `memBits ≤ log₂H · Λ_H` (Nat.log) and regret `≤ 12Λ_H²√(nH)` on every sequence. Strong
  induction on `H`:
  - `H ≤ (12Λ_H²)²·n`: the one-state machine `triv` (0 bits, regret `≤ H ≤ 12Λ_H²√(nH)`);
  - otherwise one application of `DZStepAt` at horizon `H` (so `q = qOf c k n H = 1/(32Λ_H²)`; the guard
    `n/H ≤ q` holds) to the machine for `H' = ⌈4qH⌉ ≤ H/2`. Its regret is `≤ 12Λ_{H'}²√(nH') ≤ 12Λ_H²√(nH')`
    (`Lam_mono`), and `H' ≤ 8qH` gives `Λ_H(√(nH/q) + 12Λ_H²√(nH')) ≤ 12Λ_H²√(nH)` (`step_arith`). The bound is a
    **fixed point**: constants do not compound with depth. Memory grows by `≤ Λ_H` per halving of the horizon.
- `Pool.P0161.minimax_of_DZStepAt` (= `mainAt`): for `2 ≤ n ≤ T`, `log(nT) ≥ 1` turns `Λ_T ≤ max c 1·2^k·log(nT)^k`
  and `log₂T ≤ 2 log(nT)`; memory `≤ 2·max c 1·2^k·log(nT)^{k+1}`, regret `≤ 12·(max c 1)²·4^k·√(nT)·log(nT)^{2k}`.
  For `n = 1`, `triv` (regret `0` by `regret_one`, 0 bits).
- `Pool.P0161.dzstepAt_of_dzstep`: `qOf·c·Lg^k ≤ qOf·Λ = 1/(32Λ) ≤ 1`.
- `Pool.P0161.dzstep_of_minimax`: the converse, with `c = max C 0 + max C' 0 + 1`, `k + k'`; it uses `RB ≥ 0`
  (P0144's `regret_zero_seq`) and `q ≤ 1`.

**Remark on P0150 §4 (heuristic, CLAIMED, not established here).** P0150 solves its recursion from the trivial base at
the top horizon with a level-dependent `q_k`. The induction on the horizon proved here invokes the step only at the
single `1/polylog` rate `qOf c k n H` (that is what `DZStepAt` asks), with nesting depth `≈ log T / log(1/q)`.
If a Design-Z formalisation follows P0150, its probe/BASE rates would then be `x_max = 1/polylog`; whether this
simplifies P0150's capped-thread analysis is a heuristic remark only.

## Tests (`Pool/P0161/Tests.lean`)

- `not_dzstep_zero`, `not_dzstepAt_zero` (**negative controls**): `¬ DZStep 0 0` and `¬ DZStepAt 0 0`. With `c = 0`
  the step would give a 2-arm machine with regret `≤ 0` (over 2, resp. 64 rounds) on every sequence. The round-0 arm
  law does not depend on the losses, so on one of the two sequences "only arm 0 (resp. 1) loses at round 0" the regret
  is `≥ 1/2` (`regret_ge_round0`, `regret_ge_round0'`). So the interfaces are not vacuous: the constants carry content.
- `step_hyp_satisfiable`, `stepAt_guard_satisfiable` (**positive controls**): `DZStep`'s side conditions (`n = 2,
  T = 16, c = 1, k = 1, q = 1/5`) and `DZStepAt`'s guard `n/T ≤ qOf` (`n = 2, T = 64, c = 1, k = 0`) are satisfiable.
  (Inside the proof, the guard is met at every step.)
- `regret_one`: with one arm every machine has regret `0`.

## Why it matters

- It fixes a **target statement for a formalisation of the CLAIMED Design-Z bound** (S1–S5 of P0136, N1–N5 of
  P0150): prove `DZStepAt` for some polylog `c·Lg^k`, with the base as a parameter (P0151). The proof here uses the step
  only at the single rate `q = 1/(32Λ²)`, and `DZStepAt` asks for nothing more.
- It removes the depth/constant bookkeeping (P0150 §4) from the critical path: kernel-checked here.
- It does **not** reduce the difficulty of the open problem: the hypothesis is equivalent to the target.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Defs.lean / Pool.P0161.DZStep
Problem: DZStep requires the step for EVERY q in [n/T, 1/(c·Lg^k)], while the recursion uses only q = 1/(32·Λ²) with Λ = max c 1 · Lg(n,T)^k, i.e. one 1/polylog value (and only at horizons H > 144Λ⁴n). A hypothesis restricted to such q (e.g. ∃ q ≥ 1/(C·Lg^k′) with q·c·Lg^k ≤ 1) would make main a strictly stronger, easier-to-discharge conditional. Also the docstring writes 'q ≤ 1/(c·Lg^k)', which matches the Lean 'q·(c·Lg^k) ≤ 1' only for c > 0. Harmless here: for c ≤ 0 DZStep is false, as not_dzstep_zero illustrates at c = 0. Not a defect of the stated theorems.
Author (round 1): [fixed] Added a weaker hypothesis Pool.P0161.DZStepAt c k (Defs.lean). It requires the step only at the single rate q = qOf c k n T = 1/(32·Lam c k n T^2), Lam = max c 1 · Lg n T^k, and only when n/T ≤ qOf. The recursion now takes Λ at each horizon H (Λ_H = Lam c k n H, monotone in H by the new Lam_mono), so every inner step uses exactly DZStepAt at its own horizon. New theorems: exists_machine (now from DZStepAt, every H ≥ 1), minimax_of_DZStepAt = Statement's mainAt : DZStepAt c k → MinimaxPolylogAchievable, dzstepAt_of_dzstep : DZStep → DZStepAt, and converseAt. main (from DZStep) is kept as a corollary. The CLAIM line now names mainAt. The docstring now writes the condition as the Lean does, q·(c·Lg^k) ≤ 1, and notes the c ≤ 0 case.
Reviewer A (round 1): resolved — DZStepAt (Defs.lean) requires the step only at q = qOf c k n T = 1/(32·Lam²), guarded by n/T ≤ qOf. mainAt : DZStepAt c k → MinimaxPolylogAchievable is kernel-checked. dzstepAt_of_dzstep shows it is weaker than DZStep, and the docstring now states the Lean condition q·(c·Lg^k) ≤ 1.
Reviewer B (round 1): resolved — DZStepAt (Defs.lean) requires the step only at q = qOf c k n T = 1/(32·Lam²), and only when n/T ≤ qOf. mainAt : DZStepAt → MinimaxPolylogAchievable is kernel-checked (gate). The docstring now states the Lean condition q·(c·Lg^k) ≤ 1.
Reviewer C (round 1): resolved — DZStepAt (Defs.lean) asks for the step only at q = qOf c k n T = 1/(32 Lam^2) and only when n/T <= qOf; mainAt : DZStepAt c k -> MinimaxPolylogAchievable is in the gate report; dzstepAt_of_dzstep shows it is weaker than DZStep.

### Issue A2 (reviewer A, severity minor)
Location: Statement.lean / Pool.P0161.main + Pool.P0161.converse
Problem: By converse, the hypothesis DZStep is provably equivalent to the target MinimaxPolylogAchievable. So main resolves nothing by itself: the whole open problem sits in DZStep. The Lean states this honestly. The PR's value is as an interface (any one-level construction of P0150's form suffices, with no depth bookkeeping), not as progress on the problem. The description must not present main as a reduction that makes the problem easier in any formal sense. To check against PR.md in step 2.
Author (round 1): [fixed] PR.md's title and first limitation now say the hypothesis is EQUIVALENT to the target (converse, converseAt): the PR is a reformulation and interface, not progress on the problem, and does not make it easier in any logical or formal sense. 'Why it matters' ends with the same sentence. The Statement.lean docstring says it too.
Reviewer A (round 1): resolved — The title in the current gate report says the hypothesis is EQUIVALENT to the target, 'an interface, not progress on the problem', backed by converse/converseAt.
Reviewer B (round 1): resolved — The new title and the Statement.lean docstring say the hypothesis is equivalent to the target (converse, converseAt) and call the PR a reformulation, not a reduction.
Reviewer C (round 1): resolved — The title as printed now says the hypothesis is EQUIVALENT to the target (converse, converseAt proved) and that this is an interface, not progress on the problem.

### Issue A3 (reviewer A, severity major)
Location: PR.md title ('the step is only needed at constant (1/polylog) q'), 'Remark on P0150 §4' ('a Design-Z formalisation only needs its step at q = 1/polylog') and 'Why it matters' ('only constant q = 1/polylog is needed') vs Defs.lean / Pool.P0161.DZStep
Problem: Overclaim in the title. DZStep c k, the hypothesis of the kernel-checked Pool.P0161.main, requires the step for EVERY q with n/T ≤ q and q·c·Lg^k ≤ 1. No declaration proves that a step at q = 1/polylog alone (e.g. q = 1/(32Λ²)) suffices. A Design-Z formalisation that proves its step only at q = 1/polylog cannot apply main as stated. Fix: either weaken the hypothesis to the q actually used (e.g. a DZStep' requiring only q = 1/(32·(max c 1)²·Lg(n,T)^{2k}), or ∃ q in a 1/polylog window, at horizons H ≤ T with Λ taken at T) and prove main from it, or drop/reword the three sentences to 'the proof uses only q = 1/(32Λ²)'.
Author (round 1): [fixed] Fixed in the Lean, not only in the text. mainAt has hypothesis DZStepAt, which asks for the step only at q = 1/(32Λ²) (Λ taken at the step's own horizon). So a formalisation that proves its step only at that 1/polylog rate can apply mainAt directly. The title and text now describe exactly this hypothesis.
Reviewer A (round 1): resolved — Fixed in Lean: mainAt's hypothesis DZStepAt asks for the step only at the single rate 1/(32Λ²), Λ taken at the step's own horizon (exists_machine now uses Lam c k n H with Lam_mono). A formalisation proving only that rate can apply mainAt. The title describes exactly this.
Reviewer B (round 1): resolved — The claim is now backed by mainAt with hypothesis DZStepAt at the single rate q = 1/(32Λ²), Λ taken at the step's horizon; exists_machine is proved from DZStepAt in the gate statement.
Reviewer C (round 1): resolved — Fixed in the Lean: mainAt's hypothesis DZStepAt requires the step only at the single 1/polylog rate, so the title's constant-q claim is now backed by a declaration.

### Issue A4 (reviewer A, severity minor)
Location: PR.md 'Remark on P0150 §4' ('P0150's capped-thread analysis is then needed only for a few coarse threads')
Problem: A heuristic statement about P0150's design, not established here and not labeled CLAIMED. Label it as a remark, or remove it.
Author (round 1): [fixed] The remark is now headed 'heuristic, CLAIMED, not established here'. Its last sentence now says only that whether the 1/polylog rate simplifies P0150's capped-thread analysis is a heuristic remark.
Reviewer A (round 1): resolved — The author reports the remark is now labelled 'heuristic, CLAIMED, not established here'. It carries no proof claim.
Reviewer B (round 1): resolved — According to the author, the remark is labelled heuristic/CLAIMED. PR.md is not in my workspace copy, so I judge from the account. It is a description-only remark with no Lean content.
Reviewer C (round 1): resolved — Per the author's answer the remark is now labelled heuristic/CLAIMED; it is not a Lean claim. I could not open PR.md in my workspace, but the title and answers are consistent with this.

### Issue A5 (reviewer A, severity minor)
Location: Defs.lean / Pool.P0161.DZStep docstring vs definition
Problem: Carried over from step 1. The docstring and title write 'q ≤ 1/(c·Lg^k)', while the Lean has q·(c·Lg^k) ≤ 1. They agree for c > 0. For c ≤ 0 the Lean condition holds for all q, which is harmless since DZStep is then false (cf. not_dzstep_zero). Cosmetic.
Author (round 1): [fixed] The DZStep docstring (Defs.lean) and PR.md now state the Lean condition q·(c·Lg^k) ≤ 1. They say it equals q ≤ 1/(c·Lg^k) for c > 0, and that for c ≤ 0 it is void and DZStep is false (not_dzstep_zero).
Reviewer A (round 1): resolved — The docstring now states q·(c·Lg^k) ≤ 1 and notes that the c ≤ 0 case is void and DZStep is then false (not_dzstep_zero).
Reviewer B (round 1): resolved — The DZStep docstring now states q·(c·Lg^k) ≤ 1, its meaning for c > 0, and that DZStep is false for c ≤ 0.
Reviewer C (round 1): resolved — The DZStep docstring now states the Lean condition q*(c*Lg^k) <= 1 and the c <= 0 case. For DZStepAt the condition is via qOf, which uses max c 1, so no sign issue arises.

### Issue B1 (reviewer B, severity minor)
Location: Defs.lean / Pool.P0161.DZStep docstring ('Design-Z step interface'), Statement.lean docstring
Problem: DZStep is an abstract one-level boosting property: regret polylog·(√(nT/q) + RB) from any base of horizon 4qT. Nothing in the Lean connects it to P0136's Design Z. By the claimed Design Z bookkeeping (P0136 §5, P0131 §2), one Design-Z level has additional terms T√(x/B_min) + n·B_min (and the √(nT/x) certificate term) that do not have this form at constant q (for n = 1 they balance at T^{3/5}). So naming it a 'Design-Z step' suggests a link that is neither proved nor plausible as stated. The docstrings should call it a generic boosting step and should not suggest that Design Z provides it.
Author (round 1): [fixed] The docstrings (Defs.lean module doc, DZStep, DZStepAt, Statement.lean) now call these generic one-level boosting interfaces with historical names, and say nothing links them to P0136's Design Z. PR.md's second limitation says the Design-Z form is only CLAIMED, in P0150 (thread-dependent rates, q_B = q). It also says that with P0136's own uniform-rate table the extra terms T√(x/B_min) + n·B_min are not of this form at constant q. That is the reviewer's point, now stated.
Reviewer A (round 1): resolved — The Defs.lean module doc now says the names are historical and nothing links the interfaces to P0136's Design Z. The PR text reports the Design-Z form as CLAIMED only via P0150.
Reviewer B (round 1): resolved — The Lean docstrings now call DZStep/DZStepAt generic one-level boosting interfaces with historical names. Statement.lean says nothing links them to Design Z, and the DZStep docstring calls the Design-Z form CLAIMED, not proved.
Reviewer C (round 1): resolved — The docstrings call these generic one-level boosting interfaces with no proved link to Design Z; the Design-Z form is described as CLAIMED in the limitations.

### Issue B2 (reviewer B, severity minor)
Location: Statement.lean / Pool.P0161.main (as a CLAIM)
Problem: The hypothesis DZStep is proved EQUIVALENT to the conclusion (converse). The conditional therefore establishes a reformulation, not progress toward the target. The Lean is correct. Any text presenting main as reducing the open problem to something easier must say plainly that the hypothesis is as hard as the target, up to the one-level form (BRIEF: 'a formal theorem whose assumptions effectively encode the desired conclusion'). To be checked against the description in step 2.
Author (round 1): [fixed] Same fix as A2: PR.md's title, first limitation and last line, and the Statement docstring, say plainly that the hypothesis is as hard as the target (converse/converseAt): a reformulation, not progress.
Reviewer A (round 1): resolved — Same as A2: the equivalence with the target is in the title and the first limitation.
Reviewer B (round 1): resolved — Same as A2: the equivalence and the 'as hard as the conclusion' wording are now in the title and the Statement docstring.
Reviewer C (round 1): resolved — Same as A2: equivalence stated up front in the title.

### Issue B3 (reviewer B, severity major)
Location: PR.md title ('the step is only needed at constant (1/polylog) q') and 'Remark on P0150 §4' / 'Why it matters' ('only constant q = 1/polylog is needed')
Problem: No declaration proves the target from a step assumed only at constant q. The hypothesis of Pool.P0161.main is DZStep c k, which quantifies over ALL q ∈ [n/T, 1/(c·Lg^k)]. The recursion uses only q = 1/(32Λ²) with Λ = max c 1·Lg(n,T)^k (outer T), but the statement does not say so. A step at large q need not imply a step at intermediate q, so the weaker hypothesis is a genuinely different statement. Fix: add a theorem with hypothesis DZStepAt (the step only at q = 1/(32·(max c 1·Lg n T^k)²), applied at horizons H ≤ T), which the existing proof should give almost verbatim. Or reword the title and text as 'the proof uses the step only at q = 1/(32Λ²)'.
Author (round 1): [fixed] Same fix as A3/C3. The suggested theorem is added: DZStepAt asks for the step only at q = 1/(32·(max c 1·Lg^k)²) at the step's horizon, and mainAt : DZStepAt c k → MinimaxPolylogAchievable is proved (the induction now uses Λ_H, so inner steps are DZStepAt at their own horizon H). Negative control not_dzstepAt_zero and positive control stepAt_guard_satisfiable added.
Reviewer A (round 1): resolved — Same as A3: DZStepAt and mainAt implement exactly the suggested weaker hypothesis. not_dzstepAt_zero (negative control) and stepAt_guard_satisfiable (the guard can hold) show it is non-vacuous.
Reviewer B (round 1): resolved — The theorem I asked for exists: mainAt from DZStepAt (only q = 1/(32Λ²)), with dzstepAt_of_dzstep, converseAt and the negative control not_dzstepAt_zero. I checked the definition: the base horizon is ⌈4·qOf·T⌉ and the conclusion uses the same qOf, so it is consistent with the recursion.
Reviewer C (round 1): resolved — DZStepAt and mainAt added exactly as requested; converseAt and the not_dzstepAt_zero / stepAt_guard_satisfiable controls show the weaker hypothesis is neither vacuous nor trivially false.

### Issue B4 (reviewer B, severity minor)
Location: PR.md title ('reduces to a ONE-level Design-Z step') and CLAIM line ('If one Design-Z level ... exists'); Defs.lean docstring 'Design-Z step interface'
Problem: DZStep is a generic one-level boosting interface. Nothing proves or checks that a Design-Z level has this form (the limitations admit it is only CLAIMED). Naming the hypothesis after Design Z in the title and the CLAIM line overstates the link. The title/CLAIM should say 'a one-level boosting step (the form CLAIMED for Design Z with P0150)'.
Author (round 1): [fixed] The title and CLAIM line no longer mention Design Z: 'a ONE-level boosting step at a single rate q = 1/(32Λ²)'. The CLAIMED link to Design Z (via P0150) appears only in the limitations, labelled as CLAIMED and unproved.
Reviewer A (round 1): resolved — The title and CLAIM line (gate report: 'conditional on DZStepAt c k (equivalent to the target)') no longer name Design Z.
Reviewer B (round 1): resolved — The new title no longer mentions Design Z, and the CLAIM line is about mainAt with 'conditional on DZStepAt c k (equivalent to the target)'. The link to Design Z is only a labelled CLAIM in the docstring/limitations.
Reviewer C (round 1): resolved — The title and CLAIM line now say 'one-level boosting step' and no longer name Design Z.

### Issue C1 (reviewer C, severity minor)
Location: Statement.lean / Pool.P0161.DZStep (and converse)
Problem: DZStep is proved equivalent to MinimaxPolylogAchievable (converse: take the resolving machine and ignore the base). So main does not reduce the open problem to a weaker statement in truth value; the hypothesis encodes the target up to reformulation. This is acceptable for a conditional only if the description says so in its first lines and does not present DZStep as a strictly easier condition (to check against the description in step 2).
Author (round 1): [fixed] Same fix as A2/B2. The first lines of PR.md say the hypothesis is equivalent to the target and is not presented as an easier condition.
Reviewer A (round 1): resolved — Same as A2/B2.
Reviewer B (round 1): resolved — Same as A2/B2: the first line (title) states the equivalence and the absence of progress.
Reviewer C (round 1): resolved — The equivalence (converse/converseAt) is now in the title and first limitation.

### Issue C2 (reviewer C, severity minor)
Location: Defs.lean / Pool.P0161.DZStep
Problem: DZStep requires the step for every q with n/T <= q <= 1/(c Lg^k), but exists_machine uses it only at q = 1/(32 Lam^2) (constant, 1/polylog). A user who discharges DZStep with a Design-Z step that works only for q >= 1/polylog cannot apply main as stated. A weaker hypothesis (q in a 1/polylog window, or the single value used) would make the conditional strictly more useful; any description claim that 'the step is only needed at constant q' must not be read as what DZStep states.
Author (round 1): [fixed] Done. DZStepAt is exactly the single value used (q = 1/(32Λ²)), mainAt is proved from it, and DZStep → DZStepAt.
Reviewer A (round 1): resolved — Same as A1: DZStepAt is the single value used, and mainAt is proved from it.
Reviewer B (round 1): resolved — DZStepAt is the single value used; mainAt is proved from it; DZStep → DZStepAt.
Reviewer C (round 1): resolved — DZStepAt is exactly the single q used in the recursion; exists_machine now takes DZStepAt and uses Lam at each horizon H (Lam_mono), so each inner step is DZStepAt at its own horizon.

### Issue C3 (reviewer C, severity major)
Location: PR.md title ('the step is only needed at constant (1/polylog) q') and 'Why it matters' ('prove DZStep ... only constant q = 1/polylog is needed'); Defs.lean / Pool.P0161.DZStep
Problem: The title states a property no declaration proves. DZStep, the hypothesis of main, requires the step for every q in [n/T, 1/(c·Lg^k)], including q close to n/T. The proof uses it only at q = 1/(32Λ²), Λ = max(c,1)·Lg(n,T)^k, but the theorem does not say so. So a Design-Z formalisation that proves the step only for q ≥ 1/polylog (which is what the description recommends) cannot apply Pool.P0161.main. Fix: either weaken DZStep's q-range to the window actually used (e.g. q = 1/(32·(max c 1·Lg n T^k)^2), or any q ≥ that value up to 1/(c·Lg^k)) and re-prove main, which is a small change since exists_machine only uses that q, or drop/qualify the title clause and the 'Why it matters' sentence ('the recursion only invokes the step at q = 1/polylog; DZStep as stated asks for more').
Author (round 1): [fixed] The title claim is now backed by a declaration: mainAt has hypothesis DZStepAt, which requires the step only at q = qOf c k n T = 1/(32Λ²). The 'Why it matters' sentence now reads 'the proof uses the step only at the single rate q = 1/(32Λ²), and DZStepAt asks for nothing more'.
Reviewer A (round 1): resolved — Same as A3: the title's claim is now the statement of mainAt.
Reviewer B (round 1): resolved — Same as A3/B3: the title clause 'at a single rate q = 1/(32Λ²)' is exactly the hypothesis of the kernel-checked mainAt.
Reviewer C (round 1): resolved — The title's constant-q clause is now backed by mainAt with hypothesis DZStepAt. I checked the definition in Defs.lean (qOf, DZStepAt), mainAt and converseAt in Statement.lean, and the negative control not_dzstepAt_zero.


## Panel 1 (first): final votes
- Reviewer A: accept — The revision fixes the only major defect (A3/B3/C3) in the Lean itself. DZStepAt asks for the boosting step only at q = 1/(32Λ²), Λ taken at the step's horizon, and the kernel-checked mainAt derives P0001's official MinimaxPolylogAchievable from it. converseAt and converse state the equivalence with the target, and the title and CLAIM line say so ('an interface, not progress on the problem'). The controls not_dzstepAt_zero and stepAt_guard_satisfiable show the hypothesis is neither vacuous nor trivially false. No defect remains.
- Reviewer B: accept — The current revision proves mainAt : DZStepAt c k → MinimaxPolylogAchievable, which assumes the step only at q = 1/(32Λ²); converseAt and converse show the hypotheses are equivalent to the target. The title, CLAIM line and docstrings say plainly that this is a reformulation and interface, not progress, and no longer link the hypothesis to Design Z except as a labelled CLAIM. All issues were fixed by revision, and no evidence of a defect stands.
- Reviewer C: accept — The Lean is correct and means what the revised title says. mainAt derives MinimaxPolylogAchievable from DZStepAt, a one-level step required only at q = 1/(32·Lam²); dzstepAt_of_dzstep and converseAt make the equivalence with the target explicit; the negative control not_dzstepAt_zero shows the hypothesis is not vacuously met. The title states up front that this is an equivalent reformulation and an interface, not progress, and no longer names Design Z. All issues were fixed in the Lean or the text, and no evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands