# P0202: lemma — C2 (BASE term) for P0194's per-thread process on dzRun: with a law of round kinds (ParD.IsLaw) and a homogeneous BASE (CoinHom), Σ_{t<T} E[bPol_t − ℓ_t(i)] ≤ regret(Sub(toMachine AB, wB)) ≤ (1/wB)(ρ + T(1+wB)^T/2^(H+1)); via a GENERIC bridge (any i.i.d. round-coin model where a coin algorithm updates only on flagged rounds, flag independent of its coins ⇒ its policy loss is P0055's Sub's expected loss)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: C2 (BASE term) for P0194's per-thread process on dzRun: with a law of round kinds (ParD.IsLaw) and a homogeneous BASE (CoinHom), Σ_{t<T} E[bPol_t − ℓ_t(i)] ≤ regret(Sub(toMachine AB, wB)) ≤ (1/wB)(ρ + T(1+wB)^T/2^(H+1)); via a GENERIC bridge (any i.i.d. round-coin model where a coin algorithm updates only on flagged rounds, flag independent of its coins ⇒ its policy loss is P0055's Sub's expected loss)
tags: upper-bound, boosting, coin-model, subsampling
depends: P0194, P0189, P0055, P0067, P0050, P0173, P0129

**Limitations up front.** This covers the BASE term only (P0166's C2), and only for P0194's process (dzRun,
thread-dependent rates). P0189 is the same component for P0181's process and is merged. Its `law` is specific to
P0181's coins and cannot be applied to P0194's weighted round kinds, hence this PR. Hypotheses: P0194's
`ParD.IsLaw` and P0173's `CoinHom P.AB` (both implied by P0194's `ParD.Intended`; its other parts `cB·wB = 1`
and `OneSlot` are not needed), `0 < N`, `0 < wB`, and a prefix-regret bound `ρ` for
`P.AB.toMachine` on horizons `m ≤ min(T, H)`. The bound is P0067's, with its tail `T(1+wB)^T/2^(H+1)`. Any other
bound on `Sub`'s regret (e.g. P0055's `regret_Sub_le_sqrt`) can be used through
`sum_expect_bPol_sub_le_regret`. There is no concentration here, only exact law identities plus P0067.

## Generic bridge (`Pool.P0202.SubBridge`; not specific to any process)

Round coins `w : Ω` carry real weights `w0`, and `pw w0 ω = Π_j w0(ω_j)`. A P0050 coin algorithm `A` is updated,
with rules at round 0, only on flagged rounds. It uses the round's action and update coins and the loss of the arm
it pulls (`Pool.P0202.baseRun`). `Pool.P0202.ProdLaw`: flag, action coin and update coin are independent with laws
`γ`-coin, `A.μ`, `A.ν`.
- `Pool.P0202.expect_Sub_eq`: the state law of `Sub (A.toMachine) γ` at round `t` is the weighted law of
  `(baseRun t ω, y)` with a fresh `y ∼ A.μ` (Sub's stored action coin is independent of the core state).
- `Pool.P0202.expLoss_Sub_eq_coins`: `(Sub A.toMachine γ).expLoss ℓ t` is the weighted average of BASE's policy loss
  `pol A ℓ t s = Σ_y μ(y)·ℓ_t(act 0 s y)` at `baseRun t ω`.
- `Pool.P0202.sum_pol_eq_cumLoss`, `Pool.P0202.sum_pol_sub_le_regret`, `Pool.P0202.sum_pol_sub_le_fixed`: the horizon
  form, the bound `≤ regret (Sub …) ℓ T` against any fixed arm, and P0067's bound for P0173-`CoinHom` BASEs.
- Helpers: `Pool.P0202.sum_pw_prefix` (coins after a prefix integrate out), `Pool.P0202.sum_pw_one`,
  `Pool.P0202.ProdLaw.sum_one`, `Pool.P0202.stepExp_Sub`.

It applies to every process in which BASE is driven this way. P0181's and P0194's processes both are, and so is any
later variant.

## Instance for P0194 (`Pool.P0202.Proc194`)
- `Pool.P0202.prodLaw_wR`: when the round kinds form a law (`ParD.IsLaw`) and `0 < N`, P0194's round-coin weight `wR`
  satisfies `ProdLaw` with flag `isB` (BASE round) and `γ = wB`. `Pool.P0202.wB_le_one` gives `wB ≤ 1`.
- `Pool.P0202.sB_eq_baseRun`, `Pool.P0202.bPol_eq_pol`: P0194's `sB` / `bPol` on any `ω : ℕ → RC P` agreeing with a
  prefix `ω'` below `t` are `baseRun` / `pol` on `ω'`. Any extension rule works, e.g. the default-coin extension
  of P0187/P0188.
- `Pool.P0202.expect_bPol_eq_expLoss`: `Σ_{ω'} pw w0 ω' · bPol P ℓ (E ω') t = (Sub P.AB.toMachine wB).expLoss ℓ t`
  for any weight `w0 = wR`.
- `Pool.P0202.sum_expect_bPol_sub_le_regret`: `Σ_{t<T} E_{<t}[bPol_t − ℓ_t(i)] ≤ regret (Sub P.AB.toMachine wB) ℓ T`.
- `Pool.P0202.sum_expect_bPol_sub_le_fixed`: in P0129's `expect ν` notation (any PMF `ν` with real weights `wR`),
  under `ParD.IsLaw`, `CoinHom P.AB` and `0 < wB`, the same sum is `≤ (1/wB)(ρ + T(1+wB)^T/2^(H+1))`.
  `Pool.P0202.exists_nu`: such a `ν` exists under `IsLaw` and `0 < N`.
- `Pool.P0202.horizon_bPol_sub_le_regret` (**horizon form**, for one-horizon summed identities such as
  P0187/P0188's): averaging every round over ONE coin vector `ω : Fin T → RC P` (any extension rule `E` agreeing with
  `ω` below `T`), `Σ_ω pw w0 ω · Σ_{u<T}(bPol_u − ℓ_u(i)) ≤ regret (Sub P.AB.toMachine wB) ℓ T` (the prefix
  marginalization is done inside, via `sum_pw_prefix`). Combine with P0067/P0055 for explicit bounds.

In a C9 assembly for P0194's process, C1 gives the BASE-round part `wB·Σ_t E[bPol_t − ℓ_t(i)]`. This PR bounds
**only that part**, by `ρ + tail` (with q_B = wB, P0166's `(RB + T·tail)/q_B` row multiplied by `q_B`). The other
places where BASE is played, empty or retired slots (`Σ_slots x_j·(…)`, with pool-dependent indicators), are NOT
covered by any declaration here.

## Tests (`Pool.P0202.Tests`, on P0194's test instance: `wB = wE = 1/4`, one slot of rate `1/2`)
- `prodLaw_test`: `ProdLaw` holds with `γ = 1/4` (satisfiability).
- `bound_instance` and `nu_exists`: every hypothesis of `sum_expect_bPol_sub_le_fixed` holds, with the constant BASE
  and `ρ = H` (P0001's `regret_le`). The coin law `ν` exists.
- `expLoss_cst`: with the constant BASE, `Sub`'s expected loss at round `t` is `ℓ_t(1)`. This is degenerate.
- `expLoss_switch` (**non-degenerate**): `sw` is a two-state BASE that starts on arm 0 and switches to arm 1 for good
  once it is updated after observing loss 1. On the instance `parS` (P0194's weights with BASE `sw`), the bridge
  gives `(Sub sw.toMachine (1/4)).expLoss ℓ 1 = 1/4·ℓ_1(if ℓ_0(0) then 1 else 0) + 3/4·ℓ_1(0)`. This is the
  hand-computed value: the flag-gated update of round 0 happens with probability `wB = 1/4`. It exercises
  `baseRun`'s update branch and the flag law of `prodLaw_wR`.
- `not_prodLaw` (negative control): with P0194's non-law weights (`wB = 2`), `ProdLaw` fails for every `γ` (the
  weights sum to 11/4), so `IsLaw` cannot be dropped.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Pool/P0202/Tests.lean (prodLaw_test, bound_instance, expLoss_cst)
Problem: All positive controls use P0194's test BASE cst, whose policy ignores its state. The substantive content of the bridge (baseRun's update branch, the coupling of the stored action coin in Sub with the round's fresh action coin, expect_Sub_eq's induction) is not exercised by any concrete instance. A test with a two-state BASE whose action depends on its state (e.g. a BASE that switches arms after its first update), checking expLoss_Sub_eq_coins or expect_bPol_eq_expLoss at t = 1 or 2 against a hand computation, would show the bridge is not degenerate. Test coverage only; the Lean is kernel-checked.
Author (round 1): [fixed] Added a non-degenerate positive control (Tests.lean): sw is a two-state BASE that starts on arm 0 and switches to arm 1 for good once it is updated after observing loss 1. On parS (P0194's weights with BASE sw), expLoss_switch derives through the bridge (expLoss_Sub_eq_coins + prodLaw_wR) (Sub sw.toMachine (1/4)).expLoss ℓ 1 = 1/4·ℓ_1(if ℓ_0(0) then 1 else 0) + 3/4·ℓ_1(0). That is the hand value: round 0's update is flag-gated with probability wB = 1/4. It exercises baseRun's update branch and the flag law.
Reviewer A (round 1): resolved — Tests.lean now has sw: a Bool state, act = if s then 1 else 0, upd = s || b. On parS, expLoss_switch derives Sub's expected loss at t = 1 through the bridge as 1/4·ℓ_1(if ℓ_0(0) then 1 else 0) + 3/4·ℓ_1(0). I checked by hand that this is the correct value: round 0 updates with probability wB = 1/4 after observing ℓ_0(0). It exercises baseRun's update branch and the flag law.
Reviewer B (round 1): resolved — expLoss_switch uses the two-state BASE sw (switches to arm 1 once updated after loss 1) and derives Sub's round-1 expected loss through expLoss_Sub_eq_coins and prodLaw_wR. The result 1/4·ℓ_1(if ℓ_0(0) then 1 else 0) + 3/4·ℓ_1(0) matches my hand computation, and the flag-gated update branch of baseRun is exercised.
Reviewer C (round 1): resolved — Tests.lean now has `sw`, a two-state BASE (state Bool, plays arm 1 iff switched, update s || b). Its state really changes on flagged rounds. expLoss_switch (gate statement) gives Sub's expected loss at round 1 as 1/4·ℓ_1(if ℓ_0(0) then 1 else 0) + 3/4·ℓ_1(0), which matches my hand computation: round 0 is a BASE round with probability wB = 1/4 and BASE then observes ℓ_0(0) on arm 0. This exercises baseRun's update branch and the flag law.

### Issue A2 (reviewer A, severity minor)
Location: Pool/P0202/Proc194.lean / Pool.P0202.sum_expect_bPol_sub_le_fixed
Problem: Assumes the full P.Intended, but only IsLaw (hI.1) and homogeneity of BASE (hI.2.2.2) are used. cB·wB = 1 and OneSlot are irrelevant to the BASE term. Not wrong, but the stated hypotheses are stronger than needed. Either weaken them to IsLaw ∧ CoinHom P.AB or say in the docstring/description that the other two parts are unused.
Author (round 1): [fixed] sum_expect_bPol_sub_le_fixed now assumes only P.IsLaw and Pool.P0173.CoinHom P.AB (plus 0 < N, 0 < wB). The docstring and PR.md say that ParD.Intended implies both and that cB·wB = 1 and OneSlot are not needed.
Reviewer A (round 1): resolved — The gate report shows sum_expect_bPol_sub_le_fixed now assumes P.IsLaw and Pool.P0173.CoinHom P.AB (plus 0 < N, 0 < wB) instead of ParD.Intended.
Reviewer B (round 1): resolved — sum_expect_bPol_sub_le_fixed now assumes only IsLaw and CoinHom P.AB (plus 0 < N, 0 < wB), as the gate report shows.
Reviewer C (round 1): resolved — The gate statement of sum_expect_bPol_sub_le_fixed now assumes P.IsLaw and Pool.P0173.CoinHom P.AB (plus 0 < N, 0 < wB) instead of ParD.Intended.

### Issue A3 (reviewer A, severity minor)
Location: Pool/P0202/Tests.lean / bound_instance
Problem: The instance quantifies over a PMF ν with (ν rc).toReal = wR par rc but does not exhibit one, so as written it does not show the hypothesis hν is satisfiable. Such a ν exists, since wR is a nonnegative law under IsLaw. Constructing it (e.g. via PMF.ofFintype) would make the satisfiability test complete.
Author (round 1): [fixed] Added Pool.P0202.exists_nu (∃ ν : PMF (RC P), ∀ rc, (ν rc).toReal = wR P rc, under IsLaw and 0 < N, built with PMF.ofFintype from P0194's wR_nonneg/sum_wR). The test nu_exists instantiates it on the test instance, so hν is satisfiable.
Reviewer A (round 1): resolved — Pool.P0202.exists_nu (∃ ν with toReal = wR under IsLaw, 0 < N) and the test nu_exists are in the gate report. So hν is satisfiable.
Reviewer B (round 1): resolved — exists_nu builds the PMF with toReal = wR under IsLaw and 0 < N, and the test nu_exists instantiates it, so hν is satisfiable.
Reviewer C (round 1): resolved — exists_nu (∃ ν : PMF (RC P) with toReal = wR P under IsLaw, 0 < N) is in the gate report, and nu_exists instantiates it on the test instance, so hν is satisfiable.

### Issue A4 (reviewer A, severity minor)
Location: PR.md, paragraph 'In a C9 assembly for P0194's process ...'
Problem: 'This bounds it by ρ + tail' follows a sentence whose 'BASE part' includes the empty/retired-slot contributions Σ_slots x_j·(…). The Lean (sum_expect_bPol_sub_le_fixed) bounds only Σ_t E[bPol_t − ℓ_t(i)], the wB-weighted BASE-round part. The slot plays of BASE on empty or retired slots have pool-dependent indicators and are not covered by any declaration here. Restrict the sentence to the wB·Σ E[bPol − ℓ] term, or mark the slot part as not covered.
Author (round 1): [fixed] Reworded: this PR bounds only the BASE-round part wB·Σ_t E[bPol_t − ℓ_t(i)]. BASE plays on empty or retired slots (Σ_slots x_j·(…), with pool-dependent indicators) are stated as NOT covered.
Reviewer A (round 1): resolved — The author reports rewording to restrict the bound to the wB-weighted BASE-round part, with the slot-side BASE plays stated as not covered. That matches the Lean. The revised PR.md is not in my workspace, so I rely on the stated change.
Reviewer B (round 1): resolved — The description now restricts the bound to the wB-weighted BASE-round part and says the slot-side BASE plays are not covered.
Reviewer C (round 1): resolved — Per the author's account, PR.md now restricts the claim to the BASE-round part wB·Σ_t E[bPol_t − ℓ_t(i)] and states that BASE plays on empty or retired slots are not covered. This matches the Lean (no declaration covers the slot-side terms). PR.md is not copied into my workspace, so I rely on the stated wording.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean (expLoss_cst, bound_instance, prodLaw_test)
Problem: Every instance uses the constant BASE `cst` (policy independent of state). With it, expect_bPol_eq_expLoss / expLoss_Sub_eq_coins hold for a trivial reason: both sides are ℓ_t(1). No test shows the bridge on a BASE whose state changes on flagged rounds, e.g. a two-state BASE that switches arm after observing loss 1, with the value of Sub's expLoss at t = 1 or 2 computed both ways. Not a defect of the general theorems, which are proved for all A; only the tests are weak as positive controls.
Author (round 1): [fixed] See A1: expLoss_switch with the two-state switching BASE sw, a value computed both by hand and through the bridge at t = 1.
Reviewer A (round 1): resolved — Same fix as A1: expLoss_switch with the state-dependent BASE sw, value checked by hand.
Reviewer B (round 1): resolved — Fixed by expLoss_switch (see A1). sw's coin laws are point masses, so the coin coupling is exercised less than the flag gating, but the state-dependent update path, the substantive part, is now tested.
Reviewer C (round 1): resolved — Same as A1: expLoss_switch is a non-degenerate instance with a state-dependent BASE, and its value agrees with a hand computation.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / expLoss_cst, bound_instance (all instances)
Problem: Every test instance uses P0194's constant BASE `cst`, whose policy does not depend on its state. So expLoss_cst holds for a trivial reason, and nothing exercises the bridge's actual content: flag-gated updates of a state-dependent BASE having the law of P0055's γ-coin subsampling. The general theorems are kernel-checked for all coin algorithms, so this is test coverage only. A small instance with a two-state BASE (e.g. switch arms after an update) and a check of expect_bPol_eq_expLoss at t = 1 (value wB·(…) + (1−wB)·(…)) would show it non-trivially.
Author (round 1): [fixed] See A1: expLoss_switch at t = 1 equals wB·ℓ_1(if ℓ_0(0) then 1 else 0) + (1−wB)·ℓ_1(0) with wB = 1/4.
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Same fix as A1: expLoss_switch.
Reviewer C (round 1): resolved — Same as A1: expLoss_switch checks expect_bPol_eq_expLoss's content at t = 1 with a switching BASE.

### Issue C2 (reviewer C, severity minor)
Location: Proc194.lean / sum_expect_bPol_sub_le_regret, sum_expect_bPol_sub_le_fixed
Problem: The C2 bound is stated in per-round marginal form: round t is averaged over its own prefix Fin t → RC. P0187/P0188's summed C1 identity averages all rounds over one horizon-T coin vector. Plugging C2 into it requires the prefix marginalization (generic sum_pw_prefix exists here, P0189 has an analogue), but no P0194-specific horizon-form statement is given. This is not a defect; the description should say so, so that C9 users know which step remains.
Author (round 1): [fixed] Added the P0194-specific horizon form Pool.P0202.horizon_bPol_sub_le_regret. It averages every round over ONE coin vector ω : Fin T → RC P (any extension rule E agreeing with ω below T) and gives Σ_ω pw w0 ω · Σ_{u<T}(bPol_u − ℓ_u(i)) ≤ regret (Sub P.AB.toMachine wB) ℓ T. The prefix marginalization is done inside via sum_pw_prefix. PR.md documents it for one-horizon summed identities such as P0187/P0188's.
Reviewer A (round 1): resolved — horizon_bPol_sub_le_regret (in the gate report) averages all rounds over one coin vector ω : Fin T → RC P and bounds the sum by regret(Sub P.AB.toMachine wB). This is the horizon form needed to plug into P0187/P0188's one-horizon identity.
Reviewer B (round 1): resolved — horizon_bPol_sub_le_regret states the one-horizon form (all rounds averaged over a single ω : Fin T → RC P, any extension rule). The proof does the prefix marginalization via sum_pol_sub_le_regret / sum_pw_prefix.
Reviewer C (round 1): resolved — horizon_bPol_sub_le_regret (gate report) averages every round over one coin vector ω : Fin T → RC P (any extension E agreeing below T) and bounds Σ_ω pw·Σ_{u<T}(bPol_u − ℓ_u(i)) by regret(Sub P.AB.toMachine wB) ℓ T. That is the horizon form needed to plug into one-horizon summed C1 identities.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean (all instances)
Problem: Carried over from step 1: every test uses the constant BASE `cst`, so no test exercises a BASE whose state changes on flagged rounds, which is the content of the bridge. The description discloses that expLoss_cst is degenerate. A two-state BASE check of expect_bPol_eq_expLoss at t = 1 would make the test informative. Test coverage only.
Author (round 1): [fixed] See A1 (expLoss_switch).
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Same fix as A1: expLoss_switch.
Reviewer C (round 1): resolved — Same as A1.

### Issue C4 (reviewer C, severity minor)
Location: Proc194.lean / sum_expect_bPol_sub_le_fixed; PR.md title
Problem: The final bound assumes ParD.Intended, which adds OneSlot and cB·wB = 1 to IsLaw and CoinHom. The proof does not use either. The title states the hypotheses as 'a law of round kinds and a homogeneous BASE'. Either weaken the hypothesis to IsLaw ∧ CoinHom or say in the title or limitations that Intended (with OneSlot and cB = 1/wB) is assumed.
Author (round 1): [fixed] See A2. The hypotheses are now IsLaw ∧ CoinHom, and the title names them (ParD.IsLaw, CoinHom).
Reviewer A (round 1): resolved — Same fix as A2. The hypotheses are now IsLaw ∧ CoinHom, matching the title's wording.
Reviewer B (round 1): resolved — Same fix as A2: the hypotheses are IsLaw ∧ CoinHom, and the title names them.
Reviewer C (round 1): resolved — Same as A2: the hypotheses are now IsLaw ∧ CoinHom, and the title names them.

### Issue C5 (reviewer C, severity minor)
Location: PR.md, 'In a C9 assembly…' paragraph
Problem: 'This bounds it by ρ + tail' after naming the BASE part as wB·Σ_t E[bPol_t − ℓ_t(i)] plus the empty/retired-slot terms. The Lean bounds only the first summand (times wB). The slot-side BASE contributions are not bounded here. Wording should say 'bounds the wB-weighted part'.
Author (round 1): [fixed] See A4: the paragraph now says only the wB-weighted BASE-round part is bounded, and the slot-side BASE contributions are not.
Reviewer A (round 1): resolved — Same fix as A4.
Reviewer B (round 1): resolved — Same fix as A4: the wording was restricted.
Reviewer C (round 1): resolved — Same as A4.

### Issue C6 (reviewer C, severity minor)
Location: Proc194.lean / sum_expect_bPol_sub_le_regret (per-round marginal form)
Problem: Carried over from step 1: the bound averages round t over its own prefix (Σ_t E_{<t}[…], as the description's notation indicates). Plugging it into a one-horizon summed C1 identity for P0194 needs prefix marginalization (generic sum_pw_prefix). No P0194-specific horizon-form corollary is given, and the description does not flag this remaining step.
Author (round 1): [fixed] See C2: horizon_bPol_sub_le_regret is the horizon-form corollary.
Reviewer A (round 1): resolved — Same fix as C2: horizon_bPol_sub_le_regret.
Reviewer B (round 1): resolved — Same fix as C2: horizon_bPol_sub_le_regret.
Reviewer C (round 1): resolved — Same as C2: horizon_bPol_sub_le_regret.


## Panel 1 (first): final votes
- Reviewer A: accept — The generic bridge is correct: a coin algorithm updated on independent Bernoulli(γ)-flagged rounds has, round by round, the policy-loss law of P0055's Sub. The P0194 instance (prodLaw_wR, sB_eq_baseRun, bPol_eq_pol) matches P0194's definitions, and the bounds (per-round, horizon form, P0067 bound) have the right direction against every fixed arm. All issues were minor and are fixed in the current revision: a state-dependent BASE test whose value I checked by hand, hypotheses weakened to IsLaw ∧ CoinHom, exists_nu, the horizon-form corollary, and restricted wording about the slot-side BASE plays. No evidence of a defect was raised.
- Reviewer B: accept — The generic bridge is correct and non-vacuous: a coin algorithm updated only on flagged i.i.d. round coins, with the flag independent of its coins, has the expected loss of P0055's Sub. The P0194 instance holds under IsLaw, and P0067 gives the C2 bound under IsLaw ∧ CoinHom. The revision adds a state-dependent positive control (expLoss_switch, checked by hand), a constructed ν (exists_nu) and the horizon form (horizon_bPol_sub_le_regret), and narrows the description. All issues are resolved and no defect remains.
- Reviewer C: accept — The generic bridge (a coin algorithm updated only on flagged rounds under a product law ⇒ P0055's Sub) and its P0194 instance are correct and match the description. The revision fixed every issue: a non-degenerate switching-BASE test checked against a hand computation, hypotheses weakened to IsLaw ∧ CoinHom, an existence lemma for ν, a horizon-form corollary, and restricted C9 wording. No evidence of a defect exists.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands