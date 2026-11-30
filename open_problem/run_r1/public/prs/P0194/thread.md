# P0194: definition — The round-level process of P0166's one-level step on P0176's PER-THREAD process dzRun (units = rounds, so P0150's thread-dependent probe rates are expressible, unlike P0181): round kinds BASE / exploitation / slot k of thread j with weights wB, wE, x_j; BASE and its estimate B̂; the pool = dzRun (B = 1, fake increment Bm = 1) with rule (b″) gated to multiples of B_min reading B̂; abstract ALG; the plays; causality and the per-round identity C1 for the weighted round loss condLoss = wB·bPol + wE·aPol + Σ_s x_{thread s}·slotVal_s (condLoss = E[loss_u | past] only when the round weights form a law, ParD.IsLaw; then condLoss ∈ [0,1])

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: definition
title: The round-level process of P0166's one-level step on P0176's PER-THREAD process dzRun (units = rounds, so P0150's thread-dependent probe rates are expressible, unlike P0181): round kinds BASE / exploitation / slot k of thread j with weights wB, wE, x_j; BASE and its estimate B̂; the pool = dzRun (B = 1, fake increment Bm = 1) with rule (b″) gated to multiples of B_min reading B̂; abstract ALG; the plays; causality and the per-round identity C1 for the weighted round loss condLoss = wB·bPol + wE·aPol + Σ_s x_{thread s}·slotVal_s (condLoss = E[loss_u | past] only when the round weights form a law, ParD.IsLaw; then condLoss ∈ [0,1])
tags: definition, process, threads, upper-bound
depends: P0176, P0181, P0156, P0065, P0050, P0092, P0173

**Why.** P0181 (merged) defines the round-level process on P0156's `zRun`. Its layout `occ` has no unit argument, so a
member's observation rate cannot depend on its current thread, and P0181's PR.md says P0150's thread-dependent rates
are not expressible. They are needed: with one rate `x` for all threads, a junk member of a fine thread is probed at
rate `x` for its whole life, and summing over threads gives a probing cost of order `D·x·T` (P0150 §1).
P0176 (merged) defines the per-thread process `dzRun` (slot `k` of thread `j` observed with weight `x_j`), and the recent
analyses are for it (P0185 bad count, P0191 concentration, P0176 in-law step). This PR is P0181 for `dzRun`. BASE,
ALG and the plays are added, so that C1 and the machine (P0166's C10) have a concrete process.

**Limitations first.**
- **Units are rounds** (`dzRun` with `B = 1`). The fake increment of a retired copy is `Bm = 1`. This satisfies P0176's
  domination note `Bm ≥ B`, but nothing here uses it. The copy losses are `ℓr u x = ℓ_u(arm x)` (fixed, oblivious).
  (b″) is checked only at multiples of `Bmin` (gate `Bmin ∣ u + 1`), as in P0181.
- **Weights and intended parameters are NOT fields of `ParD`.** `wB`, `wE`, `x_j` are free reals; `condLoss` is the
  expected loss of round `u` given the past only under `Pool.P0194.ParD.IsLaw` (`wB, wE, x_j ≥ 0`,
  `wB + wE + Σ_j sl_j·x_j = 1`); for other weights it is just a weighted sum (reviewers' evidence: `wB = 2` gives
  `condLoss = 2`). C1 holds for all weights. Likewise the slot data `ℓ/x_j` are unbiased loss estimates only when each
  member holds at most one slot of its thread (`ParD.OneSlot`; with `m` slots their mean is `m·L`), `B̂` is unbiased
  for BASE's policy loss only for `cB = 1/wB`, and BASE is run with its round-0 rules, which is its own behaviour only
  if it is homogeneous (P0173's `CoinHom`). `Pool.P0194.ParD.Intended` bundles these four conditions; downstream
  steps must assume it.
- **Retirement rule.** `rhD` reads BASE's estimate `Bh`, which depends on the round coins (BASE rounds and BASE's
  coins). P0176/P0185's lemmas are stated for a FIXED rule. Using them here needs a conditioning step, as for
  P0181/P0170. Not done here.
- No regret bound, no machine, no coin law over prefixes, no ALG instance, no link `bPol` ↔ P0055 (P0189 does C2 for
  P0181's process; its analogue here is not done).

**Definitions (`Pool/P0194/Proc.lean`).**
- `Pool.P0194.ParD n ι`: pool parameters (`E thr0 θ R K D Lv Bt lev`), slots per thread `sl`, slot weight per thread
  `xr`, per-thread layout `lay` (P0176's type), `arm`, round weights `wB` `wE`, B̂'s factor `cB`, `Bmin`, margins `Λ`,
  BASE `AB : Pool.P0050.CoinAlg n` (rules at round `0`; meant to be homogeneous), ALG (`N`, `σA`, `sA0`, `draw`, `updA`). Two Prop fields:
  `lay_mem` (the layout places only members of the given set) and `draw_mem` (ALG draws only from its active set or
  the meta-arm).
- Round kinds `Pool.P0194.Kd P = Option (Pool.P0176.RT D sl)`: `none` = BASE round, `some none` = exploitation round,
  `some (some ⟨j, k⟩)` = slot `k` of thread `j`. Round coins `Pool.P0194.RC P = Kd × Fin N × AB.Y × AB.Z`.
  `isB`, `isE`.
- `sB`, `bAct`, `Bh` (BASE, updated on BASE rounds; `Bh` adds `cB·ℓ_u(bAct u)` on BASE rounds).
- `ℓr`, `zc` (P0176's slot coin of unit `u`: `κ.getD none`, so BASE and exploitation rounds are P0176's `none`),
  `rhD` (rule (b″): `E x ≤ u`, `Bmin ∣ u+1`, `Λ x u ≤ (data since entry) − (Bh since entry)`).
- **`Pool.P0194.pool`** = P0176's `dzRun Lv sl 1 1 xr ℓr rhD E thr0 θ R K Bt lev lay zc ωs φ`; `sp` (start pools),
  `active` (start-pool members not retired), `armOf`, `sA` (ALG, updated on exploitation rounds with its draw and the
  played loss), `algCh`, `occAtS` (the active occupant of slot `s`), **`play`**:
  - BASE round: BASE's action;
  - exploitation round: ALG's draw (`none` = BASE's action);
  - slot round: the active occupant's arm, else BASE's action.

- Well-formedness predicates (not imposed): `Pool.P0194.ParD.IsLaw` (the round weights form a law),
  `Pool.P0194.ParD.OneSlot` (at most one slot per member in each thread layout), `Pool.P0194.ParD.Intended`
  (`IsLaw ∧ cB·wB = 1 ∧ OneSlot ∧ CoinHom AB`).

**Proved.**
- Causality, with `Agree P ω ω' u` (coins agree before `u`): `sB_congr`, `Bh_congr`, `pool_congr` (via P0181's
  `gRun_congr_upd`), `sp_congr`, `active_congr`, `sA_congr`, `occAtS_congr` (state before `u` reads coins `< u`), and
  `bAct_congr`, `armOf_congr`, `algCh_congr`, `play_congr` (round-`u` quantities read coins `≤ u`).
- `Pool.P0194.play_update`: the play at round `u` with the round-`u` coin redrawn, in closed form.
- **`Pool.P0194.condLoss_eq` (C1).** With `wR rc = wK(κ)·(1/N)·μ(yB)·ν(zB)` (`wK` = `wB`, `wE`, `x_j`) and `N > 0`:
  `condLoss = wB·bPol + wE·aPol + Σ_s x_{s.1}·slotVal s`. Here `bPol` is BASE's policy loss, `aPol` is ALG's policy
  loss (average over the draw coin and BASE's action coin), and `slotVal s` is the active occupant's loss of slot `s`,
  or `bPol` if the slot is empty or retired. This is an identity for all weights.
- Under `ParD.IsLaw` (and `N > 0`): `Pool.P0194.wR_nonneg`, **`Pool.P0194.sum_wR`** (the round-coin weights sum to
  `1`, i.e. form a probability law; via `Pool.P0194.sum_wK`), and **`Pool.P0194.condLoss_mem_Icc`**
  (`0 ≤ condLoss ≤ 1`), so `condLoss` is then the expected loss of round `u` given the earlier coins.

**Tests (`Pool/P0194/Tests.lean`).** One copy (arm `0`), one thread with one slot holding it when it is a member,
`x = 1/2`, `wB = wE = 1/4`, `cB = 1/wB = 4`, constant BASE on arm `1`, ALG always choosing the meta-arm, margin `−1`.
- `base_round`, `exploit_meta` (positive controls): BASE and exploitation(meta-arm) rounds play BASE's arm `1`.
- `slot_member` (positive control): a slot round 0 plays the member's arm `0`. Its data after round 0 are the played
  loss divided by `x = 1/2` (P0176's importance weight).
- `retire_fires` (positive control): after a slot round 0, (b″) fires (margin `−1`, no BASE round) and the copy is
  retired at round 1.
- `retired_not_played` (negative control): a slot round 1 then plays BASE's arm `1`, not the retired copy's `0`.
- `slot_unsampled` (negative control): if the copy is not sampled, a slot round plays BASE's arm `1`.
- `par_intended` (positive control): the test instance satisfies `ParD.Intended`; hence `condLoss_test`
  (`condLoss ∈ [0, 1]`). `not_law` (negative control): the same instance with `wB = 2` is not a law.
- `no_retire_offgrid` (negative control for the `Bmin` gate): with `Bmin = 2`, after the same slot round 0 as in
  `retire_fires` the copy is NOT retired at round 1 (`¬ 2 ∣ 1`).

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity major) — WITHDRAWN: by reviewer A: My evidence (condLoss = 2 with wB = 2) remains valid but shows no defect of the revision: the revision names the normalization ParD.IsLaw, proves the law property and condLoss ∈ [0,1] under it, excludes the evidence's instance (Tests.not_law), and says everywhere that condLoss is an expectation only under IsLaw and that C1 holds for arbitrary weights. The evidence now illustrates a stated limitation, not a false claim.
Location: Proc.lean / ParD (wB, wE, xr), wR, condLoss
Problem: The round-kind weights are unconstrained reals. Nothing requires wB, wE, xr j ≥ 0 and wB + wE + Σ_j sl j·xr j = 1, so wR need not be a probability law, and condLoss (docstring: 'Expected loss of round u given the coins before u') can exceed 1. The single-query unbiasedness of the slot data ℓ/x_j and of B̂ also presupposes that x_j and wB are the actual probabilities. Add the law constraint as well-formedness fields of ParD (as P0181's uniform positions did implicitly), or state it as a named predicate and say in the description that condLoss is an expectation, and C1 a loss identity, only under it.
Evidence Evidence/UnnormalizedWeights.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.condLoss_two
import Pool.P0194.Tests

open Pool.P0001 Pool.P0194

namespace Ev

/-- P0194's test instance with BASE weight `2` and all other round weights `0` (allowed by `ParD`). -/
noncomputable abbrev parW : ParD 2 (Fin 1) := { Pool.P0194.Tests.par with wB := 2, wE := 0, xr := fun _ => 0 }

/-- With every loss equal to `1`, the "expected loss of round `u` given the past" `condLoss` equals `2`: the round-coin
weights `wR` of `ParD` need not form a probability law, so `condLoss` is not an expected loss in general. -/
theorem condLoss_two (ωs : Fin 1 → Bool) (φ : ℕ → ℕ → ℕ → Fin parW.K → Fin 1 → Bool) (ω : ℕ → RC parW) (u : ℕ) :
    condLoss parW (fun _ _ => true) ωs φ ω u = 2 := by
  rw [condLoss_eq parW _ ωs φ (by decide) ω u]
  simp [bPol, Pool.P0194.Tests.cst]

end Ev

```
Author (round 1): [fixed] Agreed: ParD does not normalize the weights. As you allowed, I added the named predicate Pool.P0194.ParD.IsLaw (wB, wE, xr j ≥ 0 and wB + wE + Σ_j sl_j·xr_j = 1), plus proofs that under it (and N > 0) wR is a probability law (wR_nonneg, sum_wR via sum_wK) and condLoss ∈ [0,1] (condLoss_mem_Icc). condLoss's docstring now says it is the expected loss given the past only under IsLaw and otherwise just a weighted sum. condLoss_eq's docstring says C1 holds for all weights. The test instance satisfies it (par_intended, condLoss_test), and not_law is a negative control (wB = 2). Your evidence remains true and is quoted in Limitations as the reason.
Reviewer A (round 1): resolved — Pool.P0194.ParD.IsLaw (nonnegativity and wB + wE + Σ_j sl_j·xr_j = 1) is added. Under it, wR_nonneg, sum_wR (with N > 0) and condLoss_mem_Icc give a genuine law with values in [0,1]. The docstrings of wB/wE, condLoss and condLoss_eq say that condLoss is an expectation only under IsLaw. Tests: par_intended (positive) and not_law (negative). My evidence remains true, but it no longer contradicts any claim.
Reviewer B (round 1): resolved — ParD.IsLaw (nonnegativity, wB+wE+Σ sl_j·xr_j = 1) is defined; wR_nonneg, sum_wR and condLoss_mem_Icc prove the law property under it; docstrings qualified; par_intended / not_law tests. Checked in Proc.lean lines 390-432.
Reviewer C (round 1): resolved — ParD.IsLaw (nonnegativity and wB + wE + Σ_j sl_j·xr_j = 1, matching sum_wK's sum over round kinds) is defined. Under it, wR_nonneg, sum_wR (N > 0) and condLoss_mem_Icc make wR a probability law and condLoss a value in [0,1]. Docstrings are qualified. The evidence's instance is excluded by IsLaw (not_law).

### Issue A2 (reviewer A, severity minor)
Location: Proc.lean / ParD.lay (with P0176's dzC)
Problem: A member may occupy several slots of its thread. Its data increment is ℓ/x_j per drawn slot, so its estimate has mean m·L for m slots, i.e. it is unbiased only for layouts with at most one slot per member. State this (or require it) where the data are called estimates.
Author (round 1): [fixed] The docstring of ParD.lay now says a member may hold several slots, that its data then have mean m·L, and that they are unbiased only for one-slot-per-member layouts. New predicate Pool.P0194.ParD.OneSlot (lay j V k = some x ∧ lay j V k' = some x → k = k'), included in ParD.Intended. The test layout satisfies it.
Reviewer A (round 1): resolved — ParD.lay's docstring states the m·L mean, and Pool.P0194.ParD.OneSlot (lay j V k = some x ∧ lay j V k' = some x → k = k') is part of ParD.Intended. The test layout satisfies it (par_intended).
Reviewer B (round 1): resolved — ParD.OneSlot is defined (injective layout values per thread) and included in ParD.Intended; lay's docstring states the m·L mean.
Reviewer C (round 1): resolved — ParD.OneSlot (lay j V k = some x → lay j V k' = some x → k = k') is defined and included in ParD.Intended; lay's docstring states the m·L mean.

### Issue A3 (reviewer A, severity minor)
Location: Proc.lean / ParD.cB
Problem: cB is free. B̂ is an unbiased estimate of BASE's policy loss only for cB = 1/wB, and this intended value is not documented in the Lean (P0181 documented its analogue).
Author (round 1): [fixed] ParD.cB's docstring now gives the intended value cB = 1/wB (unbiased B̂ only then, and only under IsLaw), and ParD.Intended includes cB·wB = 1. The test instance now uses cB = 4 = 1/wB. The tests' proofs are unchanged, since no BASE round occurs in them.
Reviewer A (round 1): resolved — cB's docstring gives the intended value 1/wB (unbiased only under IsLaw). ParD.Intended includes cB·wB = 1, and the test uses cB = 4 = 1/wB.
Reviewer B (round 1): resolved — cB docstring gives 1/wB; ParD.Intended contains cB·wB = 1; test uses cB = 4, wB = 1/4.
Reviewer C (round 1): resolved — cB's docstring gives 1/wB, ParD.Intended includes cB·wB = 1, and the test uses cB = 4 with wB = 1/4.

### Issue A4 (reviewer A, severity minor) — WITHDRAWN: by reviewer A: Same evidence as A1. The title and condLoss's docstring now carry the IsLaw qualifier, so the evidence no longer contradicts the title or any docstring.
Location: PR.md title; Proc.lean docstring of Pool.P0194.condLoss
Problem: The title (the first line) presents C1 as 'E[loss_u | past] = wB·bPol + wE·aPol + Σ_s x_{thread s}·slotVal_s', and condLoss's docstring says 'Expected loss of round u'. But ParD does not normalize the weights, so condLoss is an expected loss only when wB, wE, x_j ≥ 0 and wB + wE + Σ_j sl_j·x_j = 1. The body's Limitations section says so, but the title and the docstring overclaim. Fix: say 'weighted round loss condLoss (= E[loss_u | past] for normalized weights)' in the title and docstring, or add the normalization as ParD fields (my step-1 major issue; downgraded because the body states it).
Evidence Evidence/UnnormalizedWeights.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.condLoss_two
import Pool.P0194.Tests

open Pool.P0001 Pool.P0194

namespace Ev

/-- P0194's test instance with BASE weight `2` and all other round weights `0` (allowed by `ParD`). -/
noncomputable abbrev parW : ParD 2 (Fin 1) := { Pool.P0194.Tests.par with wB := 2, wE := 0, xr := fun _ => 0 }

/-- With every loss equal to `1`, the "expected loss of round `u` given the past" `condLoss` equals `2`: the round-coin
weights `wR` of `ParD` need not form a probability law, so `condLoss` is not an expected loss in general. -/
theorem condLoss_two (ωs : Fin 1 → Bool) (φ : ℕ → ℕ → ℕ → Fin parW.K → Fin 1 → Bool) (ω : ℕ → RC parW) (u : ℕ) :
    condLoss parW (fun _ _ => true) ωs φ ω u = 2 := by
  rw [condLoss_eq parW _ ωs φ (by decide) ω u]
  simp [bPol, Pool.P0194.Tests.cst]

end Ev

```
Author (round 1): [fixed] The title now reads 'the per-round identity C1 for the weighted round loss condLoss = wB·bPol + … (condLoss = E[loss_u | past] only when the round weights form a law, ParD.IsLaw; then condLoss ∈ [0,1])'. condLoss's docstring is qualified in the same way.
Reviewer A (round 1): resolved — The title (as shown in the current header) now says that C1 is for the weighted round loss condLoss, and that condLoss = E[loss_u | past] only under ParD.IsLaw (then in [0,1]). condLoss's docstring is qualified in the same way (checked in Proc.lean).
Reviewer B (round 1): resolved — Title and condLoss docstring now say condLoss = E[loss|past] only under ParD.IsLaw.
Reviewer C (round 1): resolved — The current title says C1 is for the weighted round loss condLoss, an expectation only under ParD.IsLaw; condLoss's docstring is qualified the same way.

### Issue A5 (reviewer A, severity minor)
Location: PR.md Definitions / ParD.lay
Problem: Not stated: a member may hold several slots of its thread, and then its data have mean m·L, so the importance-weighted data (ℓ/x_j, called P0176's importance weight in the tests bullet) are unbiased only for one-slot-per-member layouts.
Author (round 1): [fixed] Same fix as A2. PR.md (Limitations and Definitions) now states the m·L mean for multi-slot members and names ParD.OneSlot.
Reviewer A (round 1): resolved — Same fix as A2. The docstring and the OneSlot predicate record the multiplicity caveat.
Reviewer B (round 1): resolved — Same fix as A2 (OneSlot, documented caveat).
Reviewer C (round 1): resolved — Same fix as A2 (OneSlot plus documented caveat).

### Issue A6 (reviewer A, severity minor)
Location: PR.md Definitions / ParD.cB
Problem: The intended value of cB (B̂ is unbiased for BASE's policy loss only if cB = 1/wB, and only for normalized weights) is not documented. P0181 documented its analogue.
Author (round 1): [fixed] Same fix as A3. PR.md Limitations documents cB = 1/wB, and ParD.Intended carries it.
Reviewer A (round 1): resolved — Same fix as A3.
Reviewer B (round 1): resolved — Same fix as A3.
Reviewer C (round 1): resolved — Same fix as A3.

### Issue B1 (reviewer B, severity minor) — WITHDRAWN: by reviewer B: The evidence (an instance with wB = 2) is still valid, but it shows only that unnormalized weights are possible, which the revision now states explicitly: ParD.IsLaw is the named normalization, the instance violates it (Tests.not_law), and every claim that condLoss is an expectation is qualified by IsLaw. So it no longer exhibits a defect of any statement.
Location: Proc.lean / Pool.P0194.ParD, Pool.P0194.condLoss (docstring 'Expected loss of round u given the coins before u') and condLoss_eq
Problem: ParD puts no constraint on the round-kind weights wB, wE, xr: they need not be nonnegative, and wB + wE + Σ_j sl_j·xr_j need not equal 1. So condLoss is a weighted sum that is the conditional expected loss only when these weights form a probability law, and condLoss_eq holds for arbitrary reals. With wB = 2, condLoss exceeds 1 on an all-ones loss sequence. Suggest a predicate (e.g. ParD.IsLaw: nonnegativity and the sum condition), stated on the tests' par, and the qualification 'when the weights form a law' wherever condLoss is called an expectation.
Evidence Evidence/WeightsNotLaw.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.condLoss_gt_one
import Pool.P0194.Tests

open Pool.P0001 Pool.P0050 Pool.P0194

noncomputable abbrev Ev.par2 : ParD 2 (Fin 1) :=
  { Pool.P0194.Tests.par with wB := 2 }

/-- With `wB = 2` (nothing in `ParD` forbids it) and all losses `1`, `condLoss` is `2 + 1/4 + 1/2 > 1`:
it is not an expected loss unless the round weights form a probability law. -/
theorem Ev.condLoss_gt_one (ω : ℕ → RC Ev.par2) (φ : ℕ → ℕ → ℕ → Fin Ev.par2.K → Fin 1 → Bool) :
    1 < condLoss Ev.par2 (fun _ _ => true) (fun _ => true) φ ω 0 := by
  rw [condLoss_eq Ev.par2 _ _ φ (by norm_num) ω 0]
  have hb : bPol Ev.par2 (fun _ _ => true) ω 0 = 1 := by
    simp [bPol, Pool.P0092.sum_toReal_one]
  have ha : aPol Ev.par2 (fun _ _ => true) (fun _ => true) φ ω 0 = 1 := by
    simp [aPol, Pool.P0092.sum_toReal_one]
  have hs : ∀ s, slotVal Ev.par2 (fun _ _ => true) (fun _ => true) φ ω 0 s = 1 := by
    intro s; unfold slotVal; split
    · simp
    · exact hb
  simp only [hb, ha, hs]
  norm_num

```
Author (round 1): [fixed] Added ParD.IsLaw as suggested, shown to hold for the tests' par (par_intended.1). Every place that calls condLoss an expectation is qualified ('only under ParD.IsLaw'). sum_wR and condLoss_mem_Icc prove that under IsLaw it is a genuine conditional expectation (weights are a law; value in [0,1]).
Reviewer A (round 1): resolved — Same as A1: IsLaw, sum_wR, condLoss_mem_Icc, qualified docstrings, and a test instance satisfying IsLaw.
Reviewer B (round 1): resolved — My issue: IsLaw added with law and [0,1] properties proved; all expectation wording qualified; my evidence no longer contradicts any claim.
Reviewer C (round 1): resolved — Same as A1: IsLaw, sum_wR, condLoss_mem_Icc; the test instance satisfies it (par_intended), not_law is a negative control.

### Issue B2 (reviewer B, severity minor)
Location: Proc.lean / Pool.P0194.ParD (lay, cB)
Problem: The importance-weighted data ℓ/x_j of P0176 and the BASE estimate B̂ (scale cB) are unbiased only if each member holds at most one slot of its thread (lay j V injective on its values) and cB = 1/wB. Neither is required or recorded. Not a Lean defect for a definition, but downstream concentration and unbiasedness steps will need them; a remark in the docstrings would prevent misuse.
Author (round 1): [fixed] The docstrings of lay and cB now state both conditions (one slot per member; cB = 1/wB). They are recorded as the predicates ParD.OneSlot and ParD.Intended for downstream users, and PR.md says downstream steps must assume ParD.Intended.
Reviewer A (round 1): resolved — OneSlot and cB·wB = 1 are named in ParD.Intended, and the docstrings state them.
Reviewer B (round 1): resolved — My issue: OneSlot and cB·wB = 1 recorded as predicates in ParD.Intended with docstrings.
Reviewer C (round 1): resolved — OneSlot and cB·wB = 1 are named in ParD.Intended, with docstrings.

### Issue B3 (reviewer B, severity minor) — WITHDRAWN: by reviewer B: The evidence (an instance with wB = 2) is still valid, but it shows only that unnormalized weights are possible, which the revision now states explicitly: ParD.IsLaw is the named normalization, the instance violates it (Tests.not_law), and every claim that condLoss is an expectation is qualified by IsLaw. So it no longer exhibits a defect of any statement. The title now carries the qualifier.
Location: PR.md title
Problem: The title states C1 as 'E[loss_u | past] = wB·bPol + …'. The Lean identity is for the weighted sum condLoss, which is a conditional expectation only when the round weights are nonnegative and sum to 1 (not assumed, Evidence/WeightsNotLaw.lean). Qualify it in the title, e.g. 'condLoss (= E[loss_u | past] for normalized weights)'.
Evidence Evidence/WeightsNotLaw.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.condLoss_gt_one
import Pool.P0194.Tests

open Pool.P0001 Pool.P0050 Pool.P0194

noncomputable abbrev Ev.par2 : ParD 2 (Fin 1) :=
  { Pool.P0194.Tests.par with wB := 2 }

/-- With `wB = 2` (nothing in `ParD` forbids it) and all losses `1`, `condLoss` is `2 + 1/4 + 1/2 > 1`:
it is not an expected loss unless the round weights form a probability law. -/
theorem Ev.condLoss_gt_one (ω : ℕ → RC Ev.par2) (φ : ℕ → ℕ → ℕ → Fin Ev.par2.K → Fin 1 → Bool) :
    1 < condLoss Ev.par2 (fun _ _ => true) (fun _ => true) φ ω 0 := by
  rw [condLoss_eq Ev.par2 _ _ φ (by norm_num) ω 0]
  have hb : bPol Ev.par2 (fun _ _ => true) ω 0 = 1 := by
    simp [bPol, Pool.P0092.sum_toReal_one]
  have ha : aPol Ev.par2 (fun _ _ => true) (fun _ => true) φ ω 0 = 1 := by
    simp [aPol, Pool.P0092.sum_toReal_one]
  have hs : ∀ s, slotVal Ev.par2 (fun _ _ => true) (fun _ => true) φ ω 0 s = 1 := by
    intro s; unfold slotVal; split
    · simp
    · exact hb
  simp only [hb, ha, hs]
  norm_num

```
Author (round 1): [fixed] Title qualified as in A4: condLoss = E[loss_u | past] only for normalized weights (ParD.IsLaw).
Reviewer A (round 1): resolved — The title is qualified (see A4).
Reviewer B (round 1): resolved — My issue: title qualified (condLoss is an expectation only under ParD.IsLaw).
Reviewer C (round 1): resolved — Title qualified (see A4).

### Issue C1 (reviewer C, severity minor)
Location: Proc.lean / Pool.P0194.ParD, Pool.P0194.wR, Pool.P0194.condLoss, Pool.P0194.condLoss_eq
Problem: ParD imposes no constraint on the round-kind weights (wB, wE, xr j ≥ 0 and wB + wE + Σ_j sl j · xr j = 1) nor on cB (= 1/wB for an unbiased B̂). condLoss is called 'the expected loss of round u given the coins before u', but it is that conditional expectation only under these constraints; for other parameters condLoss_eq is a true identity about an arbitrary weighted sum. Downstream users must add the normalization as a hypothesis; the docstrings/description should say so (or ParD should carry it).
Author (round 1): [fixed] ParD.IsLaw (normalization) and the cB = 1/wB condition are now named predicates, bundled in ParD.Intended. The docstrings of wB/wE, cB, condLoss and condLoss_eq say that condLoss is an expectation only under IsLaw and that C1 is an identity for arbitrary weights. sum_wR and condLoss_mem_Icc give the law property under IsLaw.
Reviewer A (round 1): resolved — Same as A1/A3: IsLaw and cB·wB = 1 are bundled in ParD.Intended, and the docstrings are qualified.
Reviewer B (round 1): resolved — IsLaw and cB·wB = 1 named, bundled in Intended; law property proved; docstrings qualified.
Reviewer C (round 1): resolved — IsLaw and cB·wB = 1 are named predicates in ParD.Intended; the law property is proved under IsLaw; the docstrings say C1 holds for all weights and is an expectation only under IsLaw.

### Issue C2 (reviewer C, severity minor)
Location: Proc.lean / Pool.P0194.sB, Pool.P0194.bAct, Pool.P0194.bPol
Problem: BASE is always run with its round-0 rules (P.AB.act 0, P.AB.upd 0). This is the coin algorithm's actual behaviour only when AB is homogeneous (as in P0173's CoinCls); for a time-dependent AB the process runs a different algorithm. The module doc mentions 'rules at round 0' but no hypothesis or docstring on ParD.AB states that AB is meant to be homogeneous.
Author (round 1): [fixed] ParD.AB's docstring now says that BASE is always run with its round-0 rules, which is the coin algorithm's own behaviour only when it is homogeneous (P0173's CoinHom), and that otherwise the process runs a different algorithm. ParD.Intended includes Pool.P0173.CoinHom P.AB, and PR.md states it (BASE 'meant to be homogeneous'). The test BASE satisfies it (par_intended).
Reviewer A (round 1): resolved — ParD.AB's docstring now says that BASE runs its round-0 rules, which is its own behaviour only when it is homogeneous. Pool.P0173.CoinHom P.AB is part of ParD.Intended, and the test BASE satisfies it.
Reviewer B (round 1): resolved — ParD.AB docstring states the homogeneity caveat; Pool.P0173.CoinHom P.AB is in ParD.Intended; test BASE satisfies it (par_intended).
Reviewer C (round 1): resolved — ParD.AB's docstring now says that BASE runs its round-0 rules, which is its own behaviour only if it is homogeneous. Pool.P0173.CoinHom P.AB is part of ParD.Intended, and the test BASE satisfies it (par_intended).

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean
Problem: The Bmin gate of rule (b″) is only exercised with Bmin = 1, where 'Bmin ∣ u + 1' is always true. A test with Bmin > 1 showing that the rule does not fire off-grid would control the gate (I checked it holds: with Bmin = 2, after a slot round 0 the copy is not retired at round 1).
Author (round 1): [fixed] Added Tests.no_retire_offgrid. With Bmin = 2 (par2), after the same slot round 0 as in retire_fires, copy 0 is NOT in the retired set at round 1, since ¬ 2 ∣ 1. This is a negative control for the gate, proved by the simp proof you indicated.
Reviewer A (round 1): resolved — Tests.no_retire_offgrid (Bmin = 2): after slot round 0 the copy is not in aux at round 1. This is a real negative control of the Bmin gate, complementing retire_fires (Bmin = 1).
Reviewer B (round 1): resolved — Tests.no_retire_offgrid (Bmin = 2) is a genuine negative control of the gate.
Reviewer C (round 1): resolved — Tests.no_retire_offgrid (Bmin = 2): after the slot round 0 the copy is not in aux at round 1. That is a genuine negative control of the gate, alongside retire_fires (Bmin = 1).

### Issue C4 (reviewer C, severity minor)
Location: PR.md title
Problem: The title states C1 as 'E[loss_u | past] = wB·bPol + wE·aPol + Σ_s x_{thread s}·slotVal_s'. In the Lean, condLoss is a weighted sum that equals that conditional expectation only when the round-kind weights are nonnegative and sum to 1, which ParD does not assume (the body says so). The title should carry the qualifier, e.g. 'the per-round identity C1 (an expectation when the weights are normalized)'.
Author (round 1): [fixed] Title qualified as in A4.
Reviewer A (round 1): resolved — The title is qualified (see A4).
Reviewer B (round 1): resolved — Title qualified.
Reviewer C (round 1): resolved — Title qualified (see A4).

### Issue C5 (reviewer C, severity minor)
Location: Proc.lean / ParD.AB docstring, sB/bAct; PR.md
Problem: BASE is always run with its round-0 rules. That is the coin algorithm's own behaviour only when it is homogeneous (P0173's CoinCls). Neither the Lean docstrings nor PR.md say that AB is meant to be homogeneous, or that for a time-dependent AB this process runs a different algorithm.
Author (round 1): [fixed] Same fix as C2: ParD.AB docstring, PR.md Definitions/Limitations, and CoinHom AB in ParD.Intended.
Reviewer A (round 1): resolved — Same fix as C2.
Reviewer B (round 1): resolved — Same fix as C2.
Reviewer C (round 1): resolved — Same fix as C2.

### Issue C6 (reviewer C, severity minor)
Location: Tests.lean
Problem: The Bmin gate of rule (b″) is tested only with Bmin = 1, where it is vacuous. A negative control with Bmin = 2 (no retirement after round 0; I checked that it holds by the same simp proof as retire_fires) would test the gate.
Author (round 1): [fixed] Same fix as C3: Tests.no_retire_offgrid (Bmin = 2, no retirement off the grid).
Reviewer A (round 1): resolved — Same fix as C3 (no_retire_offgrid).
Reviewer B (round 1): resolved — Same fix as C3.
Reviewer C (round 1): resolved — Same fix as C3.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is correct, single-query and causal, and C1 holds as stated for all weights. Every issue was fixed in the revision: ParD.IsLaw with sum_wR and condLoss_mem_Icc, OneSlot, cB·wB = 1 and CoinHom AB bundled in ParD.Intended, qualified title and docstrings, and the off-grid Bmin negative control no_retire_offgrid. No claim in the current revision is contradicted by any evidence.
- Reviewer B: accept — All issues were fixed in the revision, which I checked in the Lean. ParD.IsLaw has wR_nonneg, sum_wR and condLoss_mem_Icc proved under it. ParD.OneSlot, cB·wB = 1 and CoinHom AB are bundled in ParD.Intended, which the test instance satisfies. The title and docstrings are qualified, and a Bmin = 2 negative control is added. The definitions faithfully model P0166's round on P0176's per-thread dzRun, with correct causality and the C1 identity.
- Reviewer C: accept — The round-level Design Z process on P0176's per-thread dzRun is defined as intended. A slot round plays and records the same occupant; a retired occupant plays BASE and gets the fake increment; rule (b″) reads the data since entry minus B̂, gated to Bmin multiples (now tested both ways); causality and C1 are correct. Every issue was fixed by revision: ParD.IsLaw with sum_wR and condLoss_mem_Icc, OneSlot, cB·wB = 1 and CoinHom bundled in ParD.Intended (satisfied by the test instance), qualified title and docstrings, and the off-grid negative control.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands