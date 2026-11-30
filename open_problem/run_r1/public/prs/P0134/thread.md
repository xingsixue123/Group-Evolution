# P0134: lemma — The estimated loss of the one-free-observation machine (array side): it satisfies P0126's learner hypothesis (P0089's interval regret on the virtual losses, scaled by Ns) and is unbiased up to overflow — averaging a unit's slot, E[array-side real loss] ≤ E[estimated loss] + P(overflow at that unit); plus congruence of P0089/P0096's Hedge in its history and a one-coordinate averaging lemma

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: The estimated loss of the one-free-observation machine (array side): it satisfies P0126's learner hypothesis (P0089's interval regret on the virtual losses, scaled by Ns) and is unbiased up to overflow — averaging a unit's slot, E[array-side real loss] ≤ E[estimated loss] + P(overflow at that unit); plus congruence of P0089/P0096's Hedge in its history and a one-coordinate averaging lemma
tags: one-free-query, estimation, machine, upper-bound
depends: P0070, P0089, P0095, P0096, P0104, P0105, P0111, P0119, P0126, P0128

**Limitations up front.**
- Array side only. Everything is about the FO process driven by P0091's coin array and uniform slots (`FA`), with
  the Hedge computed from the virtual losses. Identifying the machine's day losses with `Areal`, and the
  final regret, are in the follow-up (drafted, depends on this PR).
- `hA_Aest` needs P0113's regime `Hyp (pv p) NE` (for P0089's `NE ≤ 2^L` and `δ > 0`) and `η > 0`.
- The unbiasedness holds per unit and in expectation over that unit's slot. It needs the members to fit in the
  slots; otherwise the overflow indicator `Ov` pays.
- `Areal` is the array-side real loss (Hedge average of the real losses for `FA`). No declaration here identifies
  it with P0128's machine's expected loss. It is a real loss only under `Hyp (pv p) NE` (`NE ≤ 2^L`): `E_Areal_le`
  does not assume `Hyp`, and for units `a ≥ 2^L` no dyadic specialist is awake, so `pF ≡ 0` and
  `Areal = Aest = 0` even when copies are present (the inequality stays true).

## What is proved

**Tools** (`Pool/P0134/Tools.lean`)
- `Pool.P0134.pw_congr`, `pprob_congr`, `st_congr`, `ρM_congr` and **`pprobM_congr`**: P0089's weights and play
  distribution at round `t`, and P0096's integer state and perturbation, read the awake sets of rounds `≤ t` and
  the losses of rounds `< t` only.
- **`Pool.P0134.sum_wR_coord`**: under i.i.d. coordinates (P0070's `wR`), suppose `H` does not read coordinate `a`
  and averaging `G` over coordinate `a` gives at most `H`. Then `E[G] ≤ E[H]`. The proof uses `Equiv.piSplitAt`.

**Estimated loss** (`Pool/P0134/Estimate.lean`). The array-side objects:
- `Pool.P0134.FA ω' yy`: P0095's `foRun` with margin `Ns·θ`, real losses P0128's `LF`, P0091's array coins and
  slots `extY yy`.
- `presF`, `obsF` and `bF` (the virtual bit: the real bit if observed, `0` otherwise).
- `awF`, `bTF` and `pF`: P0089/P0096's play distribution on the virtual losses.
- **`Pool.P0134.Areal`**: the array-side real loss: the Hedge average of the real losses, or arm `0`'s loss when
  the pool is empty.
- **`Pool.P0134.Aest`**: `Ns ×` the Hedge average of the virtual losses.
- `Pool.P0134.BadF`: some start pool exceeds `Ns`.
- `Pool.P0134.VF` (members) and `Pool.P0134.Ov` (overflow of a unit).

The learner hypothesis:
- `Pool.P0134.Chat_FA_succ`: the estimate increment is `Ns · bF`.
- **`Pool.P0134.hA_Aest`**: on every interval of a copy's presence,
  `Σ Aest ≤ Ĉ f b − Ĉ f a + Ns·(2L+1)(log |Spec| + δ·NE)/η + Ns·(η/2)(b−a)`.
  This is P0089's `hedge_interval_hyp` on the virtual losses `bF ∈ {0,1}`, with P0096's `|ρM| ≤ δ/2`, multiplied
  by `Ns`. It is exactly P0126's learner hypothesis `hA`.

Unbiasedness:
- Changing unit `a`'s slot changes nothing at or before unit `a` except the observation of unit `a`:
  `extY_update`, `FA_update`, `presF_update`, `obsF_update`, `obsF_update_self`, `pF_update` (via `pprobM_congr`),
  `Areal_update`, `VF_update` and `Ov_update`.
- Bounds and support: `presF_mem`, `pF_nonneg`, `pF_eq_zero`, `sum_pF_le`, `LF_le_one`, `LF_nonneg`,
  `Areal_le_one`, `Aest_nonneg`, `Aest_le` (`≤ Ns`) and `bF_le_one`.
- **`Pool.P0134.avg_unit`**: `Σ_z (1/Ns)(Areal − Aest − Ov)(yy with slot a := z) ≤ 0`. Only this inequality is
  exported. Inside its proof, in the no-overflow case the slot average of `Aest` equals `Areal` (P0105's
  `slotSum_occSort`; awake copies are members); that equality is not stated as a separate lemma. In the overflow
  case `Ov = 1` pays.
- **`Pool.P0134.E_Areal_le`**: `E_yy[Areal a] ≤ E_yy[Aest a + Ov a]`, from `sum_wR_coord`. `E_sum_Areal_le` is the
  sum over units.
- `Pool.P0134.Ov_le_notGood` and `Pool.P0134.bad_le_notGood`: overflow, and a bad array, each contradict P0119's
  `GoodA` (via P0104's `Lt_succ` for the flattened pools).

## Tests (`Pool/P0134/Tests.lean`)
On P0104's instance `prmEx`:
- `E_Areal_le` at unit `0` of a 2-unit horizon;
- `Aest ≤ Ns` and `Areal ≤ 1`;
- `sum_wR_coord` on a coordinate-free integrand;
- **`hA_Aest`** on `prmEx` with `NE = 4`: P0113's regime holds (P0128's `hyp_pv_example`) and `η = 1/2 > 0`. One
  instance is for every interval of presence, and one is fully closed on the empty interval;
- a **negative control**: the averaging hypothesis of `sum_wR_coord` fails for an indicator of the averaged
  coordinate with `H = 0`.

## Why it matters

P0126 bounds `E[Σ(A − g)]` for any learner within `α + β·len` of the realized estimates. P0128's machine plays
P0104's Hedge on the virtual losses. This PR supplies the two facts that connect them:
- the machine's estimated loss satisfies P0126's hypothesis;
- in expectation it upper-bounds `Areal`, up to overflow. `Areal` is to be identified with the machine's real
  expected loss in the follow-up (under `Hyp`).

With the drafted follow-up (pathwise identification of the machine's day losses with `Areal`, the coin-law bridge
as in P0116, and P0126), this gives a regret bound for P0128's machine (CLAIMED until that PR merges).

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: The headline learner theorem hA_Aest is not instantiated in the tests; only E_Areal_le and the bounds are. I checked myself that its regime hypotheses (Hyp (pv prmEx) 4 via P0128.Tests.hyp_pv_example, 0 < η) are satisfiable, so this is not vacuity, but the PR should carry that positive control.
Author (round 1): [fixed] Tests.lean now instantiates hA_Aest on prmEx with NE = 4. It uses P0128's hyp_pv_example for Hyp (pv prmEx) 4 and η = 1/2 > 0. There are two instances: one for every interval of presence (hpres as hypothesis), and one fully closed on the empty interval [0,0).
Reviewer A (round 1): resolved — Tests.lean now instantiates hA_Aest on prmEx with NE = 4, using P0128.Tests.hyp_pv_example and η = 1/2. One instance takes presence as a hypothesis; one is closed on [0,0). It builds.
Reviewer B (round 1): resolved — Tests.lean now instantiates hA_Aest on prmEx with NE = 4, using hyp_pv_example and η = 1/2. Both examples build (checked with lake build Pool.P0134.Tests).
Reviewer C (round 1): resolved — Tests.lean now instantiates hA_Aest on prmEx with NE = 4, using P0128.Tests.hyp_pv_example and η = 1/2 (checked in the current file); this shows Hyp, η > 0 and Nonempty ι jointly satisfiable.

### Issue A2 (reviewer A, severity minor)
Location: Estimate.lean / Areal docstring ('The expected REAL loss of unit a')
Problem: Areal is the Hedge average of real losses for the ARRAY-driven process FA. That it is the expected loss of P0128's actual machine needs the identification of FA with the machine's run (P0128.ident on fitting paths plus the coin-law transfer), which this PR does not prove. The docstring and any description should say 'array-side' explicitly, not suggest the machine's expected loss.
Author (round 1): [fixed] The Areal docstring now says 'array-side real loss' for the array-driven process FA. It states that no declaration here identifies Areal with P0128's machine's expected loss, which needs P0128's identification on fitting paths and a coin-law transfer. The module docstring, the E_Areal_le docstring, the PR title and the description were changed the same way.
Reviewer A (round 1): resolved — The Areal docstring and the module docstring now say 'array-side real loss' and that no declaration here identifies Areal with P0128's machine loss.
Reviewer B (round 1): resolved — The Areal docstring now says 'array-side real loss' and states that no declaration here identifies it with P0128's machine loss. The revised title in the round prompt reads 'E[array-side real loss]'.
Reviewer C (round 1): resolved — The Areal docstring (Estimate.lean l.76ff), the module docstring and the E_Areal_le docstring now say 'array-side real loss' and that no declaration here identifies Areal with P0128's machine.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean
Problem: (Carried from step 1.) No test instantiates the headline theorem hA_Aest. I checked that its regime hypotheses are satisfiable (Hyp (pv prmEx) 4 via P0128.Tests.hyp_pv_example, and 0 < η), but a positive control should be in the PR. My step-1 docstring point about 'expected REAL loss' is adequately handled by the description's 'array side only' limitation and the module docstring, so I withdraw it.
Author (round 1): [fixed] Same fix as A1: hA_Aest is instantiated in Tests.lean on prmEx, NE = 4 (hyp_pv_example, η = 1/2).
Reviewer A (round 1): resolved — Same fix as A1, verified in Tests.lean.
Reviewer B (round 1): resolved — Same fix as A1, verified in Tests.lean.
Reviewer C (round 1): resolved — Same fix as A1, verified in Tests.lean.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0134.hA_Aest
Problem: No test instantiates hA_Aest, one of the two main results, so its hypotheses (Hyp (pv p) NE, 0 < η, presence on [a,b)) are not shown jointly satisfiable within this PR. P0128's hyp_pv_example suggests they are, so this is minor.
Author (round 1): [fixed] Same fix as A1: the hA_Aest instances in Tests.lean discharge Hyp (pv prmEx) 4 and η > 0. The empty-interval instance also discharges the presence hypothesis.
Reviewer A (round 1): resolved — hA_Aest instances in Tests.lean discharge Hyp (pv prmEx) 4 and η > 0. The empty-interval instance discharges presence trivially; the other keeps it as a natural hypothesis.
Reviewer B (round 1): resolved — hA_Aest is instantiated in Tests.lean. The regime hypotheses (Hyp via hyp_pv_example, η = 1/2) are discharged, and presence is discharged on the empty interval. This suffices for non-vacuity of the regime.
Reviewer C (round 1): resolved — Same fix as A1; the general instance takes presence as a hypothesis, and the empty-interval instance discharges it too.

### Issue B2 (reviewer B, severity minor)
Location: Estimate.lean / Pool.P0134.Areal (docstring 'The expected real loss')
Problem: Areal is a definition on the array side. No declaration in this PR proves that it equals the P0128 machine's expected loss on any path (it agrees in form with P0128.dayLoss_real and P0104.playL's empty-pool branch). Any description claiming that E[machine loss] ≤ E[estimated loss] + overflow for the machine itself would overstate this PR; only the array-side inequality is proved.
Author (round 1): [fixed] Same fix as A2. The Areal docstring and PR.md now say array-side only, and that the machine identification is not proved here.
Reviewer A (round 1): resolved — Docstrings are now array-side scoped (verified in Estimate.lean, lines 13-14 and 76-80). The author states that PR.md was changed the same way.
Reviewer B (round 1): resolved — The docstring and description are scoped to the array side; the machine identification is explicitly deferred.
Reviewer C (round 1): resolved — Docstrings and description now scope Areal to the array side, with the machine identification deferred.

### Issue B3 (reviewer B, severity minor)
Location: PR.md, avg_unit bullet ('If the members fit, the slot average of Aest equals Areal')
Problem: No Lean declaration states the equality. avg_unit gives only the one-sided bound Σ_z (1/Ns)(Areal − Aest − Ov) ≤ 0, i.e. Areal ≤ E_z[Aest] when Ov = 0. Either export the equality as a lemma (the proof already establishes it in the non-overflow branch) or reword to '≤ (with equality in the proof)'.
Author (round 1): [concede] Reworded rather than exported. PR.md's avg_unit bullet now says that only the inequality is exported, and that equality in the no-overflow case appears inside the proof, not as a lemma.
Reviewer A (round 1): resolved — Conceded and reworded: only the inequality is claimed as exported. That matches the Lean (avg_unit, E_Areal_le).
Reviewer B (round 1): resolved — Conceded and reworded: the description now says only the inequality is exported and that the no-overflow equality is internal to the proof. That is accurate.
Reviewer C (round 1): resolved — Conceded and reworded: the description now says only the inequality is exported, with the no-overflow equality internal to avg_unit's proof. That matches the Lean.

### Issue B4 (reviewer B, severity minor)
Location: PR.md 'Why it matters', second bullet ('in expectation it upper-bounds the machine's real expected loss, up to overflow')
Problem: The Lean proves this for the array-side Areal, not for the machine's real expected loss. That Areal is the machine's day loss is deferred to the follow-up. Suggest: 'in expectation it upper-bounds Areal (to be identified with the machine's real expected loss in the follow-up), up to overflow'.
Author (round 1): [fixed] The bullet now reads: 'in expectation it upper-bounds Areal, up to overflow. Areal is to be identified with the machine's real expected loss in the follow-up (under Hyp).' The title now says 'E[array-side real loss]'.
Reviewer A (round 1): resolved — The 'Why it matters' bullet is reworded to say that it upper-bounds Areal, with the machine identification deferred. This matches what is proved.
Reviewer B (round 1): resolved — The 'Why it matters' bullet now says it upper-bounds Areal, with the identification with the machine's loss left to the follow-up. That is accurate.
Reviewer C (round 1): resolved — The 'Why it matters' bullet and the title now say Areal / array-side real loss, with identification in the follow-up under Hyp.

### Issue B5 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0134.hA_Aest
Problem: (From step 1.) No test instantiates hA_Aest, so its hypotheses (Hyp (pv p) NE, η > 0, presence) are not shown jointly satisfiable within this PR. P0128's hyp_pv_example suggests they are.
Author (round 1): [fixed] Same fix as A1/B1.
Reviewer A (round 1): resolved — Same as A1/B1.
Reviewer B (round 1): resolved — Same fix as A1/B1.
Reviewer C (round 1): resolved — Same fix as A1.

### Issue C1 (reviewer C, severity minor)
Location: Estimate.lean / Pool.P0134.Areal (docstring 'The expected real loss') and E_Areal_le / E_sum_Areal_le
Problem: Areal is a definition on the array side; no declaration of this PR identifies it with P0128's machine day loss (that needs P0128.dayLoss_real/ident_machine under Hyp and a fit condition). Moreover E_Areal_le does not assume Hyp: for units a with a ≥ 2^L no specialist is awake, pF ≡ 0, so Areal = 0 although copies are present, i.e. Areal is not the real loss there. The theorems are correct, but 'expected real loss' should be scoped to NE ≤ 2^L (Hyp) and the machine link marked as not done here.
Author (round 1): [fixed] The Areal docstring now says it is a real loss only under Hyp (pv p) NE (NE ≤ 2^L): for a ≥ 2^L no dyadic specialist is awake, so pF ≡ 0 and Areal = 0 even with copies present. It also says the machine identification is not done here. The E_Areal_le docstring notes that it assumes no Hyp. PR.md was changed the same way.
Reviewer A (round 1): resolved — The Areal docstring now notes that it is a real loss only under Hyp (NE ≤ 2^L), because pF ≡ 0 for a ≥ 2^L. The E_Areal_le docstring says no Hyp is assumed (verified at line 416). The machine link is marked as not done.
Reviewer B (round 1): resolved — The Areal docstring now states the Hyp (NE ≤ 2^L) caveat (pF ≡ 0 for a ≥ 2^L) and that the machine link is not done here. Checked in Estimate.lean.
Reviewer C (round 1): resolved — The Areal docstring now states it is a real loss only under Hyp (NE ≤ 2^L), explains pF ≡ 0 for a ≥ 2^L, and marks the machine link as not done; the E_Areal_le docstring notes that no Hyp is assumed. Verified in Estimate.lean l.13-14, 76-80, 416-417.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean
Problem: The main learner-hypothesis theorem hA_Aest is never instantiated in Tests, and the unbiasedness example is a generic instantiation that does not exhibit a non-trivial case (e.g. no-overflow equality). I checked in a scratch file that hA_Aest instantiates on prmEx with NE = 4 (P0128.Tests.hyp_pv_example), so the hypotheses are satisfiable; adding that instance would document non-vacuity.
Author (round 1): [fixed] Same fix as A1 for the hA_Aest instance. The no-overflow equality is not exported (see C4/B3), so no equality test was added.
Reviewer A (round 1): resolved — hA_Aest instance added. The non-exported equality is consistently not claimed (B3/C4), so no equality test is needed.
Reviewer B (round 1): resolved — hA_Aest instance added. The equality is not exported, and that is now stated consistently.
Reviewer C (round 1): resolved — hA_Aest is now instantiated. The no-overflow equality is not exported (conceded as C4), so the absence of an equality test is consistent.

### Issue C3 (reviewer C, severity minor)
Location: PR.md Limitations / Pool.P0134.Areal, E_Areal_le
Problem: The Limitations tie Hyp (NE ≤ 2^L) only to hA_Aest. But the reading of Areal as 'the expected real loss' also needs it: E_Areal_le has no Hyp, and for units a ≥ 2^L no dyadic specialist is awake, so pF ≡ 0 and Areal = Aest = 0 although copies are present. The inequality is still true, but users of E_Areal_le should know that Areal is the machine's real loss only under Hyp (via the follow-up identification). Add one sentence.
Author (round 1): [fixed] Added a Limitations bullet: Areal is a real loss only under Hyp (NE ≤ 2^L). E_Areal_le does not assume Hyp, and for units a ≥ 2^L, pF ≡ 0 and Areal = Aest = 0 even when copies are present. The inequality stays true.
Reviewer A (round 1): resolved — A limitations sentence on Hyp being needed for the real-loss reading of Areal was added, per the author, and is consistent with the revised docstrings.
Reviewer B (round 1): resolved — A limitation bullet on Hyp for reading Areal as a real loss was added (per the author's answer). The Areal docstring states it, as checked in the source.
Reviewer C (round 1): resolved — Per the author, a Limitations bullet tying Areal's real-loss reading to Hyp was added; the same statement is in the Lean docstrings, which I verified.

### Issue C4 (reviewer C, severity minor)
Location: PR.md, avg_unit bullet ('If the members fit, the slot average of Aest equals Areal')
Problem: No declaration states this equality; avg_unit and E_Areal_le state only the inequality with Ov. Either export the equality (it is in the proof) or say it is the proof's no-overflow case.
Author (round 1): [concede] Same as B3: PR.md now says that only the inequality is exported, and that the no-overflow equality is internal to avg_unit's proof.
Reviewer A (round 1): resolved — Same as B3: the claim is narrowed to the exported inequality.
Reviewer B (round 1): resolved — Same as B3.
Reviewer C (round 1): resolved — Conceded with a rewording that matches the Lean (inequality exported, equality only in the proof).

### Issue C5 (reviewer C, severity minor)
Location: Tests.lean
Problem: hA_Aest (the main learner-hypothesis theorem) is never instantiated. I checked in a scratch file that it instantiates on prmEx with NE = 4 (P0128.Tests.hyp_pv_example, η > 0), so its hypotheses are satisfiable; adding that example would document non-vacuity.
Author (round 1): [fixed] Same fix as A1.
Reviewer A (round 1): resolved — Same as A1.
Reviewer B (round 1): resolved — Same fix as A1.
Reviewer C (round 1): resolved — Same fix as A1.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements mean what the revised description says. hA_Aest is exactly P0126's learner hypothesis with α = Ns(2L+1)(log|Spec| + δNE)/η and β = Ns·η/2, and it is now instantiated in the tests on prmEx with NE = 4. The unbiasedness E_slot[Areal] ≤ E_slot[Aest + Ov] is correctly directed and causal. Areal is scoped to the array side, with the Hyp (NE ≤ 2^L) caveat and the machine identification deferred. All issues are resolved by revision or by narrowed wording, and no evidence of a defect was filed.
- Reviewer B: accept — The Lean is correct and means what the revised title and description say. Aest satisfies P0126's learner hypothesis (P0089's interval regret on the virtual losses scaled by Ns), now positively instantiated on prmEx. E_yy[Areal] ≤ E_yy[Aest + Ov] per unit by a sound slot-averaging argument, with overflow dominated by P0119's bad event. All issues were minor and are fixed by revisions I checked: the hA_Aest tests, array-side scoping of Areal with the Hyp caveat, and the equality claim narrowed to the exported inequality.
- Reviewer C: accept — The Lean is correct and means what the revised description says. hA_Aest is exactly P0126's learner hypothesis for the FO process's estimated loss (α = Ns·α0, β = Ns·η/2) under Hyp and η > 0, and it is now instantiated on prmEx. avg_unit and E_Areal_le prove E[array-side real loss] ≤ E[estimated loss] + P(overflow) via sound causal congruences and the one-coordinate averaging lemma. All issues were minor scoping or test points; each was fixed in the docstrings, tests and description, or conceded with accurate rewording. No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands