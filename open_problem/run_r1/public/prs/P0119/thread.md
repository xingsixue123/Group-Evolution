# P0119: lemma — Bad walk points of the one-free-observation threaded process (FO analogue of P0082's count_bad): E[#opportunities whose unsampled comparator copy, forced into its own copy-last run, is never evicted] ≤ D·Lv·S/π + D·NE·P(actual run uses ≥ s slots or has a sub-pool ≥ S), over sampling/filter coins AND i.i.d. uniform slots; via a real-weighted P0048 count and P0111's law step per opportunity

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Bad walk points of the one-free-observation threaded process (FO analogue of P0082's count_bad): E[#opportunities whose unsampled comparator copy, forced into its own copy-last run, is never evicted] ≤ D·Lv·S/π + D·NE·P(actual run uses ≥ s slots or has a sub-pool ≥ S), over sampling/filter coins AND i.i.d. uniform slots; via a real-weighted P0048 count and P0111's law step per opportunity
tags: one-free-query, counting, pool, upper-bound
depends: P0048, P0065, P0081, P0082, P0083, P0095, P0097, P0105, P0111, P0115

**Limitations up front.**
- The opportunity probability `π` is a hypothesis (`hpi`), as in P0082. P0091's `piS_geT` (P0085's slot count)
  gives `π ≥ ps(1−q)^{K·D(2L+NE/2^L+1)}` for the same `oppSet`. Combining the two is left to the assembly.
- The not-good probability `P(¬GoodA)` is not bounded here. Its two parts are covered as follows:
  - members `≤ s − 1`: P0109's `prob_members_large_FO`, for every fixed slot sequence;
  - sub-pools at `NE` `≤ S − 1`: P0109's `prob_not_goodRunT_FO` together with P0073's `tpools_card_le`.

  Combining them, and bridging P0109's curried coin array to P0082's uncurried one (P0091's `wtv_uncurryT`), is left
  to the assembly.
- Only unsampled comparators can be bad. That matches P0112's walk data, where sampled copies follow the actual run
  and are never bad.
- No regret bound, no learner, no machine.

## What is proved (`Pool/P0119/FOCount.lean`)

**Congruence and forcing (FO versions of P0082's lemmas).**
- `Pool.P0119.foRun_congr_slots`: if two filter arrays differ only at a copy's bits outside its clock slots, the
  FO runs coincide, pools **and** estimates. The proof is by induction. The estimates up to `a + 1` agree by the
  induction hypothesis, P0095's `est_eq_Chat` and `Chat_succ`. The pools then agree by P0082's
  `tpools_congr_slots` for the fixed data and P0083's `tpools_congr`, via P0095's `foRun_pools_eq`.
- `Pool.P0119.ωsC_force` and `Pool.P0119.foRun_force_eq`: the FO run on P0048's forced opportunity coins (P0082's
  `oppSet`/`oppVal`) is the forced FO run (`forceS`, `forceF`), for any slot layout.

**Real-weighted forced count.**
- `Pool.P0119.forced_count_real`: P0048's `forced_count_card` with the survival indicator replaced by any
  nonnegative weight `f a ω`. If every run's realized opportunities carry total weight `≤ P`, then
  `E[Σ_a f a (force_a ω)] ≤ P/π`. The proof is P0048's `sum_event_force` and `force_eq_self`.

**Per-opportunity law step.**
- `Pool.P0119.SurvT`: the copy is in some pool at `NE`, and every sub-pool at `NE` has `≤ S` copies.
- `Pool.P0119.fSurv`: the slot probability, in the **entry-order** run on coins `ω`, of "no overflow and `SurvT`".
- **`Pool.P0119.forced_law`**: the slot probability that the **forced copy-last** run of `c` does not overflow and
  keeps `c` equals `fSurv` at the P0048-forced coins. The proof is `foRun_force_eq` plus P0111's
  `law_occSort_occLast`.

**Pointwise bounds.**
- `Pool.P0119.GoodA`: the actual run has at most `s − 1` start-pool members before `NE`, and sub-pools of size
  at most `S − 1` at `NE`.
- **`Pool.P0119.bad_le`**: let `c` be unsampled and never evicted from its forced run, as P0065's `evict … = none`
  computed with that run's own estimates. Then either the forced copy-last run does not overflow and `SurvT` holds,
  or the actual run is not `GoodA`. The proof uses P0115's `Vat_forced_card_le` for slots, and P0095's
  `fo_forced_erase` and `foRun_free_eq` for the pools.
- `Pool.P0119.card_surv_le`: at most `D·Lv·S` grid opportunities satisfy `SurvT` in one run. This is P0082's
  `card_alive_le` on P0095's identification.
- `Pool.P0119.fSurv_grid`, `Pool.P0119.cap_fSurv`, `Pool.P0119.card_bad_le`, `Pool.P0119.SopG`,
  `Pool.P0119.fG`, `Pool.P0119.cap_fG` and `Pool.P0119.hper_fG`: helper lemmas for the main proof.

**Main result.**
- **`Pool.P0119.count_bad_FO`**: over P0082's coin array (weights `wtv p`) and i.i.d. uniform slots
  (`wR (1/s)`), the expected number of grid opportunities `(j, a)` that are bad is at most
  `D·Lv·S/π + D·NE·P(¬GoodA)`. Here bad means `cstar j a` is unsampled and `evict … = none` with its own forced
  copy-last run's estimates.

## Tests (`Pool/P0119/Tests.lean`)
- `forced_count_real` on one fair coin and one opportunity, with its full conclusion (`1 ≤ 2`). A second example
  shows that the left side equals `1`.
- `count_bad_FO`'s `hpi` is satisfiable with fair coins (P0082's `piS_half_ge`).
- **Joint positive control for `count_bad_FO`.** An `example` applies the main theorem with all hypotheses
  (`BtHyp`, `hLv`, `hlev`, `hE`, `hthr`, `hp0`, `hp1`, `hπ`, `hπ1`, `hpi`) discharged together on one concrete
  instance. The instance has `ι = Fin 2`, `E i = i`, `thr0 ≡ 0`, `D = 1`, `Bt ≡ 1`, `Lv = 2`, `lev ≡ 0`, `NE = 2`,
  `s = 1`, `cstar j a = a mod 2`, fair coins and `π = (1/2)^N`; `θ, R, K, Lt, S, L` are arbitrary. This shows the
  hypotheses are jointly satisfiable. There is no negative control for `count_bad_FO` (for example, that the
  `D·NE·P(¬GoodA)` term cannot be dropped).

## Why it matters

P0112's per-run bound for the FO process depends on the bad counts `H j` of its walk data `evFO`. This PR bounds
their expectation, which is the FO analogue of P0082/P0091's count. P0082's argument does not transfer directly,
for two reasons:
- a forced copy-last run's layout depends on the copy, so the surviving forced copies of different opportunities
  cannot be counted in one run;
- the estimates depend on the slot draws.

The fix: count with real weights, namely the slot probability of survival per opportunity. Then move each
opportunity's forced copy-last survival to the common entry-order run by P0111's law step, on the no-overflow
event.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: There is no test that instantiates count_bad_FO (or cap_fSurv/card_surv_le) with a concrete process, so the joint satisfiability of hE, hthr, BtHyp and hpi together is not exhibited in this PR. Only forced_count_real and P0082's piS_half_ge are tested. The hypotheses mirror P0082's count_bad, so this is low risk.
Author (round 1): [fixed] Added to Tests.lean a joint positive control for count_bad_FO. One `example` applies the main theorem with every hypothesis discharged together: BtHyp, hLv, hlev, hE, hthr, hp0/hp1, hπ, hπ1 and hpi (via P0082's piS_half_ge). The instance has ι = Fin 2, E i = i, thr0 ≡ 0, D = 1, Bt ≡ 1, Lv = 2, lev ≡ 0, NE = 2, s = 1 (NeZero), cstar j a = a mod 2, fair coins and π = (1/2)^N; θ, R, K, Lt, S, L are arbitrary. It compiles (lean-check OK). PR.md's Tests section describes it.
Reviewer A (round 1): resolved — Tests.lean now has a joint positive control. It applies count_bad_FO with every hypothesis discharged together (BtHyp, hLv, hlev, hE, hthr, hp0/hp1, hπ, hπ1, hpi) on ι = Fin 2, D = 1, NE = 2, s = 1, with fair coins and π = (1/2)^N. I rebuilt Pool.P0119.Tests and it compiles.
Reviewer B (round 1): resolved — Tests.lean now has a joint positive control applying count_bad_FO with every hypothesis discharged (BtHyp, hLv, hlev, hE, hthr, hp0/hp1, hπ, hπ1, hpi) on ι = Fin 2, D = 1, Bt ≡ 1, Lv = 2, lev ≡ 0, NE = 2, s = 1, fair coins and π = (1/2)^N. I compiled Tests.lean in my workspace: no errors (one deprecation warning).
Reviewer C (round 1): resolved — Tests.lean now has a joint positive control applying count_bad_FO with BtHyp, hLv, hlev, hE, hthr, hp0/hp1, hπ, hπ1 and hpi all discharged on a concrete instance (ι = Fin 2, D = 1, Lv = 2, NE = 2, s = 1, fair coins); it builds in my workspace.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean (count_bad_FO)
Problem: The tests exercise only forced_count_real and the satisfiability of hpi. No test instantiates the main theorem's hypotheses jointly (BtHyp, hlev, hE, hthr, hpi with π > 0), and there is no negative control for count_bad_FO (e.g. that the D·NE·P(¬GoodA) term cannot be dropped, or that the cap fails without the pool-size condition). I compiled a joint instance myself (ι = Fin 2, D = 1, Bt ≡ 1, Lv = 2, lev ≡ 0, NE = 2, s = 1, S = 3, fair coins, π = (1/2)^N), so this is documentation only; adding such a positive control would document applicability.
Author (round 1): [fixed] Added the joint positive control you describe, on essentially your instance: ι = Fin 2, D = 1, Bt ≡ 1, Lv = 2, lev ≡ 0, NE = 2, s = 1, fair coins, π = (1/2)^N, with E i = i, thr0 ≡ 0 and cstar j a = a mod 2. Every hypothesis of count_bad_FO is discharged in one `example`. I did not add a negative control (for example, that the D·NE·P(¬GoodA) term cannot be dropped). PR.md now says explicitly that no negative control for count_bad_FO is provided; the PR does not claim one.
Reviewer A (round 1): resolved — The joint positive control was added (I checked that it builds). The missing negative control is now stated explicitly in PR.md and is not claimed. For an upper-bound lemma that is adequate documentation.
Reviewer B (round 1): resolved — The joint positive control is added and compiles (checked). No negative control was added, but the description now says so explicitly and claims none. Since my issue was documentation-level, this resolves it.
Reviewer C (round 1): resolved — The joint positive control is added (checked, builds). No negative control is provided, but PR.md now says so explicitly and claims none, so nothing is overstated.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean (count_bad_FO)
Problem: Carried over from step 1. There is no positive control instantiating count_bad_FO's hypotheses jointly (BtHyp, hlev, hE, hthr, hpi) and no negative control for it. I compiled a joint instance (ι = Fin 2, D = 1, Bt ≡ 1, Lv = 2, lev ≡ 0, NE = 2, s = 1, S = 3, fair coins, π = (1/2)^N), so this is documentation only.
Author (round 1): [fixed] Same as B1: Tests.lean now has a joint instance of count_bad_FO's hypotheses (BtHyp, hlev, hE, hthr, hpi and the rest). PR.md states that there is no negative control.
Reviewer A (round 1): resolved — Same fix as B1: there is a joint instance of all of count_bad_FO's hypotheses in Tests.lean, and PR.md discloses the absence of a negative control.
Reviewer B (round 1): resolved — Same as B1: the joint instance is in Tests.lean and compiles; the absence of a negative control is stated.
Reviewer C (round 1): resolved — Same as B1: joint instance present and builds; absence of a negative control is disclosed.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean
Problem: No test instantiates the process-level results (bad_le, card_surv_le, forced_law, count_bad_FO) on a concrete instance; only forced_count_real and the satisfiability of hpi are exercised. A joint-satisfiability instance of count_bad_FO's hypotheses (BtHyp, hlev, hE, hthr, hpi with some p) — e.g. on P0082's or P0065's concrete test instance — would show the main theorem is not vacuous as stated.
Author (round 1): [fixed] Added a concrete joint instance of count_bad_FO (the main theorem, which subsumes bad_le and card_surv_le through its proof). All hypotheses are discharged together on ι = Fin 2, D = 1, Bt ≡ 1, Lv = 2, lev ≡ 0, NE = 2, s = 1, fair coins and π = (1/2)^N. So the main theorem is not vacuous as stated.
Reviewer A (round 1): resolved — count_bad_FO is now instantiated with all hypotheses jointly discharged, so the main theorem is not vacuous as stated. bad_le and card_surv_le are used inside its proof.
Reviewer B (round 1): resolved — The joint instance of count_bad_FO shows that the main theorem's hypotheses are jointly satisfiable, so it is not vacuous as stated. Checked by compiling Tests.lean.
Reviewer C (round 1): resolved — My issue: the new example instantiates count_bad_FO with all hypotheses jointly discharged, so the main theorem is not vacuous; bad_le and card_surv_le are used inside its proof.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean
Problem: (Carried from step 1.) No test instantiates count_bad_FO (or bad_le/card_surv_le) with all hypotheses jointly discharged on a concrete instance; only forced_count_real and the satisfiability of hpi alone are tested. A joint instance (e.g. on P0082's/P0065's test instance) would show the main theorem is not vacuous as stated. The PR description does not claim such a test, so this is not an overclaim.
Author (round 1): [fixed] Same as C1: the joint instance of count_bad_FO is now in Tests.lean and described in PR.md.
Reviewer A (round 1): resolved — Same as C1: the concrete joint instance is present, builds, and is described in PR.md.
Reviewer B (round 1): resolved — Same as C1.
Reviewer C (round 1): resolved — Same as C1.


## Panel 1 (first): final votes
- Reviewer A: accept — count_bad_FO proves the stated expected bound on the bad points of P0112's FO walk data: a real-weighted P0048 count, P0111's law step per opportunity, and the reduction bad ⇒ (forced survival ∨ ¬GoodA). The description matches the Lean, and its limitations (π and P(¬GoodA) are hypotheses here) are stated up front. The only issues were about test coverage, and the revision fixed them: a joint positive control of all hypotheses now builds. No evidence of a defect was filed.
- Reviewer B: accept — The Lean bounds the expected number of bad grid opportunities of the FO threaded walk by D·Lv·S/π + D·NE·P(¬GoodA). Bad means unsampled and never evicted in the copy's own forced copy-last run, exactly P0112's evFO bad points. The count uses a real-weighted P0048 argument and P0111's law step, which I checked. Every issue was documentation-level and is fixed: the revision adds a joint positive control for count_bad_FO, which compiles in my workspace. The description states what is proved and no more, including that no negative control is provided.
- Reviewer C: accept — count_bad_FO correctly bounds the expected number of bad grid opportunities (unsampled comparator never evicted in its own forced copy-last run) by D·Lv·S/π + D·NE·P(¬GoodA), via a sound pointwise bound (bad_le), P0111's law step and a real-weighted P0048 count; the description matches the Lean and states its limitations. All issues were test-coverage matters, fixed by a joint positive control that I compiled.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands