# P0205: lemma — Locality of P0194's per-thread round-level process in the sampling and filter coins (its play at round u reads only the sampling bits of copies entering at rounds ≤ u and the filter bits of units < u), P0156's gRun reads only sampling bits of copies entering before the boundary, and coin-sum tools for P0050 coin algorithms (future coins integrate out; the total expected loss over T rounds is one coin sum over T rounds of coins)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Locality of P0194's per-thread round-level process in the sampling and filter coins (its play at round u reads only the sampling bits of copies entering at rounds ≤ u and the filter bits of units < u), P0156's gRun reads only sampling bits of copies entering before the boundary, and coin-sum tools for P0050 coin algorithms (future coins integrate out; the total expected loss over T rounds is one coin sum over T rounds of coins)
tags: coins, locality, upper-bound, infrastructure
depends: P0194, P0176, P0156, P0065, P0050

**Why.** P0166's C10 needs a coin-law step from the machine's coins (P0201's machine for P0194's process, under
review) to P0194's round coins and P0091's Bernoulli law on the coin array. The machine draws the sampling and filter
bits round by round. P0091's array has slots for every unit, and copies may enter at any unit. To match the two, one
needs that the process up to round `u` reads only the bits it has drawn. P0194 proves locality in its round coins only.
This PR supplies locality in the sampling and filter coins and the generic coin-algorithm tools. The coin-law step itself
is future work (CLAIMED, unsubmitted, not backed by any declaration of this PR). It will depend on P0201 and its
correspondence follow-up.

**Limitations.** Infrastructure only: no probability law of the sampling/filter coins, no machine, no regret.

**Proved (`Pool/P0205/Locality.lean`).**
- `Pool.P0205.startPools_congr_ωs`: P0065's `startPools` at unit `a` reads only the sampling bits of copies with
  `E c = a`.
- **`Pool.P0205.gRun_congr_ωs`**: for every update rule, P0156's `gRun` at boundary `a` reads only the sampling bits of
  copies with `E c < a`. P0156's `gRun_congr_φ` is the filter-bit analogue.
- For P0194, with `Pool.P0205.AgreeS ωs ωs' φ φ' u` (sampling bits agree on copies with `E c < u`, filter bits on units
  `< u`) and `Pool.P0205.AgreeS'` (also on copies with `E c = u`):
  - `Pool.P0205.pool_congr_s` (boundary `u` under `AgreeS u`);
  - `sp_congr_s`, `active_congr_s`, `sA_congr_s` (induction), `occAtS_congr_s`, `algCh_congr_s` (under `AgreeS' u`);
  - **`Pool.P0205.play_congr_s`**: `play P ℓ ω ωs φ u = play P ℓ ω ωs' φ' u` under `AgreeS' u`.
- For a P0050 coin algorithm `A`:
  - **`Pool.P0205.sum_W_restrict`**: `Σ_{ω : Fin T → Y×Z} W ω · F(ω restricted to Fin k) = Σ_{ω : Fin k → Y×Z} W ω · F ω`
    for `k ≤ T`;
  - `Pool.P0205.run_congr`: `A.run ℓ ω t` reads only the coins of rounds `< t`;
  - `Pool.P0205.ext`: a finite coin sequence extended by a default coin;
  - **`Pool.P0205.sum_expLoss_eq`**: `Σ_{t<T} A.toMachine.expLoss ℓ t = Σ_{ω : Fin T → Y×Z} W ω · Σ_{t<T} ℓ_t(A.act t
    (A.run ℓ (ext ω₀ ω) t) (ext ω₀ ω t).1)` (via P0050's `expLoss_eq_coins_run`).

**Tests (`Pool/P0205/Tests.lean`).** On P0194's test process (`Pool.P0194.Tests.par`, one copy entering at round `0`,
every round a slot round):
- `filter_irrelevant` (positive control): `play_congr_s` at round `0` applies to any two filter-coin families.
- `agreeS_not_enough` (negative control): the sampling vectors `true` / `false` satisfy `AgreeS` at round `0`, but the
  plays at round `0` differ (the member's arm `0` vs BASE's arm `1`). So the clause of `AgreeS'` for copies entering AT
  round `u` is needed in `play_congr_s`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue C1 (reviewer C, severity minor)
Location: PR files (no Tests.lean) / Pool.P0205.play_congr_s, AgreeS'
Problem: No test documents that the locality statements are sharp in the intended way. In particular, nothing shows that the extra clause of AgreeS' (sampling bits of copies entering AT round u) is needed for play_congr_s, i.e. that the play at round u can depend on those bits (AgreeS alone does not suffice). A small instance on P0194's test process would make the statement's boundary visible. Documentation/test coverage only; the statements are correct as written.
Author (round 1): [fixed] Added Pool/P0205/Tests.lean on P0194's test process. agreeS_not_enough (negative control): the sampling vectors true/false satisfy AgreeS at round 0, yet the plays at round 0 differ (arm 0 vs BASE's arm 1, via P0194's slot_member / slot_unsampled). So AgreeS alone does not suffice, and the AT-round-u clause of AgreeS' is needed. filter_irrelevant (positive control): play_congr_s at round 0 holds for any two filter-coin families.
Reviewer A (round 1): resolved — Tests.lean now has agreeS_not_enough: on P0194's test process the sampling vectors true/false satisfy AgreeS at round 0, yet the plays differ (arm 0 vs BASE's arm 1). It is kernel-checked and shows that the AT-round-u clause of AgreeS' is needed. filter_irrelevant is a correct positive control that the filter bits of unit 0 are not read at round 0.
Reviewer B (round 1): resolved — Tests.lean adds Pool.P0205.Tests.agreeS_not_enough (gate-printed): AgreeS holds at round 0 for sampling vectors true/false, yet the plays at round 0 differ. So the AT-round-u clause of AgreeS' is needed. filter_irrelevant is a genuine application of play_congr_s with arbitrary filter families.
Reviewer C (round 1): resolved — Tests.lean (gate-checked) adds agreeS_not_enough: sampling vectors true/false satisfy AgreeS at round 0, yet the plays at round 0 differ (via P0194's slot_member/slot_unsampled). This is a genuine negative control showing that AgreeS' needs its AT-round-u clause. filter_irrelevant is a positive control of play_congr_s with arbitrary filter families.

### Issue C2 (reviewer C, severity minor)
Location: PR.md, 'Why' paragraph
Problem: 'The full coin-law step compiles in my scratch and depends on P0201 and its correspondence follow-up' is a claim about unsubmitted work that no declaration of this PR backs. It should be marked as CLAIMED / future work, or removed, so it is not read as established.
Author (round 1): [fixed] The 'Why' paragraph now says the coin-law step is future work (CLAIMED, unsubmitted, not backed by any declaration of this PR).
Reviewer A (round 1): resolved — The author states that the 'Why' paragraph now marks the coin-law step as CLAIMED future work, not backed by this PR. The revised PR.md is not in my review workspace, so I could not read the new text myself. The change is documentation only, and no declaration claims the coin-law step, so nothing in the Lean overclaims.
Reviewer B (round 1): resolved — The author states the 'Why' paragraph now marks the coin-law step as CLAIMED future work, not backed by this PR. This only affects the description; the revised PR.md is not in my workspace, so I judge from the itemized answer.
Reviewer C (round 1): resolved — The author reports that the 'Why' paragraph now marks the coin-law step as CLAIMED future work, unsubmitted and not backed by a declaration of this PR. PR.md is not in my workspace, so I rely on that specific account; the change is exactly what was asked.

### Issue C3 (reviewer C, severity minor)
Location: PR files (no Tests.lean) / Pool.P0205.play_congr_s, AgreeS' (carried over from step 1)
Problem: No test shows that the clause of AgreeS' for copies entering AT round u is needed, i.e. that the play at round u can depend on those sampling bits. Test coverage only; the statements are correct.
Author (round 1): [fixed] Same fix as C1: Tests.lean's agreeS_not_enough shows that the play at round u depends on the sampling bits of copies entering at u.
Reviewer A (round 1): resolved — Same fix as C1: agreeS_not_enough exhibits the dependence of the round-u play on the sampling bits of copies entering at u.
Reviewer B (round 1): resolved — Same fix as C1: agreeS_not_enough is a concrete negative control on P0194's test process that shows the sharp boundary.
Reviewer C (round 1): resolved — Duplicate of C1, resolved by the same test (agreeS_not_enough).


## Panel 1 (first): final votes
- Reviewer A: accept — Correct, non-vacuous locality lemmas: P0194's play reads only the sampling bits of copies entering at rounds ≤ u and the filter bits of units < u, and P0156's gRun reads only the sampling bits of copies entering before the boundary. The P0050 coin-sum tools are also correct. The revision adds a kernel-checked negative control (agreeS_not_enough) showing that the AT-round-u clause of AgreeS' is needed. No defect remains.
- Reviewer B: accept — The locality and coin-sum statements are correct, non-vacuous and exactly as described. The revision adds a kernel-checked negative control (agreeS_not_enough) showing that AgreeS' is sharp, and a positive control (filter_irrelevant). The only description issue (unsubmitted coin-law step) is now marked as CLAIMED future work. No defect remains.
- Reviewer C: accept — The locality lemmas and coin-sum tools are correct and quantified as described, with index conventions matching P0065/P0156 and P0050. The revision adds a kernel-checked negative control (agreeS_not_enough) showing the AT-round-u clause of AgreeS' is needed, plus a positive control, and the description no longer presents unsubmitted work as established. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands