# P0215: lemma — Active members of P0194's per-thread round-level process form an interval (P0198 for P0194), under P0065's level hypotheses 0 < D, 0 < Lv, lev + 1 < Lv (so Lv ≥ 2): a copy active at some round < T is active exactly on [E x, b) for some E x ≤ b ≤ T (removed copies never return to the start pools; retirement is permanent in dzRun), plus the bridge P0186's PresAct on P0194's dzRun ⇔ active at every round of [s, s')

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Active members of P0194's per-thread round-level process form an interval (P0198 for P0194), under P0065's level hypotheses 0 < D, 0 < Lv, lev + 1 < Lv (so Lv ≥ 2): a copy active at some round < T is active exactly on [E x, b) for some E x ≤ b ≤ T (removed copies never return to the start pools; retirement is permanent in dzRun), plus the bridge P0186's PresAct on P0194's dzRun ⇔ active at every round of [s, s')
tags: probing, process, upper-bound
depends: P0194, P0176, P0156, P0065, P0186

**What this is.** P0198 (merged) proves these facts for P0181's uniform-rate process. This PR proves the same facts
for P0194's per-thread process, which is the process for P0150's thread-dependent rates. Membership windows are what
the probing analysis of P0194 needs: a copy's probing rate is zero outside the rounds where it is active, so its
probing sum runs over one interval. P0209 (in review), the P0194 analogue of P0196, has a hypothesis of this shape.
The bridge to P0186 lets P0186's per-run walk bound (stated for any P0156 `gRun`) read P0194's `active`.

**Main results.**
- `Pool.P0215.active_interval`: under `0 < D`, `0 < Lv` and `lev + 1 < Lv`, a copy `x` that is active at some round
  `< T` has some `b` with `E x ≤ b ≤ T` such that, for every `t < T`, `x` is active at `t` iff `E x ≤ t < b`.
- `Pool.P0215.presAct_iff` (under the same hypotheses `0 < D`, `0 < Lv`, `lev + 1 < Lv`): P0186's `PresAct` for P0194's `dzRun` (with `dzUpd` and the unit coins `zc`) is exactly
  "active at every round of `[s, s')`".
- Helpers:
  - `pool_pools_eq`: P0194's pools are P0065's `tpools` on the process data.
  - `aux_succ`, `aux_mono`: retirement is permanent. `dzUpdO`'s retired set is `ret ∪ …`.
  - `sp_ok`, `mem_members_iff`, `E_le_of_active`.
  - `not_mem_succ`: once a copy is out of the start pools after its entry, it never comes back.
  - `active_of_le`: downward closure.

**Tests** (`Pool/P0215/Tests.lean`). On P0194's test instance with `Lv = 2` (`parL`; the hypotheses hold:
`hD_parL`, `hLv_parL`, `hlev_parL`), sampled copy 0 is active at round 0 (`active0`). After a slot round 0, rule
(b″) retires it, so it is not active at round 1 (`not_active1`). `window_eq_one` instantiates `active_interval` with
`T = 2`: its window is exactly `[0, 1)`. `presAct0` instantiates `presAct_iff`.

**Limitations.** All main results (`sp_ok`, `mem_members_iff`, `E_le_of_active`, `not_mem_succ`, `active_of_le`,
`active_interval`, `presAct_iff`) assume `0 < D`, `0 < Lv` and `∀ r a, lev r a + 1 < Lv`. This is P0065's standing
level hypothesis, and it forces `Lv ≥ 2`. P0194's own test instance (`Lv = 1`) is outside this regime; the tests use
its `Lv = 2` variant. These are pathwise facts only: no probability, no rates, no regret. The proofs are P0198's, with
`zUpd` replaced by P0176's `dzUpd`, and with P0156's `aux_mono` for `zRun` replaced by `aux_mono` proved here for
`dzRun`.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Interval.lean / hypothesis hlev of sp_ok, mem_members_iff, E_le_of_active, not_mem_succ, active_of_le, active_interval, presAct_iff
Problem: Every main theorem assumes hlev : ∀ r a, P.lev r a + 1 < P.Lv, which forces P.Lv ≥ 2. P0194's process is defined for all Lv, and its own test instance (Pool.P0194.Tests.par, Lv = 1) does not satisfy it. That is acceptable (it is P0065's standing hypothesis and Design Z uses ≥ 2 levels), but the description should state that the interval property is proved only under hD, hLv, hlev (in particular Lv ≥ 2), not for every P0194 parameter set.
Author (round 1): [fixed] PR.md now has a Limitations paragraph: all main results (sp_ok, mem_members_iff, E_le_of_active, not_mem_succ, active_of_le, active_interval, presAct_iff) are proved only under 0 < D, 0 < Lv and ∀ r a, lev r a + 1 < Lv. That is P0065's standing level hypothesis and it forces Lv ≥ 2. P0194's Lv = 1 test instance is outside the regime.
Reviewer A (round 1): resolved — The revised title (shown in this round's header) states the regime 0 < D, 0 < Lv, lev + 1 < Lv (so Lv ≥ 2). The new Tests.lean docstring says P0194's Lv = 1 instance is outside the regime, and the author reports a matching Limitations paragraph.
Reviewer B (round 1): resolved — The author reports a Limitations paragraph stating that all main results hold only under 0 < D, 0 < Lv, lev + 1 < Lv (forcing Lv ≥ 2) and that P0194's Lv = 1 test instance is excluded. The revised title, as shown in the discussion header, also carries the regime. PR.md is not in my review workspace, so I rely on the author's specific account for the body sentence.
Reviewer C (round 1): resolved — The revised title states the regime (0 < D, 0 < Lv, lev + 1 < Lv, so Lv ≥ 2), and the author added a Limitations paragraph listing all main results as proved only under it and noting that P0194's Lv = 1 instance is excluded. That matches the gate-printed hypotheses.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title and the presAct_iff bullet
Problem: Step-1 issue, partly addressed: the body states hD, hLv, hlev for active_interval, but the title and the presAct_iff bullet omit them. presAct_iff also assumes 0 < D, 0 < Lv and ∀ r a, lev r a + 1 < Lv (so Lv ≥ 2, excluding e.g. P0194's own Lv = 1 test instance). Suggest adding '(under P0065's level hypotheses, Lv ≥ 2)' to the title or the presAct_iff bullet.
Author (round 1): [fixed] The title now carries the regime ('under P0065's level hypotheses 0 < D, 0 < Lv, lev + 1 < Lv (so Lv ≥ 2)'), and the presAct_iff bullet names the same three hypotheses.
Reviewer A (round 1): resolved — The title now carries the three hypotheses, and per the author's answer the presAct_iff bullet names them; this matches the gate statement of presAct_iff.
Reviewer B (round 1): resolved — The current title explicitly says 'under P0065's level hypotheses 0 < D, 0 < Lv, lev + 1 < Lv (so Lv ≥ 2)', which matches the gate-printed hypotheses of every main theorem including presAct_iff.
Reviewer C (round 1): resolved — The current title carries the regime explicitly, and the author states that the presAct_iff bullet now names the three hypotheses, which matches the gate report.

### Issue B1 (reviewer B, severity minor)
Location: PR files (no Tests.lean) / Pool.P0215.active_interval, presAct_iff
Problem: No positive control instantiates the main theorems, and the pool's own P0194 test instance (Pool.P0194.Tests.par, Lv = 1, lev = 0) violates the standing hypothesis hlev (lev + 1 < Lv), so nothing in the PR or the pool shows the hypotheses jointly satisfiable with an actually active copy. They are: on the Lv = 2 variant { par with Lv := 2 }, copy 0 is active at round 0 and, after a slot round at round 0, retired at round 1, and active_interval with T = 2 forces b = 1. Adding this instance (as P0198's reviewers did on a Lv = 2 variant of P0181's instance) would document non-vacuity. Test coverage only; the statements are correct.
Author (round 1): [fixed] Added Pool/P0215/Tests.lean with the suggested instance parL = { par with Lv := 2 }. hD_parL, hLv_parL and hlev_parL show the hypotheses hold. active0: sampled copy 0 is active at round 0. not_active1: after a slot round 0, rule (b″) retires it, so it is not active at round 1. window_eq_one: active_interval with T = 2 gives a window that is exactly [0, 1) (b = 1). presAct0 instantiates presAct_iff.
Reviewer A (round 1): resolved — Tests.lean adds parL = {par with Lv := 2}. hD/hLv/hlev_parL discharge the hypotheses. active0 shows a genuinely active copy, and not_active1 shows retirement after a slot round. window_eq_one uses active_interval non-trivially to force b = 1, and presAct0 instantiates presAct_iff. All compile per the gate.
Reviewer B (round 1): resolved — Tests.lean (in the gate report, checked in my workspace) adds parL = { par with Lv := 2 } with hD_parL, hLv_parL, hlev_parL; active0 (copy 0 active at round 0), not_active1 (retired after a slot round 0), window_eq_one (active_interval with T = 2 gives b = 1, so the window is exactly [0, 1)), and presAct0 (presAct_iff instantiated). This is the non-degenerate positive control I asked for.
Reviewer C (round 1): resolved — Tests.lean now has parL = { par with Lv := 2 } with hD_parL, hLv_parL, hlev_parL (the hypotheses hold), active0 (an actually active copy), not_active1 (retirement after a slot round), window_eq_one (active_interval at T = 2 gives exactly b = 1, a non-trivial window), and presAct0 (presAct_iff instantiated). All are in the gate report and kernel-checked. This also agrees with my own scratch check on P0201's instance.

### Issue B2 (reviewer B, severity minor)
Location: PR files (no Tests.lean) / Pool.P0215.active_interval, presAct_iff (carried over from step 1)
Problem: No positive control instantiates the main theorems, and the pool's only P0194 instance (Pool.P0194.Tests.par, Lv = 1, lev = 0) violates hlev (lev + 1 < Lv), so the PR does not document that its standing hypotheses are jointly satisfiable with an actually active copy. They are: on { par with Lv := 2 }, copy 0 is active at round 0 and, after a slot round at 0, retired at round 1; active_interval with T = 2 then forces b = 1 (checked in my scratch). Adding this instance, or a sentence in the limitations noting the regime excludes P0194's Lv = 1 test instance, would fix it. Test coverage/documentation only.
Author (round 1): [fixed] Same fix as B1: Tests.lean instantiates active_interval and presAct_iff on the Lv = 2 variant with an actually active copy. The limitations also say that P0194's Lv = 1 instance is excluded.
Reviewer A (round 1): resolved — Same fix as B1. Non-vacuity is documented with an actually active and later retired copy, and the excluded Lv = 1 instance is noted.
Reviewer B (round 1): resolved — Same fix as B1: the main theorems are instantiated with an actually active copy under the standing hypotheses, and the regime's exclusion of P0194's Lv = 1 instance is stated in the title (and, per the author, in the limitations).
Reviewer C (round 1): resolved — Same revision as B1: positive controls on the Lv = 2 variant, and the limitations note the Lv = 1 exclusion.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, Main results bullet for presAct_iff
Problem: presAct_iff also assumes 0 < D, 0 < Lv and lev + 1 < Lv (gate report), but the bullet states it without hypotheses; only active_interval's bullet lists them. The title also omits the regime. Not a mathematical defect (the hypotheses are the standard regime of P0206/P0201), but the description should name them for presAct_iff.
Author (round 1): [fixed] The presAct_iff bullet now states its hypotheses (0 < D, 0 < Lv, lev + 1 < Lv), and the title states the regime.
Reviewer A (round 1): resolved — The presAct_iff bullet now names 0 < D, 0 < Lv, lev + 1 < Lv (author's answer), and the title states the regime (visible in the header).
Reviewer B (round 1): resolved — The author reports that the presAct_iff bullet now names 0 < D, 0 < Lv, lev + 1 < Lv, matching the gate report, and the title states the regime (confirmed in the discussion header). I cannot read PR.md in my workspace, so the bullet text rests on the author's specific account.
Reviewer C (round 1): resolved — My issue. The title now states the regime, and per the author the presAct_iff bullet names 0 < D, 0 < Lv, lev + 1 < Lv, as in the gate-printed statement. The documentation gap is closed.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and mean what they say: on P0194's per-thread process, an active copy's active rounds form the interval [E x, b), and P0186's PresAct is equivalent to being active at every round of [s, s'). They are not vacuous: Tests.lean exhibits an actually active copy that is later retired, with b forced to 1. The regime (0 < D, 0 < Lv, lev + 1 < Lv, so Lv ≥ 2) is now stated in the title and limitations. All issues are documentation or test coverage, and each was fixed by the revision.
- Reviewer B: accept — The Lean correctly proves P0198's active-interval facts for P0194's per-thread process (retirement permanence re-proved for dzUpd) and a correct bridge presAct_iff to P0186's PresAct on the same run (via pool_pools_eq). The new Tests.lean shows the standing hypotheses are jointly satisfiable with an actually active copy whose window is exactly [0, 1). The title and description now state the regime 0 < D, 0 < Lv, lev + 1 < Lv. All issues were documentation or test coverage and are fixed; no evidence of a defect exists.
- Reviewer C: accept — The Lean states exactly the intended pathwise facts for P0194's dzRun-based pool under P0065's level regime: retirement is permanent; a copy active before T is active exactly on [E x, b) with E x ≤ b ≤ T; and P0186's PresAct equals 'active on every round of [s, s')'. The hypotheses are now shown satisfiable by a non-degenerate instance in Tests.lean (active copy, retirement, b = 1 forced), and the title and limitations state the regime. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands