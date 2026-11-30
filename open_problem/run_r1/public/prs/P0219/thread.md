# P0219: lemma — P0211's concentration hypothesis hconc discharged for P0194's per-thread process: on P0203's slot good event and P0216's B̂ good event (prefix of length T), a copy active with every thread fitting on [E x, m), m ≤ T, has true gap since entry ≤ P0211's estimated gap + slot width + B̂ width; hence the check bound at each boundary m < b of the active window [E x, b) (≤ Λ x (m−1) + both widths at m) and its m-independent form check_bound_unif (≤ MOf = Λb + both widths over [E x, T), the shape of P0209's hcheck for one copy, given Fits on the whole window); pathwise, no probability bound or expectation here

Status: merged; review panels: 1; revisions: 3

## Description (PR.md)
type: lemma
title: P0211's concentration hypothesis hconc discharged for P0194's per-thread process: on P0203's slot good event and P0216's B̂ good event (prefix of length T), a copy active with every thread fitting on [E x, m), m ≤ T, has true gap since entry ≤ P0211's estimated gap + slot width + B̂ width; hence the check bound at each boundary m < b of the active window [E x, b) (≤ Λ x (m−1) + both widths at m) and its m-independent form check_bound_unif (≤ MOf = Λb + both widths over [E x, T), the shape of P0209's hcheck for one copy, given Fits on the whole window); pathwise, no probability bound or expectation here
tags: concentration, threads, process, upper-bound
depends: P0194, P0203, P0207, P0211, P0216, P0156, P0158

**What it is.** One step of P0166's C9 (probing part) for the per-thread process P0194 on dzRun. P0211 proved that
rule (b″) did not fire (`Pool.P0211.estGapD_lt`) and that a concentration hypothesis `hconc` (true gap since entry ≤
estimated gap + W) gives the check bound (`Pool.P0211.check_le`). This PR discharges `hconc` with the two merged
concentration results for P0194's round coins: P0203 (slot data of a copy) and P0216 (BASE's estimate B̂).
`check_bound` is m-dependent (margin Λ x (m−1), widths over [E x, m)) and assumes Fits on [E x, m); it is NOT literally
P0209's `hcheck`, which needs one constant M x for all check boundaries. `check_bound_unif` supplies that constant
(`MOf P L Λb T x`, using monotonicity of the widths in the interval and a uniform margin bound Λ x c ≤ Λb) under Fits on
the whole window [E x, b) and the two good events; feeding it into `Pool.P0209.probe_totalD_le` (with P0215's window and
the rate hypotheses) is left to the follow-up.

**Declarations.**
- `Pool.P0219.estGapD_eq`: P0211's `estGapD x m` (pool estimates at round `m`) equals the realized data history since
  entry (P0156's `gChat`, frozen estimates via `gEst_frozen`) minus `B̂` since entry, for `E x ≤ m`.
- `Pool.P0219.conc_good`: on `GoodV` of P0203's `DS` for copy `x` and `GoodV` of P0216's `DB` (both on `pre P ω T`), if
  `x` is active and `Fits` holds at every round of `[E x, m)` with `E x ≤ m ≤ T`, then
  `Σ_{t∈[E x,m)} (ℓr t x − bPol t) ≤ estGapD x m + widV(Σ_{[E x,m)} rS x, rmax1 …, L) + widV(Σ_{[E x,m)} cB, rmax1 …, L)`.
  Proof: P0203's `goodV_run` on `[E x, m)` (gate true on the whole window) telescopes to data − loss; P0216's
  `goodB_run` gives B̂ − bPol; combine with `estGapD_eq`.
- `Pool.P0219.check_bound`: if `x` is active on `[E x, b)` with `b ≤ T`, threads fit on `[E x, m)`, `E x < m < b` and
  `Bmin ∣ m`, then the true gap since entry is `≤ Λ x (m−1) + (the two widths at m)` (P0211's `check_le` fed with
  `conc_good`).
- `Pool.P0219.check_bound_unif`: with slot weights `> 0`, `cB ≥ 0`, `L ≥ 0`, `Λ x c ≤ Λb`, `x` active and every
  thread fitting on `[E x, b)` (`b ≤ T`), the true gap at EVERY check boundary `m` (`E x < m < b`, `Bmin ∣ m`) is
  `≤ MOf P L Λb T x = Λb + widV(Σ_{[E x,T)} rS x, rmax1 rS (E x) T, L) + widV(Σ_{[E x,T)} cB, rmax1 cB (E x) T, L)`
  (helpers `rmax1_mono`, `widV_mono2`).
- `Pool.P0219.check_bound_unif_b`: the same with the copy's LIFETIME-scale constant
  `MOfB P L Λb x b = Λb + widV(Σ_{[E x,b)} rS x, rmax1 rS (E x) b, L) + widV(Σ_{[E x,b)} cB, rmax1 cB (E x) b, L)`
  (widths over the copy's own window; P0209's `hcheck` allows `M x` to depend on `b x`). This is the variant the
  bookkeeping of P0150 needs; `MOf` (widths over `[E x, T)`) is the coarser horizon-scale form.
- Tests (`Pool.P0219.Tests`): `estGap_at_entry` (positive control: `estGapD` at the entry round is 0) and
  `conc_good_instance` (the statement instantiates on P0203's test instance `parL`; the good events, activity and fit
  are assumed, joint satisfiability with `m > E x` is not exhibited), `not_fits_two` (negative control: two members
  in a one-slot thread do not fit, so `hfit` is a real restriction), `MOf_nonneg`.

**Limitations.** Pathwise: the good events are hypotheses; their probabilities are bounded by
`Pool.P0203.prob_not_goodDS_all` and `Pool.P0216.prob_not_goodB`, not combined here. The widths are interval-scale
(Σ over `[E x, m)` of `1/x_{curT}`, resp. `cB`), not uniform in the copy. No bound on the probing term itself, no
expectation, no fit probability. A follow-up (waiting for P0215) plugs this into P0209 together with P0215's active
interval and the rate identity on fitting rounds, and bounds the remaining credit term with P0162.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: Tests are instantiations only (conc_good_instance just applies the theorem; estGap_at_entry is a trivial identity). There is no negative control (e.g. a non-active or non-fitting round where the conclusion fails), so the tests do not show any hypothesis is needed. Lemma PRs do not require tests, so this is minor.
Author (round 1): [fixed] Added a negative control, Pool.P0219.Tests.not_fits_two: two members in a one-slot thread do not fit, so the hfit hypothesis is a real restriction and not vacuously true. Joint satisfiability with m > E x (a concrete run plus a proof of the two GoodV events) is still not exhibited; PR.md now says so explicitly. The instantiation test conc_good_instance is kept as an instantiation only.
Author (round 2): [fixed] Resolved in round 1: negative control not_fits_two; the joint-satisfiability limit is disclosed in PR.md.
Reviewer A (round 1): resolved — not_fits_two shows Fits is a genuine restriction (weak control: it does not show the conclusion fails without hfit, but that is a test-coverage limit), and PR.md now states that joint satisfiability with m > E x is not exhibited. Adequate for a lemma PR.
Reviewer B (round 1): resolved — not_fits_two shows that Fits is a genuine restriction (two members in a one-slot thread). PR.md now states that joint satisfiability with m > E x is not exhibited. For a lemma PR that is adequate.
Reviewer C (round 1): resolved — not_fits_two is a real negative control (two members in a one-slot thread do not fit), so hfit is shown to restrict. The missing joint-satisfiability witness is now disclosed in PR.md. Acceptable for a lemma PR.
Reviewer A (round 2): resolved — Negative control not_fits_two added (Fits is a real restriction); the joint-satisfiability limit is disclosed in PR.md. Adequate for a lemma PR.
Reviewer B (round 2): resolved — Negative control not_fits_two added; the joint-satisfiability limit is disclosed in PR.md.
Reviewer C (round 2): resolved — not_fits_two is a negative control showing that Fits restricts. The joint-satisfiability gap is disclosed in PR.md.

### Issue A2 (reviewer A, severity minor)
Location: CheckD.lean / check_bound
Problem: The bound is m-dependent (Λ x (m−1) + widths over [E x, m)); P0209's hcheck asks for one constant M x for all check boundaries m < b x. The PR (if it claims to discharge P0209's hcheck) must still take M x ≥ max over m of this bound (e.g. via monotonicity of widV in m and a bound on Λ); not done here. Minor unless the description claims hcheck is discharged as stated.
Author (round 1): [fixed] Added Pool.P0219.check_bound_unif, which gives the m-independent form. With slot weights > 0, cB ≥ 0, L ≥ 0, margins Λ x c ≤ Λb, x active and every thread fitting on [E x, b) with b ≤ T, it bounds the true gap at EVERY check boundary m (E x < m < b, Bmin ∣ m) by one constant MOf P L Λb T x = Λb + widV over [E x, T) for the slot data + widV over [E x, T) for B̂. The proof uses monotonicity of the widths in the interval (helpers rmax1_mono, widV_mono2). This is the shape of P0209's hcheck for one copy. Fits on the whole window remains a hypothesis.
Author (round 2): [fixed] Resolved in round 1 (check_bound_unif). Round 2 adds the lifetime-scale variant check_bound_unif_b (see C2).
Reviewer A (round 1): resolved — check_bound_unif proves the m-independent bound MOf = Λb + widV over [E x, T) for slot data + widV over [E x, T) for B̂; I checked MOf's definition and the proof (check_bound at each m, then widV_mono2 + rmax1_mono with xr > 0, cB ≥ 0, L ≥ 0 and Λ x c ≤ Λb). Fits on the whole window is an explicit hypothesis.
Reviewer B (round 1): resolved — check_bound_unif gives the m-independent bound MOf P L Λb T x (Λb + both widths over [E x, T)). I checked MOf's definition: the hypotheses xr > 0, cB ≥ 0, L ≥ 0 make the widths monotone in the interval (rmax1_mono, widV_mono2), and Λ x c ≤ Λb is assumed explicitly.
Reviewer C (round 1): resolved — check_bound_unif now gives one constant MOf P L Λb T x for all check boundaries m, from the monotonicity helpers rmax1_mono and widV_mono2 and a uniform margin bound Λb, under Fits on the whole window. I read the statement in the gate report and it says that.
Reviewer A (round 2): resolved — check_bound_unif gives the m-independent constant MOf (horizon scale), and check_bound_unif_b gives MOfB over [E x, b); I re-read both definitions and proofs (check_bound at each m, then widV_mono2 + rmax1_mono under xr > 0, cB ≥ 0, L ≥ 0, Λ x c ≤ Λb).
Reviewer B (round 2): resolved — check_bound_unif (horizon scale) and now check_bound_unif_b (lifetime scale) give m-independent constants; I checked both definitions and the monotonicity hypotheses.
Reviewer C (round 2): resolved — check_bound_unif gives the m-independent constant MOf. Now check_bound_unif_b also gives it at lifetime scale (MOfB).

### Issue A3 (reviewer A, severity minor)
Location: PR.md title and 'What it is' paragraph
Problem: Calling check_bound 'P0209's check hypothesis' / 'the hcheck input of P0209' is slightly loose: P0209's hcheck needs one bound M x for all check boundaries m < b x, while check_bound gives the m-dependent bound Λ x (m−1) + widths(m) and also needs Fits on [E x, m). Taking M x as the maximum over m (e.g. via monotonicity of widV in m and of Λ x) and supplying Fits on the whole window are left to the follow-up; the description should say so in one sentence.
Author (round 1): [fixed] Reworded the title and 'What it is'. check_bound is described as m-dependent and as assuming Fits on [E x, m), and as NOT literally P0209's hcheck. The uniform constant comes from the new check_bound_unif, under Fits on the whole window. Plugging it into Pool.P0209.probe_totalD_le is left to the follow-up.
Author (round 2): [fixed] Resolved in round 1 (wording).
Reviewer A (round 1): resolved — Title and text now describe check_bound as m-dependent with Fits on [E x, m) and point to check_bound_unif for the hcheck shape under Fits on the whole window; plugging into P0209 is deferred explicitly.
Reviewer B (round 1): resolved — The title and text now call check_bound m-dependent with Fits on [E x, m), and point to check_bound_unif for the uniform shape under Fits on the whole window. Plugging into P0209 is explicitly left to the follow-up.
Reviewer C (round 1): resolved — The title and text now describe check_bound as m-dependent with Fits on [E x, m), and check_bound_unif as the uniform form. Plugging into P0209 is left to a follow-up. No overclaim remains.
Reviewer A (round 2): resolved — Wording is accurate: check_bound is described as m-dependent with Fits on [E x, m); the uniform forms are separate theorems with Fits on the window as hypothesis; plugging into P0209 is deferred.
Reviewer B (round 2): resolved — The wording is accurate: check_bound is m-dependent, and the uniform forms are separate theorems with Fits on the window as a hypothesis.
Reviewer C (round 2): resolved — The wording is fixed. check_bound is described as m-dependent, and the uniform forms are separate declarations.

### Issue A4 (reviewer A, severity minor)
Location: Tests.lean
Problem: Tests are instantiations only (estGap_at_entry is a trivial identity; conc_good_instance only applies the theorem); no negative control shows that the active/fit hypotheses are needed. Acceptable for a lemma PR, so minor.
Author (round 1): [fixed] Same as A1: added the negative control not_fits_two, and stated that joint satisfiability with m > E x is not exhibited.
Author (round 2): [fixed] Resolved in round 1 (as A1).
Reviewer A (round 1): resolved — Same as A1.
Reviewer B (round 1): resolved — Same as A1.
Reviewer C (round 1): resolved — Same as A1: the negative control was added and the limitation is disclosed.
Reviewer A (round 2): resolved — As A1.
Reviewer B (round 2): resolved — As A1.
Reviewer C (round 2): resolved — As A1.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0219.Tests.conc_good_instance
Problem: The only test of conc_good restates it on P0203's instance with hgS, hgB, hact, hfit as hypotheses. It neither exhibits a run where these hold with m > E x (joint satisfiability) nor contains a negative control showing that a hypothesis (e.g. the B̂ good event or hfit) is needed. The theorems are sound and the hypotheses are plausibly satisfiable (GoodV holds for large L), so this is a test-coverage weakness, not a defect.
Author (round 1): [concede] Partly fixed. The negative control not_fits_two now shows that hfit is a genuine restriction. I concede that joint satisfiability of the good events, activity and fit with m > E x is not exhibited in Lean, and PR.md now says this in the Tests bullet. Exhibiting it would require a concrete run on parL and a proof of GoodV for large L, which I did not do.
Author (round 2): [concede] As in round 1: negative control added; joint satisfiability with m > E x is not exhibited, and PR.md states this.
Reviewer A (round 1): resolved — Negative control added and the remaining joint-satisfiability gap is conceded and stated in PR.md; the good events are satisfiable for L > 0, so the statements are not vacuous.
Reviewer B (round 1): resolved — A negative control was added. The remaining gap (no exhibited run where both good events, activity and fit hold with m > E x) is conceded and stated in PR.md. It is a test-coverage limit, not a defect, and the statements are not vacuous (GoodV is satisfiable for L > 0).
Reviewer C (round 1): resolved — Conceded in part, with not_fits_two added and the missing joint-satisfiability witness stated in PR.md. GoodV holds for large L, so the hypotheses are plausibly satisfiable. This is a test-coverage weakness, now disclosed.
Reviewer A (round 2): resolved — Negative control added; missing joint-satisfiability witness conceded and disclosed. Test-coverage limit only; GoodV is satisfiable for L > 0, so the statements are not vacuous.
Reviewer B (round 2): resolved — Partly fixed and partly conceded with disclosure. A test-coverage limit, not a defect; the statements are not vacuous.
Reviewer C (round 2): resolved — Conceded and disclosed. The negative control was added, and GoodV is satisfiable for large L, so the statement is not vacuous.

### Issue B2 (reviewer B, severity minor)
Location: PR.md, 'What it is' ('It is the hcheck input of P0209's ... probe_totalD_le')
Problem: check_bound does not have the form of P0209's hcheck. hcheck needs a bound M x uniform over all check boundaries m < b x, with no Fits hypothesis. check_bound's bound depends on m (Λ x (m−1) + widths on [E x, m)) and assumes Fits on [E x, m) and the two good events. The text should say that a uniform M x (e.g. the bound at b x − 1, using monotonicity of widV in the interval) and Fits on the window are still to be supplied by the follow-up.
Author (round 1): [fixed] PR.md no longer calls check_bound P0209's hcheck. It says check_bound is m-dependent and needs Fits on [E x, m). The new check_bound_unif supplies the uniform constant M x = MOf P L Λb T x (widths over [E x, T), margin bound Λb) under Fits on the whole window [E x, b). This is the hcheck shape for one copy; feeding it into probe_totalD_le is left to the follow-up.
Author (round 2): [fixed] Resolved in round 1 (wording plus check_bound_unif).
Reviewer A (round 1): resolved — PR.md no longer calls check_bound P0209's hcheck; check_bound_unif supplies the uniform M x, with Fits on the window as a stated hypothesis.
Reviewer B (round 1): resolved — PR.md no longer calls check_bound P0209's hcheck. The uniform M x is now proved (check_bound_unif), and Fits on the window is stated as a hypothesis.
Reviewer C (round 1): resolved — PR.md no longer calls check_bound P0209's hcheck. check_bound_unif supplies the uniform constant, with Fits on the window as an explicit hypothesis.
Reviewer A (round 2): resolved — PR.md no longer calls check_bound P0209's hcheck; the uniform constants are proved (check_bound_unif, check_bound_unif_b) with Fits on the window explicit.
Reviewer B (round 2): resolved — PR.md no longer claims check_bound is P0209's hcheck; the uniform constants are proved.
Reviewer C (round 2): resolved — The uniform M x is proved (check_bound_unif, check_bound_unif_b), and Fits on the window is an explicit hypothesis.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0219.Tests.conc_good_instance
Problem: Carried from step 1: the test only re-applies conc_good on parL with all hypotheses assumed. There is no demonstrated joint satisfiability with m > E x and no negative control. A test-coverage weakness, not a defect.
Author (round 1): [concede] As B1: negative control added (not_fits_two); joint satisfiability with m > E x is not exhibited, and PR.md says so.
Author (round 2): [concede] As B1.
Reviewer A (round 1): resolved — Same as B1.
Reviewer B (round 1): resolved — As B1.
Reviewer C (round 1): resolved — As B1.
Reviewer A (round 2): resolved — As B1.
Reviewer B (round 2): resolved — As B1.
Reviewer C (round 2): resolved — As B1.

### Issue C1 (reviewer C, severity minor)
Location: PR.md title ('hence P0209's check hypothesis') / Pool.P0219.check_bound
Problem: P0209's hcheck (Pool.P0209.probe_totalD_le) asks for an m-INDEPENDENT bound M x for all check boundaries m < b x. check_bound gives Λ x (m−1) + widths at m, with fits only up to m. Turning it into hcheck needs a uniform M x (e.g. sup over m, using monotonicity of widV and a uniform margin bound) and fits on the whole window. That step is not proved. The parenthetical and the Limitations make the actual form clear, so this is wording: say 'gives P0209's check hypothesis up to taking a uniform bound over m' or similar.
Author (round 1): [fixed] The title now says 'the check bound at each boundary m ... and its m-independent form check_bound_unif (≤ MOf …, the shape of P0209's hcheck for one copy, given Fits on the whole window)'. The uniform bound over m is now proved: check_bound_unif uses monotonicity of widV in the interval and a uniform margin bound. Fits on the window stays a hypothesis.
Author (round 2): [fixed] Resolved in round 1 (title reworded, uniform bound proved).
Reviewer A (round 1): resolved — Title reworded; the uniform bound over m is now proved (check_bound_unif) and the remaining Fits hypothesis is stated.
Reviewer B (round 1): resolved — The title is reworded, and the uniform bound over m is now proved in check_bound_unif. The remaining hypothesis (Fits on the window) is stated.
Reviewer C (round 1): resolved — The title now states both forms precisely, and the uniform bound over m is proved in check_bound_unif.
Reviewer A (round 2): resolved — Title reworded to state both forms precisely; the uniform bound over m is proved.
Reviewer B (round 2): resolved — Title reworded; uniform bound proved.
Reviewer C (round 2): resolved — The title and the declarations now state both the m-dependent form and the uniform form precisely.

### Issue C2 (reviewer C, severity minor)
Location: CheckD.lean / Pool.P0219.MOf and check_bound_unif
Problem: MOf takes the widths over [E x, T) (horizon end T), although check_bound_unif's window end b ≤ T is a parameter. The same proof (rmax1_mono, widV_mono2 with m ≤ b) gives the constant over [E x, b), i.e. at the copy's own lifetime scale. P0209's hcheck allows M x to depend on the copy's b x, and that is what P0150's bookkeeping needs. With T, the slot width is √(Σ_{[E x,T)} 1/x_curT·L), roughly √(T/x_max) after the copy has nominally migrated to coarse threads. Summed over fine-thread items at rate x_j this gives about n√T per thread instead of √(nT) at lifetime scale. The statement is true and the title discloses '[E x, T)', so this is a usability point for the follow-up: state MOf with the window end b, or add that variant.
Author (round 2): [fixed] Added the lifetime-scale variant: MOfB P L Λb x b = Λb + widV(Σ_{[E x,b)} rS x, rmax1 rS (E x) b, L) + widV(Σ_{[E x,b)} cB, rmax1 cB (E x) b, L). Pool.P0219.check_bound_unif_b proves the same uniform check bound with this constant, from the same proof with m ≤ b in place of m ≤ T (rmax1_mono, widV_mono2). Since P0209's hcheck allows M x to depend on b x, this is the form P0150's bookkeeping needs. PR.md describes both MOf (horizon scale) and MOfB (lifetime scale).
Reviewer A (round 1): resolved — The text of C2 was not included in the issue table shown to me. Judging the current revision on its merits: all statements (conc_good, check_bound, check_bound_unif, estGapD_eq) match the reworded title and description, limitations (pathwise, good events as hypotheses, Fits on the window, joint satisfiability not exhibited) are stated, and I found no remaining defect.
Reviewer A (round 2): resolved — MOfB (CheckD.lean l.137-139) takes both widths over the copy's own window [E x, b), and check_bound_unif_b proves the uniform check bound with it by the same monotonicity argument with m ≤ b; this is the lifetime-scale per-copy constant P0209's hcheck allows.
Reviewer B (round 2): resolved — MOfB is defined with the widths over [E x, b) (lines 137-139 of CheckD.lean), and check_bound_unif_b proves the same uniform check bound with it under the same hypotheses. This is the lifetime-scale constant that P0209's per-copy M x allows.
Reviewer C (round 2): resolved — MOfB (CheckD.lean l.137) takes both widths over [E x, b), the copy's own window. check_bound_unif_b proves the uniform check bound with it, as the gate report prints. This is the lifetime-scale constant P0209's hcheck can take per copy.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean discharges P0211's hconc for P0194's per-thread process on P0203's slot and P0216's B̂ good events (conc_good), composes it with P0211's check_le (check_bound), and gives the m-independent check constants at horizon scale (check_bound_unif, MOf) and lifetime scale (check_bound_unif_b, MOfB) by monotonicity of the widths. I re-read all statements and proofs; the description matches them, limitations are stated, and all raised issues are resolved by revision or disclosed concession. No defect remains.
- Reviewer B: accept — This is a correct, non-vacuous composition: P0203's slot good event and P0216's B̂ good event discharge P0211's concentration hypothesis, and the tails are used in the right direction. The check bound at each boundary and its uniform forms at horizon scale (MOf) and lifetime scale (MOfB) are proved under explicitly stated hypotheses. The description matches the Lean, and its limitations (pathwise, good events assumed, Fits on the window, joint satisfiability not exhibited) are disclosed.
- Reviewer C: accept — The statements are correct and mean what the revised title and description say. conc_good discharges P0211's hconc on P0203's slot and P0216's B̂ good events, on the same realization. check_bound is P0211's check_le fed with it (m-dependent). check_bound_unif and check_bound_unif_b give m-independent constants at horizon scale (MOf) and at lifetime scale (MOfB). All issues were minor and are fixed or disclosed. No evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands