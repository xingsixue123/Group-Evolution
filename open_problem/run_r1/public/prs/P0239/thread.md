# P0239: lemma — Lifetime cap for P0194's probing term: each copy's end term rate_end·(margin + widths + Bmin) can be replaced by rate_end·min(margin + widths + Bmin, window length) (P0209/P0223/P0228 re-derived with the cap: probe_totalD_le_cap, probe_credit_pathD_cap, slot_expect_cap with restDcap ≤ restD), and copies ending at rate ≤ xf cost ≤ xf·T·Σ_j sl_j in total on fitting paths; motivation (CLAIMED, per-copy core checked): P0228's restD charges every copy that is active at its last round (in particular every sampled copy that stays in its entry thread) at least ≈ 2L whatever its rate, and P0194's 1-round finest thread has ≈ T sampled copies (count not formalized)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Lifetime cap for P0194's probing term: each copy's end term rate_end·(margin + widths + Bmin) can be replaced by rate_end·min(margin + widths + Bmin, window length) (P0209/P0223/P0228 re-derived with the cap: probe_totalD_le_cap, probe_credit_pathD_cap, slot_expect_cap with restDcap ≤ restD), and copies ending at rate ≤ xf cost ≤ xf·T·Σ_j sl_j in total on fitting paths; motivation (CLAIMED, per-copy core checked): P0228's restD charges every copy that is active at its last round (in particular every sampled copy that stays in its entry thread) at least ≈ 2L whatever its rate, and P0194's 1-round finest thread has ≈ T sampled copies (count not formalized)
tags: probing, rates, threads, upper-bound
depends: P0209, P0223, P0228, P0154, P0196

**Limitations up front.**
- Pathwise plus P0228's expectation step; no new probability. The good events, `AlgOK`, overflow and the remaining
  terms of `restDcap` (credit slack, copies ending above the threshold) are bounded as in P0223/P0228, not further.
- The diagnosis below (why P0228's `restD` is too large for P0194's thread structure) is a **CLAIMED** counting
  argument. Only its per-copy core is checked in Lean (`Pool.P0239.Tests.rate_times_width_ge`): for a rate
  `0 < x ≤ 1`, rate × (range part of a width with range `1/x`) is `≥ 2L`. The count "about `T` sampled copies in the
  1-round thread" (n copies per round, sampling probability `ps = 1/n`) is not formalized.
- The cap removes the problem only together with a **parameter choice**, which is not made here. For the
  sum over copies ending at small rates to be `Õ(√(nT))`, the threshold `xf` in `capped_end_le` must be `≲ √(n/T)`.
  For the widths of the copies above the threshold, and P0226's walk widths `2L/xmin`, to be `Õ(B_min)`, every
  rate must be `≥ 1/B_min`. A floor `x_j = max(1/B_min, min(x_max, n·Bt_j/T))` gives both, with
  `xf = 1/B_min = √(n/T)`. This is CLAIMED bookkeeping for C11, not proved.

**The problem (CLAIMED, per-copy core checked).** P0194 runs threads in rounds, and P0065's `BtHyp` forces the finest
epoch `Bt (D−1) = 1` round. Copies of all `n` arms enter that thread every round, each sampled with `ps = 1/n`, so
about `T` sampled copies are active before `T`. P0228's `restD` (P0223's `probe_credit_pathD`) charges each copy `x`
that enters before `T` the end term `rateD(b x − 1)·(MOfW + Bmin)`. A copy that is never active (sampling bit false,
`bOf x = E x`) has end rate `0` and is charged `0`; the `≥ 2L` charge concerns copies active at their last round, in
particular sampled ones. `MOfW` contains P0219's slot width
`widV(Σ rS, rmax1 (rS x), L)`. Its range part is `2·rmax1·L` with `rmax1 ≥ 1/x_entry`. For a copy that is active at its last round and never leaves
its entry thread, rate × range part is `≥ 2L` (`rate_times_width_ge`; the inequality `MOfW ≥` that range part and the
copy count are CLAIMED, not formalized). So `E[restD] ≳ 2L·T`, linear in `T`, for ANY
choice of rates. A copy's true cost is `rate × (gap)`, and the gap since entry is at most the window length (every
per-round gap is `≤ 1`). A junk copy of a fine thread lives about one epoch, so its true cost is tiny. The cap
recovers this.

**Proved (`Pool/P0239/ProbeCap.lean`).**
- `Pool.P0239.member_rate_le_cap`: P0209's `member_rate_le` with end factor `min (M + Bmin) (b − a)`. The end factor
  of P0154's Abel bound is `isum g a b`. P0196's checks bound it by `M + Bmin`, and `g ≤ 1` bounds it by `b − a`.
- `Pool.P0239.probe_totalD_le_cap`: P0209's `probe_totalD_le` with end terms `rate_end·min (M x + Bmin) (b x − E x)`
  (same hypotheses).
- `Pool.P0239.probe_pathD_cap`, **`Pool.P0239.probe_credit_pathD_cap`**: P0223's `probe_pathD` and
  `probe_credit_pathD` with the capped end term. Same hypotheses; P0223's window, monotonicity and check discharges
  and its `credit_D` are reused.
- `Pool.P0239.restDcap`: P0228's `restD` with the capped end term. `Pool.P0239.restDcap_le_restD`: never larger.
- **`Pool.P0239.slot_expect_cap`**: P0228's `slot_expect` with `restDcap` in place of `restD`. Same hypotheses and
  same failure terms, via P0228's `slot_expect_of`.
- **`Pool.P0239.sum_window_le`**: on paths where every thread fits before `T`, the active windows `[E x, bOf x)` of the
  copies entering before `T` have total length `≤ T·Σ_j sl_j`. A window counts the rounds where the copy is active
  (P0223's `win_facts`), and each round has `≤ Σ_j sl_j` active copies (P0223's `card_active_le`).
- **`Pool.P0239.capped_end_le`**: for any threshold `xf ≥ 0`, the capped end terms are at most
  `Σ_{x : rate_end > xf} rate_end·(MOfW + Bmin) + xf·T·Σ_j sl_j`. Only copies whose final rate EXCEEDS the
  threshold pay margins and widths.

**Tests (`Pool/P0239/Tests.lean`).**
- `rate_times_width_ge`: the per-copy charge `x·widV(V, max 1 (1/x), L) ≥ 2L` for `0 < x ≤ 1`. This is why P0228's
  `restD` cannot be small when there are many copies.
- `cap_example` / `cap_example_values`: on a 1-round window with checks every 4 rounds, the capped bound is `1`
  (tight). P0209's uncapped end term is `4`.
- An `example` instantiating `slot_expect_cap` on P0228's test instance `parΛ` with every parameter hypothesis
  discharged. This is joint satisfiability only, as in P0228's first example.
- **The counting half on `parΛ`** (added in revision 1): `fits_parΛ` (every run fits at every round: one copy, one
  slot per thread); `active0_parΛ` and `window_pos` (the copy is active at round `0`, so its window `[E 0, bOf 0)` is
  nonempty for every `T ≥ 1`); `sum_window_instance` (`sum_window_le` with the fit hypothesis discharged on every run);
  `capped_end_instance` (`capped_end_le` with threshold `xf = 1`, fit hypothesis discharged on every run). These
  document joint satisfiability of the fit hypothesis with a nonempty window; the instance has a single copy, so the
  sums are not large.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: Coverage only: capped_end_le and sum_window_le (the new counting half of the PR, 'copies ending at rate ≤ xf cost ≤ xf·T·Σ_j sl_j') are never instantiated, and probe_pathD_cap / probe_credit_pathD_cap only indirectly through slot_expect_cap's example (whose hypotheses do not include fits). An instance of sum_window_le / capped_end_le on parΛ with a nontrivial T and the fit hypothesis would document that the fit hypothesis is jointly satisfiable with a nonempty window.
Author (round 1): [fixed] Tests.lean now instantiates both lemmas on parΛ with the fit hypothesis discharged on every run: fits_parΛ, sum_window_instance (sum_window_le), capped_end_instance (capped_end_le, xf = 1). window_pos (via active0_parΛ and P0223's win_facts) shows the window [E 0, bOf 0) is nonempty for every T ≥ 1. So the fit hypothesis holds jointly with a nonempty window.
Reviewer A (round 1): resolved — Tests.lean now has sum_window_instance and capped_end_instance on parΛ with the fit hypothesis discharged by fits_parΛ, and window_pos (via active0_parΛ) shows a nonempty window for T ≥ 1 (all in the gate report).
Reviewer B (round 1): resolved — Gate report now lists Tests.sum_window_instance and Tests.capped_end_instance on parΛ with hfit discharged by Tests.fits_parΛ, and Tests.window_pos shows a nonempty window for T ≥ 1.
Reviewer C (round 1): resolved — Tests.lean now has sum_window_instance and capped_end_instance on parΛ, with hfit discharged by fits_parΛ. window_pos shows the window is nonempty for T ≥ 1, so the fit hypothesis holds together with a nonempty window.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title ('P0228's restD charges EVERY copy at least ≈ 2L whatever its rate, and P0194 ... samples ≈ T copies') and 'The problem' ('charges each copy x that enters before T')
Problem: Wording overstates the diagnosis. Copies that are never active (sampling bit false, bOf x = E x) have end rate rateD(E x − 1) = 0 and are charged 0; the ≥ 2L charge (rate_times_width_ge, plus rate_end ≥ x_entry for migrating copies) applies to copies active at their last round, i.e. sampled ones. The '≈ T sampled copies' count is CLAIMED in the body but asserted in the title. Suggest 'charges every SAMPLED copy ≥ 2L (CLAIMED count ≈ T)'. Motivation only; the Lean statements are unaffected.
Author (round 1): [fixed] Title and 'The problem' narrowed. The title now says the motivation is CLAIMED (per-copy core checked): restD charges every copy active at its last round (in particular sampled copies that stay in their entry thread) ≥ ≈2L; the ≈T count is not formalized. The body notes that never-active copies (bOf x = E x) have end rate 0 and are charged 0.
Reviewer A (round 1): resolved — The revised title (as shown in this round) labels the motivation CLAIMED, restricts the ≥ 2L charge to copies active at their last round, and says the ≈ T count is not formalized.
Reviewer B (round 1): resolved — The revised title (as shown in this round) restricts the ≥ 2L charge to copies active at their last round and labels the motivation and the ≈ T count CLAIMED / not formalized.
Reviewer C (round 1): resolved — The revised title marks the motivation CLAIMED, restricts the ≥ 2L charge to copies active at their last round, and says the ≈ T count is not formalized.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean
Problem: Coverage only (from step 1): capped_end_le and sum_window_le are not instantiated; an instance with T ≥ 1 and the fit hypothesis would document non-vacuity of the counting half.
Author (round 1): [fixed] Same fix as A1: sum_window_instance and capped_end_instance on parΛ with T arbitrary, fits_parΛ discharging the fit hypothesis, and window_pos (nonempty window for T ≥ 1).
Reviewer A (round 1): resolved — Same fix as A1, checked in the gate report.
Reviewer B (round 1): resolved — Same fix as A1, visible in the gate report.
Reviewer C (round 1): resolved — Same fix as A1 (checked in Tests.lean, lines 74–108).

### Issue B1 (reviewer B, severity minor)
Location: ProbeCap.lean / slot_expect_cap (docstring)
Problem: The docstring states the bound with E[[G]·restD], but the statement uses restDcap (P0239's capped term). Text/statement mismatch (the statement is the stronger one).
Author (round 1): [fixed] slot_expect_cap's docstring now states E[[G]·restDcap] and says it is P0228's slot_expect with restD replaced by restDcap ≤ restD.
Reviewer A (round 1): resolved — slot_expect_cap's docstring now reads E[[G]·restDcap] (ProbeCap.lean line ~309).
Reviewer B (round 1): resolved — slot_expect_cap's docstring (ProbeCap.lean l.309-310) now states E[[G]·restDcap] and says restDcap ≤ restD.
Reviewer C (round 1): resolved — slot_expect_cap's docstring now reads E[[G]·restDcap] (ProbeCap.lean line 309).

### Issue B2 (reviewer B, severity minor)
Location: ProbeCap.lean / probe_pathD_cap and probe_credit_pathD_cap (docstrings)
Problem: Docstrings are copied from P0223 and do not mention the cap: they describe the end term as (final rate)·(margin + widths + Bmin), while the statements bound it by rate·min(margin + widths + Bmin, window length).
Author (round 1): [fixed] probe_pathD_cap and probe_credit_pathD_cap docstrings now state the CAPPED end term (final rate)·min(margin + widths + Bmin, window length) and contrast it with P0223's uncapped term.
Reviewer A (round 1): resolved — probe_pathD_cap and probe_credit_pathD_cap docstrings now state the CAPPED end term (lines ~100 and ~175).
Reviewer B (round 1): resolved — probe_pathD_cap (l.100) and probe_credit_pathD_cap (l.175) docstrings now state the capped end term min(margin + widths + Bmin, window length).
Reviewer C (round 1): resolved — The docstrings of probe_pathD_cap and probe_credit_pathD_cap now state the capped end term.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean
Problem: No test exercises capped_end_le or sum_window_le (the new threshold split, which is the PR's main quantitative point); only member_rate_le_cap and slot_expect_cap are instantiated. A small instance (e.g. on parL/parΛ with fits_parL) would show the hypotheses of capped_end_le are jointly satisfiable on a run.
Author (round 1): [fixed] Same fix as A1: capped_end_instance and sum_window_instance on parΛ, with fits_parΛ and window_pos.
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — capped_end_le and sum_window_le are instantiated on parΛ (capped_end_instance, sum_window_instance) with fits discharged.
Reviewer C (round 1): resolved — Same fix as A1: both lemmas are instantiated on parΛ with fits discharged.

### Issue B4 (reviewer B, severity minor)
Location: ProbeCap.lean / slot_expect_cap (docstring)
Problem: Docstring says E[[G]*restD]; the statement (and PR.md) use restDcap. Text/statement mismatch in the docstring only.
Author (round 1): [fixed] Same fix as B1.
Reviewer A (round 1): resolved — Same fix as B1.
Reviewer B (round 1): resolved — Duplicate of B1; fixed as B1.
Reviewer C (round 1): resolved — Duplicate of B1; fixed.

### Issue B5 (reviewer B, severity minor)
Location: ProbeCap.lean / probe_pathD_cap, probe_credit_pathD_cap (docstrings)
Problem: Docstrings copied from P0223 do not mention the cap min(., window length) that the statements contain.
Author (round 1): [fixed] Same fix as B2.
Reviewer A (round 1): resolved — Same fix as B2.
Reviewer B (round 1): resolved — Duplicate of B2; fixed as B2.
Reviewer C (round 1): resolved — Duplicate of B2; fixed.

### Issue B6 (reviewer B, severity minor)
Location: Tests.lean
Problem: capped_end_le and sum_window_le (the threshold split, the PR's main quantitative point) are not instantiated in any test.
Author (round 1): [fixed] Same fix as A1/B3.
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Duplicate of B3; fixed as B3.
Reviewer C (round 1): resolved — Duplicate of B3; fixed.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0239.capped_end_le, Pool.P0239.sum_window_le
Problem: Test coverage only: neither capped_end_le nor sum_window_le (the two lemmas behind the 'low-rate copies cost ≤ xf·T·Σ_j sl_j' claim) is instantiated on a process instance (e.g. P0228's parΛ with a fitting run), so joint satisfiability of hfit together with them is not documented. The statements themselves look correct.
Author (round 1): [fixed] Same fix as A1: both lemmas are instantiated on parΛ with hfit discharged (fits_parΛ) and a nonempty window (window_pos).
Reviewer A (round 1): resolved — Same fix as A1: both lemmas instantiated on parΛ with hfit discharged.
Reviewer B (round 1): resolved — Both lemmas instantiated on a process instance with hfit discharged (fits_parΛ) and a nonempty window (window_pos).
Reviewer C (round 1): resolved — capped_end_instance and sum_window_instance instantiate both lemmas on parΛ with hfit discharged (fits_parΛ); window_pos gives a nonempty window.

### Issue C2 (reviewer C, severity minor)
Location: PR.md title ('needed because P0228's restD charges EVERY copy at least ≈ 2L whatever its rate, and P0194 … samples ≈ T copies')
Problem: The title states the motivating diagnosis as fact. The Lean proves only the per-copy inequality for a fixed rate (rate_times_width_ge); the claims that MOfW ≥ that range part for every copy and that about T copies are sampled are not formalized (the body correctly labels them CLAIMED). The title should say '(motivation CLAIMED)' or similar. Wording only; it does not affect any proved statement.
Author (round 1): [fixed] The title now labels the motivation CLAIMED (per-copy core checked) and states the count is not formalized; the body says MOfW ≥ range part and the count are CLAIMED.
Reviewer A (round 1): resolved — Same fix as A2: the title marks the motivation CLAIMED with only the per-copy core checked.
Reviewer B (round 1): resolved — Title now labels the motivation CLAIMED with only the per-copy core (rate_times_width_ge) checked and the count not formalized.
Reviewer C (round 1): resolved — The title now labels the motivation CLAIMED (only the per-copy core is checked) and says the count is not formalized. That matches what the Lean proves.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0239.capped_end_le, Pool.P0239.sum_window_le
Problem: Carried over from step 1: neither lemma is instantiated on a process instance, so joint satisfiability with hfit is not documented (test coverage only).
Author (round 1): [fixed] Same fix as C1.
Reviewer A (round 1): resolved — Same fix as C1.
Reviewer B (round 1): resolved — Duplicate of C1; fixed as C1.
Reviewer C (round 1): resolved — Duplicate of C1; fixed.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean correctly strengthens P0209/P0223/P0228's probing bounds with the lifetime cap min(margin + widths + Bmin, window length), valid because every per-round gap is ≤ 1. It adds the threshold split capped_end_le and the window count sum_window_le, both now instantiated on parΛ with the fit hypothesis discharged and a nonempty window. slot_expect_cap is P0228's slot_expect with restD replaced by the smaller restDcap. All issues were minor; the tests, docstrings and title were revised, and the motivation is now labelled CLAIMED. No evidence of a defect was raised.
- Reviewer B: accept — All statements are the P0209/P0223/P0228 counterparts with the end factor capped by the window length (valid since every per-round gap is ≤ 1), plus a correct threshold split and window-sum bound; no defect found. All raised issues were wording/docstring/test-coverage only and the revision fixes each of them (verified in ProbeCap.lean docstrings and in the gate report's new tests).
- Reviewer C: accept — The statements are correct re-derivations of P0209/P0223/P0228 with the end term capped by the window length, plus a valid threshold split (capped_end_le) and a window-sum bound (sum_window_le). All issues were minor (tests, docstrings, title wording) and are fixed in the current revision: both counting lemmas are instantiated on parΛ with the fit hypothesis discharged, the docstrings now state the capped term, and the title marks the motivation CLAIMED. No evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands