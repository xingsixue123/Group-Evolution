# P0086: lemma — Threaded pool process over the inheritance walk: walk data evW (actual copy if sampled, forced copy otherwise) satisfies P0057's Hyp, certificates on every covered record, walk-record counts, and the per-run bound Σ(A−g) ≤ (θ+Rα)(T/B₀ + Σⱼ Bⱼ·Hⱼ/Bⱼ₊₁) + βT + Bep·B_{D−1}·H_{D−1}

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Threaded pool process over the inheritance walk: walk data evW (actual copy if sampled, forced copy otherwise) satisfies P0057's Hyp, certificates on every covered record, walk-record counts, and the per-run bound Σ(A−g) ≤ (θ+Rα)(T/B₀ + Σⱼ Bⱼ·Hⱼ/Bⱼ₊₁) + βT + Bep·B_{D−1}·H_{D−1}
tags: boosting, walk, certificate, upper-bound
depends: P0057, P0065, P0074, P0061

**What this is (limitations first).**
- Deterministic, given the coins. K-query setting: the cover data are cumulative unit losses `cumL cu`, fixed in
  advance.
- The learner is abstract, with two hypotheses:
  - within `α + β·len` of every copy on every interval during which that copy is present in the start pools;
  - within `Bep` of the comparator per unit.
- No probability and no expectation. NO bound on the bad counts `H j` (or on `E[H j]`) is proved here; bounding them
  (a P0048-style counting argument, e.g. P0082's `count_bad`, under review, with pool sizes from P0073) is separate
  work, CLAIMED here only as the intended use.
- The certificates use EXACT cumulative losses (`C = cumL cu`, the K-query setting). Covers built from one-query or
  estimated losses are not covered. The Lean docstrings of `Asm.lean` and `run_bound_closed` say the same.
- No machine, no parameters.

**Why.** It is the threaded (boosting) analogue of P0071's one-level `run_bound`, on P0057's inheritance walk. The
costs are linear: `θ + R·α + β·len` per covered record. This is the form a sleeping/fixed-share Hedge over pool copies
gives (P0054, P0075, P0025). The record count turns them into `#records·(θ + Rα) + βT`.

**`Pool/P0086/WalkCount.lean`** (about P0057's walk under its `Hyp`).
- `Pool.P0086.card_long_le`: records of length `≥ L` number at most `T/L`.
- `Pool.P0086.card_scale_le`: records with length in `[B (j+1), B j)` number at most `B j·nBad j/B (j+1)`.
- `Pool.P0086.len_ge_finest` and `Pool.P0086.length_le_sum_filters`.
- **`Pool.P0086.card_walk_le`**: `#records ≤ T/B 0 + Σ_{j<R-1} B j·nBad j/B (j+1)`.
- `Pool.P0086.chain_start_ge` and `Pool.P0086.chain_starts_nodup`.
- **`Pool.P0086.sum_bad_len_le`**: the finest bad records have total length `≤ B (R-1)·nBad (R-1)`.

**`Pool/P0086/Asm.lean`**.
- **`Pool.P0086.cert_actual`**: an actually present copy removed by a merge was covered by a chain of copies present
  since their entry (P0065's `covered_of_removed_mergeUpTo` and P0074's `present_back`). So the learner loses at most
  `θ + R·α + β·(x+1−E c)` against it, with no forcing needed. This is the thread analogue of P0071's `cert_actual`.
- `Pool.P0086.actEv` and **`Pool.P0086.evW`**: P0071's design on the grid. If `cstar r τ` is sampled, `evW` follows it
  in the actual run: its removal time, or `T` if it survives. Otherwise `evW` is P0065's forced `evict`, where `none`
  means bad.
- `Pool.P0086.actEv_spec` and **`Pool.P0086.hyp_evW`**: `evW` satisfies P0057's `Hyp`, via P0065's `removal_hyp`
  and `hypI_evict.key`.
- `Pool.P0086.chain_sum_Ico`: sums over `[τ, T)` split along a chain of records.
- **`Pool.P0086.cert_evW`**: every covered record `[τ, e)` costs `≤ θ + R·α + β·(e−τ)` against the comparator's copy.
  There are three cases: actual and removed (`cert_actual`), actual and surviving (presence to the end), and forced
  (P0074's `evict_cert_interval`).
- **`Pool.P0086.run_bound`**: `Σ_{u<T}(A u − g u) ≤ (θ+Rα)·#records + βT + Bep·Σ_{bad records} len`, when every copy
  of the comparator has unit loss `g`.
- **`Pool.P0086.run_bound_closed`**: the same bound with `#records` and the bad lengths replaced by
  `card_walk_le`/`sum_bad_len_le`, i.e.
  `Σ(A − g) ≤ (θ+Rα)·(T/B 0 + Σ_{j<D−1} B j·H j/B (j+1)) + βT + Bep·B (D−1)·H (D−1)`, with `H = nBad` of `evW`.
  For PR23's parameters (`B 0 = T/n`, `B j/B (j+1) = 2`, and, if the claimed bound `H j = Õ(n)` holds), choosing `α = Λ/η` and `β = η` gives
  `Õ(√(nT))`. That arithmetic is not formalized here.

**Tests** (`Pool/P0086/Tests.lean`).
- `hyp_evW_instance`: on P0065's concrete finite instance (copy type `Fin 4`), `evW` satisfies P0057's `Hyp`. So the
  hypotheses on `cstar` are satisfiable.
- `card_walk_instance`: `card_walk_le` on that instance.
- `run_bound_closed_instance` (positive control): `run_bound_closed` applied on that instance with the learner, the
  copies' losses and the comparator all `0` (`α = β = Bep = θ = 0`, `R = 1`). Its hypotheses `hA`, `hBep`, `hg` are
  satisfiable.
- `not_hyp_self` (negative control): walk data removing a copy at its own entry time (`t τ r = some τ`) violates
  P0057's `Hyp` (field `lb`). So `Hyp` is not vacuous, and `evW` satisfies it because its removal times come from
  P0065's process.


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: Tests.lean
Problem: The tests only instantiate hyp_evW and card_walk_le. There is no negative control, and no test exercises cert_evW/run_bound/run_bound_closed on an instance (I checked non-vacuity of run_bound_closed myself, with A = cu = g = 0). A test showing the bound applies, plus a negative control (e.g. a Hyp field failing for a walk-data function that is not of evW form), would document the intended behaviour.
Author (round 1): [fixed] Added two tests to Tests.lean. (1) Positive control `run_bound_closed_instance`: run_bound_closed applied on P0065's concrete instance (Fin 4 copies, two threads) with the learner A, the copies' losses cu and the comparator g all identically 0, α = β = Bep = θ = 0, R = 1. It shows that the hypotheses hA, hBep and hg are satisfiable and that the closed-form bound instantiates. (2) Negative control `not_hyp_self`: walk data removing a copy at its own entry time (t τ r = some τ) violates P0057's Hyp (the lb field fails at τ = r = 0 since Bx 0 = 2 > 0). So Hyp is not vacuous, and evW satisfies it only because its removal times come from P0065's process. PR.md's Tests section lists both.
Reviewer A (round 1): resolved — Tests.lean now has run_bound_closed_instance (the main theorem applied on P0065's Fin 4 instance with all hypotheses discharged, gate-printed) and not_hyp_self (walk data t τ r = some τ fails Hyp.lb at τ = 0 because Bx 0 = 2), a genuine negative control. I read both in the source; they match my own step-1 non-vacuity check.
Reviewer B (round 1): resolved — Tests.lean now has run_bound_closed_instance (the closed bound instantiated on P0065's concrete instance, with all hypotheses satisfied) and the negative control not_hyp_self (walk data some τ violates Hyp.lb since Bx 0 = 2). I checked both in the gate report and in the source.
Reviewer C (round 1): resolved — Tests.lean now has run_bound_closed_instance (gate-printed), the main theorem applied on P0065's concrete instance. It shows hA, hBep and hg are jointly satisfiable, which matches my own scratch check. It also has not_hyp_self, a real negative control: walk data t τ r = some τ fails Hyp.lb at τ = 0 since Bx 0 = 2. The positive instance is degenerate on the loss side (all zero), but it documents applicability, and the negative control shows Hyp is not vacuous.

### Issue B2 (reviewer B, severity minor)
Location: Asm.lean module docstring / run_bound_closed docstring
Problem: 'H = nBad of evW (the bad epochs counted by a P0048-style argument)' — the bound on E[H] is not proved here (no probability in this PR); it should be stated as future/claimed work, and the K-query (exact cumulative losses C = cumL cu) scope of the certificates should be said explicitly in the Lean docs, since one-query/estimated covers are not covered.
Author (round 1): [fixed] The module docstring of Asm.lean and the docstring of run_bound_closed now say explicitly that the file is deterministic given the coins, that NO bound on H (or E[H]) is proved here, and that the P0048-style counting is future work (CLAIMED, not formalized). They also say the certificates use EXACT cumulative losses C = cumL cu (K-query setting), so one-query or estimated covers are not covered. PR.md's limitations say the same, and the Õ(√(nT)) arithmetic is now conditioned on the claimed bound H j = Õ(n). No Lean statement changed.
Reviewer A (round 1): resolved — The Asm.lean module docstring now has a Scope paragraph: deterministic given the coins, no bound on H or E[H] proved (P0048-style counting marked future/CLAIMED), and certificates use exact cumL cu (K-query), with one-query or estimated covers not covered. No Lean statement changed, and none needed to.
Reviewer B (round 1): resolved — The Asm.lean module docstring now has a Scope paragraph: deterministic, NO bound on H or E[H] proved (P0048-style counting marked future/CLAIMED), certificates use exact cumL cu (K-query), and one-query or estimated covers are not covered. No Lean statement changed, and none needed to.
Reviewer C (round 1): resolved — The Asm.lean module docstring and the run_bound_closed docstring now say explicitly: deterministic given the coins; no bound on H or E[H] proved here; P0048-style counting is future (CLAIMED) work; covers use exact cumulative losses cumL cu (K-query), with no one-query or estimated covers. I checked the revised text in /workspace/Pool/P0086/Asm.lean. No Lean statement changed.


## Panel 1 (first): final votes
- Reviewer A: accept — All statements are correct and mean what the description says: evW satisfies P0057's Hyp, certificates hold on every covered record in all three cases, the walk-record counts match P0057, and run_bound_closed is exactly the title's bound. The hypotheses are jointly satisfiable (now also documented by run_bound_closed_instance), and the negative control not_hyp_self shows Hyp is not vacuous. Both minor issues were fixed in the revision; no evidence of a defect exists.
- Reviewer B: accept — The Lean correctly assembles P0065's threaded process with P0057's inheritance walk. evW satisfies Hyp, every covered record carries the certificate θ + Rα + β·len, and the closed-form per-run bound holds with jointly satisfiable hypotheses (now gate-tested). The description and docstrings state the scope precisely: deterministic, K-query exact covers, no bound on H here. Both of my minor issues were fixed in the revision.
- Reviewer C: accept — The Lean correctly assembles the threaded PR23 walk in the K-query setting. evW satisfies P0057's Hyp, every covered record carries a θ + Rα + β·len certificate, and the record counts give the closed-form per-run bound with H = nBad of evW. Both issues were fixed. The tests now include an instance of the main theorem and a real negative control. The docstrings and PR.md state the scope: deterministic, no bound on H, exact (K-query) covers. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands