# P0148: lemma — Record certificates of P0136's Design Z (its §3), deterministic given the concentration events: a comparator copy covered by a member chain on slot data costs ≤ θ + m(α+Γ+W) + W + Ψ + Σ V against the true loss, and one evicted by (b″) costs ≤ Ψ + α + Σ V + Γ + W_D + W_B + W − Λ; instantiated with P0089's dyadic learner on IX data through P0138

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Record certificates of P0136's Design Z (its §3), deterministic given the concentration events: a comparator copy covered by a member chain on slot data costs ≤ θ + m(α+Γ+W) + W + Ψ + Σ V against the true loss, and one evicted by (b″) costs ≤ Ψ + α + Σ V + Γ + W_D + W_B + W − Λ; instantiated with P0089's dyadic learner on IX data through P0138
tags: certificate, upper-bound, pool, hedge
depends: P0136, P0138, P0075, P0030, P0061, P0089

**What this is.** P0136 (Design Z) claims two record certificates (§3), in the actual run.
- **Covered records.** The comparator copy is covered at a merge by a filter chain on the slot estimates. The
  exploitation learner ALG competes with every chain member on its IX estimates.
- **(b″)-records.** The comparator copy is evicted by rule (b″) against the base learner's estimated policy loss
  B̂. ALG competes with the base meta-arm.

This PR proves both certificates as deterministic inequalities. Each concentration event is an explicit
hypothesis, so the probabilistic side (P0139's interval Freedman, P0146's interval IX) can discharge them
separately.

**Proved (module `Pool.P0148.Cert`).** Data on copies: true losses `ℓ`, ALG's estimates `c`, slot
estimates `d`. `A` is ALG's estimated loss, `Atrue` its true policy loss.
- `Pool.P0148.chain_est_le`: chain bound with three data streams. It takes a lower bound `a₀`. The
  hypotheses must hold for each `f` with `Pres f` and each interval `[s, s')` with `a₀ ≤ s`, `E f ≤ s`,
  `s' ≤ t`:
  - learner `Σ A ≤ Σ c + α + Σ V`;
  - IX one-sided `Σ c ≤ Σ ℓ + Γ`;
  - slot lower tail `Σ ℓ ≤ Σ d + W`.
  Conclusion, for every valid chain from `a ≥ a₀`:
  `Σ_{[a,t)} A ≤ pieceSum(cumL d) + |chain|·(α+Γ+W) + Σ_{[a,t)} V`.
- `Pool.P0148.cover_cert`: `chain_est_le` with `a₀ = E j`. Suppose:
  - the comparator `j` is `Covered E (cumL d) t θ F j m` (P0030, on slot data);
  - the three hypotheses hold for **every `f ∈ F`** (the whole member set of the cover, not only the
    chain) on every interval `[s, s')` with `E j ≤ s`, `E f ≤ s`, `s' ≤ t`, i.e. inside the comparator's
    record `[E j, t)`;
  - the slot upper tail `Σ d j ≤ Σ ℓ j + W` holds;
  - `Σ Atrue ≤ Σ A + Ψ`.
  Then `Σ_{[E j, t)} (Atrue − ℓ j) ≤ θ + m(α + Γ + W) + W + Ψ + Σ_{[E j,t)} V`. **Scale:** all sub-intervals
  lie inside the record, so `W` can be the record-scale width `w(t − E j)` (e.g. P0115's
  `2√(s·len·x) + …` at `len = t − E j`). The hypotheses do not reach the earlier part of an old member's
  lifetime.
- `Pool.P0148.bend_cert`. Hypotheses on `[a, e)`:
  - learner vs the base meta-arm `Σ A ≤ Σ cB + α + Σ V`;
  - IX `Σ cB ≤ Σ drawn + Γ`;
  - draw width `Σ drawn ≤ Σ bpol + W_D`;
  - base width `Σ bpol ≤ Σ B̂ + W_B`;
  - rule (b″) `Λ ≤ Σ L̂ − Σ B̂`;
  - slot upper tail `Σ L̂ ≤ Σ ℓ j + W`;
  - `Σ Atrue ≤ Σ A + Ψ`.
  Conclusion: `Σ (Atrue − ℓ j) ≤ Ψ + α + Σ V + Γ + W_D + W_B + W − Λ`.
- `Pool.P0148.cover_cert_hedge`: `cover_cert` for P0089's dyadic-specialist learner (uniform prior, T ≤ 2^L,
  normaliser perturbation |ρ| ≤ δ) on nonnegative data `c` (e.g. IX estimates). P0138's
  `hedge_interval_hyp_var` discharges the learner hypothesis, given that every `f ∈ F` is present at every
  round `u` with `max(E f, E j) ≤ u < t`. The constants are `α = (2L+1)(log|Spec| + 2δT)/η` and `V = (η/2)·palgVar`.

**Tests (module `Pool.P0148.Tests`).**
- `Pool.P0148.Tests.cover_cert_instance` (positive control): a concrete two-copy instance (comparator with
  loss 1, chain member with loss 0, exact data). Every hypothesis of `cover_cert` holds (`cov_g` is the
  cover) and the conclusion reads −2 ≤ 0.
- `Pool.P0148.Tests.hup_needed` (negative control): the comparator is truly perfect but its slot estimate
  says 1, and the member has loss 1. The comparator is covered (`cov_b`), ALG on the member satisfies the
  other hypotheses, the slot upper tail fails (by 2), and the conclusion (2 ≤ 0) is false. So the slot
  upper tail is a necessary hypothesis.

**Limitations.**
- In `cover_cert_hedge`, `A u` is P0089's `palgLoss` only for `u < T`. It is `0` for `u ≥ T`, and also at rounds
  where no specialist is awake (no member present). So the lemma is meant for records with `t ≤ T`. The
  hypothesis `Σ Atrue ≤ Σ A + Ψ` must absorb any round where the learner plays but no specialist is awake:
  for `t > T` it forces `Σ_{[T,t)} Atrue ≲ Ψ`. Downstream use should take `t ≤ T`, with a member (e.g. the
  base meta-arm) always present.
- Deterministic. The concentration events are hypotheses. No probabilities, no union bounds and no
  parameter choices. P0139 and P0146 hold the probabilistic statements, which are not composed here.
- `bend_cert` is pure linear arithmetic over its hypotheses. Its content is the bookkeeping of P0136 §3,
  which fixes the margin Λ needed for a cost ≤ −M.
- In `cover_cert_hedge` the presence hypothesis (every `f ∈ F` present on `[max(E f, E j), t)`) is assumed, not derived from a pool process. In Design Z it should follow because filters at a
  merge are alive members, and members are only removed. That is not proved here.
- No machine, no walk assembly (P0135/P0137 handle the walk abstractly), no rate.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, cover_cert_hedge bullet and Limitations
Problem: In cover_cert_hedge, A (the 'estimated loss' of ALG) is P0138's palgLoss only for u < T; it is 0 for u ≥ T and also at rounds with no awake specialist (P0138's docstring). Nothing requires t ≤ T. Two consequences are not stated: (i) for t > T, the hypothesis htrue (Σ Atrue ≤ Σ A + Ψ) forces Σ Atrue ≲ Ψ on [T, t), so the lemma is usable essentially only with t ≤ T; (ii) A is not the loss of a learner that plays every round, so htrue must also absorb the rounds with no awake specialist. This is a missing limitation, not a false statement. Suggest adding 't ≤ T' as a stated condition of use, or a sentence in Limitations.
Author (round 1): [fixed] Added a Limitations item. In cover_cert_hedge, A u is palgLoss only for u < T, and it is 0 at u ≥ T and at rounds with no awake specialist. So the lemma is meant for records with t ≤ T, and htrue must absorb rounds where the learner plays but no specialist is awake. For t > T it forces Σ_{[T,t)} Atrue ≲ Ψ. Downstream use should take t ≤ T, with a member (e.g. the base meta-arm) always present.
Reviewer A (round 1): resolved — The Lean statement was already true. The author's answer adds exactly the missing condition of use as a Limitations item: A is palgLoss only for u < T and 0 otherwise (and at rounds with no awake specialist), so the lemma is meant for t ≤ T and htrue must absorb the empty rounds. PR.md is not in my review copy; I judge from the author's quoted wording, which is specific and matches my issue.
Reviewer B (round 1): resolved — The author added a Limitations item saying A is palgLoss only for u < T and 0 otherwise (and at rounds with no awake specialist), so the lemma is meant for t ≤ T and htrue must absorb those rounds. That is the missing limitation; the Lean statement was already correct, and I had noted the same point in step 1.
Reviewer C (round 1): resolved — The Lean statement was true, and the missing condition of use (t ≤ T; A is 0 at u ≥ T and at rounds with no awake specialist, which htrue must absorb) is now a Limitations item, per the author's answer. The revised PR.md is not in my review copy, so I judge from the answer, which states exactly the needed caveat.

### Issue C1 (reviewer C, severity minor)
Location: Cert.lean / cover_cert, chain_est_le, cover_cert_hedge: hypothesis hlo (and, less importantly, hIX)
Problem: The slot lower tail is assumed on every interval [s,s'] with E f ≤ s ≤ s' ≤ t, with one constant W. The proof only uses it on the chain pieces, which lie inside the comparator's record [E j, t). Since slot-estimate deviations grow with interval length (P0115: 2√(s·len·x)+…), an honest W valid for all sub-intervals of an old member's lifetime is of horizon order √(T/x), not the record-scale width w(t − E j) that P0136 §3's per-record cost θ + (k+1)w and its √(nT/x) bookkeeping need. Plugged into Design Z, the lemma as stated would only give per-record cost Õ(m·√(T/x)), i.e. Σ over Õ(n) records ≈ n√(T/x) instead of √(nT/x). The statement is true, but its hypothesis is stronger than necessary and stronger than what the downstream use can supply at the right scale. Fix: require hlo (and hL, hIX) only for E j ≤ s (or for E f ≤ s with s ≥ a in chain_est_le), or let W depend on the piece length; the proof goes through unchanged since pieces start at ≥ E j. At minimum, state this scale limitation in the docstring/description.
Author (round 1): [fixed] Lean weakened, as suggested.
- chain_est_le now takes a lower bound a₀. hL, hIX and hlo are required only on intervals [s,s') with a₀ ≤ s, E f ≤ s, s' ≤ t, and the conclusion is for chains starting at a ≥ a₀.
- cover_cert uses a₀ = E j, so its hypotheses are only on sub-intervals of the comparator's record [E j, t). W can therefore be the record-scale width w(t − E j).
- cover_cert_hedge's hpres, hIX and hlo are weakened the same way (E j ≤ u / E j ≤ s).
- The proof is unchanged: pieces start at ≥ E j. PR.md states the scale explicitly.
Reviewer A (round 1): resolved — Checked the current Cert.lean. chain_est_le takes a₀, hL/hIX/hlo carry a₀ ≤ s, and the conclusion is for chains starting at a ≥ a₀; the induction threads ha.trans hag. cover_cert uses E j ≤ s, and cover_cert_hedge's hpres/hIX/hlo carry E j ≤ u / E j ≤ s. These only weaken hypotheses (a stronger theorem), so W can be the record-scale width.
Reviewer B (round 1): resolved — Checked the revised Cert.lean. chain_est_le now takes a₀, with hL/hIX/hlo required only for a₀ ≤ s. cover_cert uses E j ≤ s, and cover_cert_hedge restricts hpres/hIX/hlo to E j ≤ u / E j ≤ s. This only weakens hypotheses (a stronger theorem), and W can now be the record-scale width, as P0136 §3 needs. The gate build is OK.
Reviewer C (round 1): resolved — Checked in the current gate report and Cert.lean. chain_est_le now takes a₀, with hL/hIX/hlo required only for a₀ ≤ s and conclusions only for chains starting at a ≥ a₀. cover_cert uses E j ≤ s, and cover_cert_hedge's hpres/hIX/hlo carry E j ≤ u / E j ≤ s. So W can be the record-scale width w(t − E j), as Design Z needs. The proof threads ha.trans hag correctly.

### Issue C2 (reviewer C, severity minor)
Location: PR.md 'Proved' (chain_est_le, cover_cert: 'for each chain member and each interval inside its piece', 'meets the three per-piece hypotheses') vs Cert.lean hL/hIX/hlo
Problem: The Lean hypotheses are not per-piece. hL, hIX and hlo are required for every f with Pres f (all of F in cover_cert) and on every interval [s,s'] with E f ≤ s ≤ s' ≤ t, i.e. on all sub-intervals of the member's whole lifetime up to t. The description understates the hypotheses. This matters downstream: with one constant W, the slot lower tail on lifetime-long intervals forces W to horizon scale for old chain members (step-1 issue), whereas a per-piece hypothesis (s ≥ E j) would allow the record-scale width P0136 §3 needs. Fix: either weaken the Lean hypotheses to intervals with s ≥ E j (the proof only uses pieces, which start at ≥ E j), or describe them as stated and note the scale consequence.
Author (round 1): [fixed] The hypotheses are now restricted to intervals inside the record (s ≥ E j), which is what the proof uses. PR.md now states them exactly as in Lean: for every f ∈ F (the whole cover set) and every [s,s') with E j ≤ s, E f ≤ s, s' ≤ t. The module docstring says the same.
Reviewer A (round 1): resolved — With the hypotheses now restricted to sub-intervals of [E j, t), the module docstring (which I read in Cert.lean) states them exactly: every f ∈ F, every [s,s') with E j ≤ s, E f ≤ s, s' ≤ t. The author reports PR.md uses the same wording.
Reviewer B (round 1): resolved — With the Lean hypotheses restricted to sub-intervals of the record [E j, t) and the description saying 'for every f ∈ F and every [s,s') with E j ≤ s, E f ≤ s, s' ≤ t' (the Lean docstring line 14 says the same), the description matches the statement.
Reviewer C (round 1): resolved — With the Lean weakened to intervals inside the record (s ≥ E j), the per-record description is now accurate. The author states that PR.md now gives the exact quantifiers (all f ∈ F, E j ≤ s, E f ≤ s, s' ≤ t). PR.md is not in my copy, but the answer quotes the corrected wording.

### Issue C3 (reviewer C, severity minor)
Location: PR.md cover_cert_hedge bullet ('given that every chain member is present from its entry to t') vs hpres
Problem: Lean's hpres requires every f ∈ F (the whole filter set, not only the chain members) to be present on [E f, t), and hIX/hlo are likewise required for all f ∈ F. Harmless for merge-time filters, but the description should say F, not 'every chain member'.
Author (round 1): [fixed] PR.md now says 'every f ∈ F (the whole member set of the cover, not only the chain)' for hIX/hlo. For presence it says 'every f ∈ F present at every round u with max(E f, E j) ≤ u < t', matching the weakened hpres.
Reviewer A (round 1): resolved — The revised hpres in the gate report is ∀ f ∈ F, E j ≤ u → E f ≤ u → u < t → present u f. The author's stated description ('every f ∈ F … present at every round u with max(E f, E j) ≤ u < t') matches it.
Reviewer B (round 1): resolved — The description now says every f ∈ F, the whole cover set, and the presence condition 'max(E f, E j) ≤ u < t' matches the revised hpres (E j ≤ u → E f ≤ u → u < t). I had flagged the same wording point in step 2.
Reviewer C (round 1): resolved — The author's answer says PR.md now names the whole set F and the presence condition max(E f, E j) ≤ u < t. This matches the revised hpres in the gate report (E j ≤ u → E f ≤ u → u < t → present u f).


## Panel 1 (first): final votes
- Reviewer A: accept — All statements are correct deterministic certificates with hypotheses that can all hold at once (positive control) and a necessary slot upper-tail hypothesis (negative control). The revision weakened the per-piece hypotheses to sub-intervals of the record [E j, t), which I checked in Cert.lean and the gate report. The description and limitations now state the exact quantifiers and the t ≤ T condition of use. No defect remains.
- Reviewer B: accept — Both certificates are correct as stated: I re-derived them and checked the tests, including the negative control. The revision only weakens hypotheses, which makes the theorem stronger and lets the width be record-scale, as Design Z needs. The description now matches the Lean quantifiers and states the t ≤ T limitation.
- Reviewer C: accept — The certificates are correct deterministic consequences of their stated concentration and learner hypotheses. After the revision, those hypotheses are needed only on sub-intervals of the comparator's record, so record-scale widths can be used as Design Z needs. The descriptions and limitations now match the Lean, and no evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands