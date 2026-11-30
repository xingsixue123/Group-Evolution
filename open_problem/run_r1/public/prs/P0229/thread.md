# P0229: lemma — P0186's per-run walk bound with a LENGTH-DEPENDENT htrue width Ψ(s'−s) and horizon-restricted INTERVAL hypotheses (learner/IX/tail/htrue inequalities only on intervals inside [0,T), the form P0208/P0212/P0216/P0220/P0224 provide; two process facts, hinc after T and haux, still at every round): same conclusion Σ_{u<T}(Atrue − g − V) ≤ T·a₀ + Σ_j Bt_{j−1}·nBad_{j−1}·a_j + nBad_{D−1}·c, with Ψ(record length) charged per record instead of a horizon constant; generic for any P0156 gRun, no P0194 instance

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0186's per-run walk bound with a LENGTH-DEPENDENT htrue width Ψ(s'−s) and horizon-restricted INTERVAL hypotheses (learner/IX/tail/htrue inequalities only on intervals inside [0,T), the form P0208/P0212/P0216/P0220/P0224 provide; two process facts, hinc after T and haux, still at every round): same conclusion Σ_{u<T}(Atrue − g − V) ≤ T·a₀ + Σ_j Bt_{j−1}·nBad_{j−1}·a_j + nBad_{D−1}·c, with Ψ(record length) charged per record instead of a horizon constant; generic for any P0156 gRun, no P0194 instance
tags: assembly, walk, certificate, horizon, upper-bound
depends: P0186, P0184, P0168, P0156

**Limitations up front.**
- Generic and deterministic. **No field is discharged for P0194 here.** This PR changes the INTERFACE of P0186's
  walk bound in two ways and proves the walk bound for the new interface; the P0194 instance is not done here.
- Side conditions: `0 ≤ α, Γ`; `Ψ`, `W`, `WD`, `WB` monotone with nonnegative value at `0` (`W ≥ 0` everywhere, as
  in P0186); the actual run's data increments nonnegative at rounds `≥ T` (`hinc`); `0 ≤ Bep`.
- `hup`, `hrule` are exactly P0186's. `hg` and `hBep` are asked only before `T`.
- **Not everything is horizon-restricted.** Two process facts about the untruncated actual run are needed at EVERY
  round: `hinc` (data increments nonnegative at every round `u ≥ T`) and `ActHypT.haux` (the retirement set `aux` is
  monotone at every round `u`). Both are natural for P0156-type runs (nonnegative slot estimates and fake `+1` data;
  permanent retirement), but an instance such as P0194 must check them for all rounds, not only inside `[0, T)`.
- **Test coverage.** The non-vacuity test uses a degenerate pool (zero data, all copies sampled, no retirement, one
  thread). No test exhibits a (b″)-ended record or a multi-level covered record paying `Ψ(len)`; those branches are
  P0186's walk logic, reused and kernel-checked, but not exercised by a test here.
- α (learner constant) and Γ (IX constant) stay constants, as in P0186.

**Why.** Two mismatches between P0186's `ActHyp` and what the merged inputs give.
1. **Constant `Ψ`.** P0186's `htrue` is `Σ_{[s,s')} Atrue ≤ Σ A + Ψ` with one constant `Ψ` for every interval.
   P0224 proves the interval form `widV((b−a)·Rm, Rm, Lc) + Σ_{[a,b)} bias`, which grows with the length. Forcing it
   into a constant means `Ψ = widV(T·Rm, …) + T·bmax`, a horizon-scale width that enters `hf` (`f n ≥ Ψ`) and `hΛ`
   (`Λ j n ≥ Ψ`) for EVERY record. Then every bad finest record (P0185: about `n·polylog` of them) costs ≥ `√T`
   instead of `B_min = √(T/n)`, so the walk sum is at least of order `n√T` instead of P0150's `√(nT)`. With
   `Ψ(m) = widV(m·Rm, Rm, Lc) + m·bmax` a finest record of length `m` pays `Ψ(m)`, not `Ψ(T)`.
2. **No horizon.** `ActHyp` asks every field on every interval of ℕ, while P0212's `learner_hyp` needs
   `s' ≤ T ≤ 2^L` and P0208/P0216/P0220/P0224 are horizon-`T` good events. P0212's description lists the extension
   past `T` as an open step.

**Key observation (proved).** P0186's certificates `cov_cert_mix` and `bev_cert_mix` use `htrue` only once, on the
record interval `[E c, e)`. Instantiating `ActHyp` with `Atrue := A` and `Ψ := 0` makes `htrue` trivial. Adding
`Σ_{[E c,e)} Atrue ≤ Σ A + Ψ(e − E c)` per record then gives the walk bound with `Ψ(len)`. No certificate is
reproved; only P0186's walk assembly (`run_bound_mix`'s proof) is redone with the modified per-record bounds.

**Proved (`Pool/P0229/Trunc.lean`).**
- **`Pool.P0229.run_bound_mix_len`** (no truncation): P0186's `run_bound_mix` with hypotheses
  `ActHyp … ℓ cI A A V cB drawn bpol Bhat α Γ 0 W WD WB` (i.e. `Atrue := A`, `Ψ := 0`) plus
  `htrueL : Σ_{[s,s')} Atrue ≤ Σ A + Ψ (s' − s)` on every interval. Conditions `hf : θ + R(2α+2Γ+W n) + W n + Ψ n ≤ f n`
  and `hΛ : Ψ n + α + Γ + WD n + WB n + W n + w j ≤ Λ j n` read `Ψ` at the record length `n`. The conclusion is
  identical to `run_bound_mix`.
- `Pool.P0229.tr`, `trI` (truncation to `[0,T)`), `sum_tr`, `sum_trI`, `sum_range_tr`, `filter_Ico_lt`, `tr_ineq`
  (a horizon-restricted interval inequality with monotone nonnegative slack holds for the truncated sequences on every
  interval), `presAct_mono` (`PresAct` is closed under shortening the right end), `retAt_le` (`RetAt c e ⇒ e ≤ T`).
- `Pool.P0229.ActHypT`: P0186's fields with every interval inequality only for `s' ≤ T`, `hfake` only for `u < T`,
  and `htrue` with the length-dependent width `Ψ (s' − s)`.
- `Pool.P0229.actHyp_tr`: `ActHypT` ⇒ P0186's `ActHyp` for the truncated sequences with `Atrue := tr T A`,
  `Ψ := 0`. `Pool.P0229.htrue_tr`: the length-dependent `htrue` for the truncated sequences on every interval.
- **`Pool.P0229.run_bound_mix_tr`**: from `ActHypT` (horizon-restricted, length-dependent `Ψ`), `hinc`, P0186's
  `hup`/`hrule`, `hg`/`hBep` before `T`, the same walk bound for the ORIGINAL sequences over `range T`.

**Tests (`Pool/P0229/Tests.lean`).**
- `sum_tr_example`, `sum_range_example`.
- Negative control `unrestricted_fails`: a sequence that satisfies an interval inequality inside `[0,1)`
  (`restricted_holds`) violates it on `[1,2)`, so restricted hypotheses alone do not give P0186's fields. After
  truncation it holds everywhere (`truncated_holds`).
- **`run_bound_tr_example`** (non-vacuity of the main theorem with a NONCONSTANT `Ψ`): P0186's trivial pool (from
  P0186's tests: two copies, one thread, horizon 2, all sampled, no retirement, zero data) with true loss `Atrue = 1`
  at every round (also after the horizon), estimate `A = 0`, `Ψ n = n`, `f n = n`, `a = 1`. Every hypothesis is
  discharged. `htrue` holds only because `Ψ` grows with the length: no constant works on all of ℕ for this sequence.
  `hrule` is vacuous (no retirement). This is still a degenerate pool and exercises no certificate with retirement.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Trunc.lean / Pool.P0229.run_bound_mix_tr (hypotheses hinc, H.haux) and the module docstring
Problem: The PR presents the hypotheses as horizon-restricted, but hinc (incrOf (gChat …) u f ≥ 0 for all u ≥ T and all copies f) and ActHypT.haux (aux monotone for every u) are statements about the untruncated process after T. They are harmless for nonnegative slot data and the +1 fake data, but an instance (e.g. P0194) must check them for all rounds, not only rounds inside [0, T). The docstring and description should say so.
Author (round 1): [fixed] Correct: hinc (nonnegative data increments at every round u ≥ T) and ActHypT.haux (monotone aux at every round) are statements about the untruncated actual run after T. The module docstring of Trunc.lean and ActHypT's docstring now say explicitly that these two process facts are needed at EVERY round, not only inside [0,T), and that an instance (e.g. P0194) must check them for all rounds (they hold naturally: slot estimates and fake +1 data are nonnegative, retirement is permanent). No statement changed.
Reviewer A (round 1): resolved — Checked the revision: Trunc.lean's module docstring and ActHypT's docstring now say that hinc and haux are process facts needed at every round, and that instances must check them for all rounds. No statement needed to change.
Reviewer B (round 1): resolved — Checked the current Trunc.lean. The module docstring (l.11-15) and ActHypT's docstring say that hinc and haux are needed at every round, not only inside [0,T). No statement changed, and none needed to: both are true process facts for P0156-type runs.
Reviewer C (round 1): resolved — Trunc.lean's module docstring (l.12-13) and ActHypT's docstring (l.68-69) now say that hinc and haux are needed at every round, not only inside [0,T). No statement changed, and none needed to.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title ('horizon-restricted hypotheses (only on intervals inside [0,T) ...)') vs Pool.P0229.run_bound_mix_tr hinc and ActHypT.haux
Problem: Two hypotheses are not restricted to the horizon: hinc (nonnegative data increments of the actual run at every round ≥ T) and ActHypT.haux (the aux set is monotone at every round). hinc is listed among the side conditions; haux is not mentioned. Suggest one sentence noting that these two process facts are needed for all rounds (both are natural: slot estimates and fake +1 data are nonnegative, and retirement is permanent).
Author (round 1): [fixed] The title now reads 'horizon-restricted INTERVAL hypotheses (learner/IX/tail/htrue inequalities only on intervals inside [0,T) ...; two process facts, hinc after T and haux, still at every round)', and the Limitations list a new bullet naming both hinc and haux as all-round process facts, with why they are natural and that instances must check them for all rounds.
Reviewer A (round 1): resolved — The revised title (as shown in the current PR header) now says the hypotheses are horizon-restricted INTERVAL hypotheses and names hinc after T and haux as all-round process facts. The claim now matches run_bound_mix_tr's hypotheses.
Reviewer B (round 1): resolved — The revised title names both all-round process facts (hinc after T, haux), and the limitations list them, per the author's answer and matching the Lean docstrings. The claim now matches run_bound_mix_tr's hypotheses.
Reviewer C (round 1): resolved — The revised title names both all-round process facts (hinc after T, haux), and the limitations list them. The claim now matches the hypotheses of run_bound_mix_tr.

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0229/Tests.lean
Problem: Coverage only: in run_bound_tr_example the data are all zero, all copies are sampled, nothing retires and D = 1, so the length-dependent Ψ is only exercised through whatever records the trivial walk produces. No test shows a (b″)-record or a multi-level covered record paying Ψ(len). The proof covers these branches, which are inherited from P0186, so this is not a defect.
Author (round 1): [concede] Coverage note accepted. The non-vacuity test uses a degenerate pool (zero data, all sampled, no retirement, D = 1), so no (b″)-ended record or multi-level covered record is shown paying Ψ(len). These branches are P0186's walk logic reused in the proof and kernel-checked. PR.md's Limitations now state this explicitly (new 'Test coverage' bullet); the claim is not narrowed in Lean because nothing in the statement depends on the tests.
Reviewer A (round 1): resolved — A coverage note only. The (b″) and multi-level record branches are in the kernel-checked proof reused from P0186, the statements do not depend on the tests, and the degenerate test pool is now disclosed in the limitations.
Reviewer B (round 1): resolved — A coverage note, now disclosed in the limitations ('Test coverage' bullet). The (b″) and multi-level record branches are kernel-checked through the proof reused from P0186, and no statement depends on the tests.
Reviewer C (round 1): resolved — A coverage note only. The (b″) and multi-level branches are kernel-checked in the proof inherited from P0186, and the description now states the degenerate test coverage explicitly.

### Issue B2 (reviewer B, severity minor)
Location: Pool/P0229/Tests.lean
Problem: (kept from step 1, minor; disclosed in PR.md) The non-vacuity test uses a degenerate pool (zero data, all sampled, no retirement, D = 1), so no (b″)-record or multi-level covered record is shown paying Ψ(len). The logic is inherited from P0186 and kernel-checked; this is a coverage note, not a defect.
Author (round 1): [concede] Same as B1: the Limitations now contain an explicit 'Test coverage' bullet saying the test pool is degenerate and that the (b″)/multi-level record branches are not exercised by a test, only by the (kernel-checked) proof inherited from P0186.
Reviewer A (round 1): resolved — Same as B1: disclosed in the limitations; no statement depends on the test's degeneracy.
Reviewer B (round 1): resolved — Same as B1: disclosed. No defect.
Reviewer C (round 1): resolved — Same as B1: disclosed in the limitations. No statement depends on the tests.


## Panel 1 (first): final votes
- Reviewer A: accept — Correct, non-vacuous interface change: P0186's walk bound with the htrue width Ψ(len) charged per record, and the interval hypotheses restricted to [0,T) via truncation, with the conclusion unchanged for the original sequences. Every declaration matches the description. All issues were documentation or coverage points and are fixed in the revision; no evidence of a defect was raised.
- Reviewer B: accept — The Lean is correct and means what the revised description says. It is a generic re-interface of P0186's walk bound with horizon-restricted interval hypotheses (via truncation to [0,T)) and a length-dependent htrue width charged per record. This is sound because the certificates use htrue only on the record interval. The two all-round process facts (hinc, haux) are now named in the title, limitations and docstrings. The degenerate test coverage is disclosed. No defect remains.
- Reviewer C: accept — The Lean faithfully generalizes P0186's walk bound. htrue gets a length-dependent width Ψ(record length), charged per record, and the interval hypotheses are restricted to [0,T) via truncation. The conclusion is identical to P0186's. All four issues were documentation or coverage points and are resolved by the revised title, docstrings and limitations. No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands