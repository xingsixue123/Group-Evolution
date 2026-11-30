# P0222: lemma — One thread-aware, length-only width for BOTH of P0186's slot tails on P0194's per-thread process (hlo and hup): with P0171's occupancy bound, every P0158 interval width of a copy (from its entry on) is ≤ Wocc(m) = 2L/xmin + 2√(L·(m·M + Θ·ρT/n)) (monotone in the length m), so P0208's hlo_of_good and P0218's hup_rec hold with this single W; horizon-T, good-event form, no probability here

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: One thread-aware, length-only width for BOTH of P0186's slot tails on P0194's per-thread process (hlo and hup): with P0171's occupancy bound, every P0158 interval width of a copy (from its entry on) is ≤ Wocc(m) = 2L/xmin + 2√(L·(m·M + Θ·ρT/n)) (monotone in the length m), so P0208's hlo_of_good and P0218's hup_rec hold with this single W; horizon-T, good-event form, no probability here
tags: design-z, concentration, widths, threads
depends: P0208, P0218, P0203, P0171, P0193, P0158, P0186, P0194

**Limitations first.**
- **Packaging only.** No new probability. Both statements assume the good events of P0203 (and, for unsampled copies,
  P0218's forced-run good events) and no thread overflow, exactly as P0208's `hlo_of_good` and P0218's `hup_rec`.
- **Horizon-`T` form**, not P0186's `ActHyp.hlo` field itself: intervals must end by `T` (P0208's limitation is kept).
- The occupancy hypotheses (`hx0`, `hx`, `hρ`) are those of P0171/P0208's `widV_le_sqrt_occ`: the rates must follow the
  current thread with `1/x_i ≤ max(M, T/(n·B_i))` for `i ≥ 1` and `1/x_0 ≤ M`. They are hypotheses here; whether a
  chosen parameter family meets them is not checked beyond the test instances (one thread `parL`; two threads `par2`).
- `Θ` must bound `thr0` of the copies concerned (all copies for `hlo_occ`, the record's copy for `hup_occ`).

**Why.** P0186's walk bound takes ONE monotone width `W : ℕ → ℝ` that serves both the members' lower tail `hlo` and
the record's upper tail `hup`. The merged length-only forms (P0208's `hlo_len`, P0218's `hup_len`) use the rate floor:
`W(m) = 2√(L·m/xmin) + 2L/xmin`. With `xmin = √(n/T)` (P0150's finest rate), a coarse record of length `m ≈ T/n` then
gets width ≈ (T/n)^{3/4}·√L. P0150 §1.1's bookkeeping needs √(T/n) + √(m/x_max) instead. P0208's `widV_le_sqrt_occ`
gives that shape, but per interval and only from the copy's entry on. This PR turns it into one length-only, monotone
width valid for every copy and every interval starting at or after its entry. It then restates both tails with it.

**Proved (`Pool/P0222/OccW.lean`).**
- `Pool.P0222.Wocc L xmin M ρ nn TT Θ m := 2L/xmin + 2√(L·(m·M + Θ·(ρ·TT/nn)))`.
- `Pool.P0222.Wocc_mono`: monotone in `m` when `0 ≤ L` and `0 ≤ M`.
- `Pool.P0222.widV_le_occ`: for a copy `f` and an interval `[s, s')` that is empty or starts at or after `E f`, with a
  rate floor `0 < xmin ≤ 1` (`xmin ≤ x_j` for all `j`), the occupancy hypotheses and `thr0 f ≤ Θ`:
  `widV(Σ_{[s,s')} 1/x_{curT f}, rmax1, L) ≤ Wocc(s' − s)`. The range part uses `rmax1 ≤ 1/xmin`. The variance part
  uses P0208's `widV_le_sqrt_occ`.
- `Pool.P0222.hlo_occ`: P0208's `hlo_of_good` with `Wocc`. For every copy actively present on `[s, s')` with
  `s' ≤ T`: `Σ ℓr ≤ Σ incrOf(data) + Wocc(s' − s)`. Activity gives `E f ≤ s` (P0208's `presAct_iff`, `E_le_of_active`).
- `Pool.P0222.hup_occ`: P0218's `hup_rec` with `Wocc`. For the record of a sampled copy (actual run) or an unsampled
  copy (forced run) on `[E c, e)`, `e ≤ T`, not retired in its record's run:
  `Σ incrOf(recD c) ≤ Σ ℓr + Wocc(e − E c)`.

**Tests (`Pool/P0222/Tests.lean`)**, on P0203's instance `parL` (one copy, one thread with one slot, `x = 1/2`):
- `widV_occ_parL`: every hypothesis of `widV_le_occ` is discharged with `xmin = 1/2`, `M = 2`, `ρ = n = T = 1`,
  `Θ = 0`.
- `Wocc_val`: `Wocc(4) = 4 + 2√8` there.
- `not_mono_negM`: negative control. With `M = −1` the width is not monotone, so `Wocc_mono`'s hypothesis `0 ≤ M` is
  needed.
- `hlo_occ_parL` and `hup_occ_parL`: positive controls on the nonempty interval `[0, 1)`. Horizon `1`, `L = 2`, all
  hypotheses discharged, including the good events (P0208's `goodV_parL`), `Fits` and activity.
- **Two threads (`par2`: `D = 2`, rates `x = (1/2, 1/8)`, `Bt = (8, 1, 1, …)`, the copy in thread `1`, `thr0 = 1`).**
  `Pool.P0222.Tests.widV_occ_par2`: every occupancy hypothesis of `widV_le_occ` is discharged with `M = 2 < 1/xmin = 8`,
  `ρ = 8`, `T = 8`, `n = 1`, `Θ = 1`. Thread `1` attains `1/x_1 = T/(n·Bt 1) = 8`, and the occupancy term
  `Θ·ρT/n = 64` is positive. So the bound is `16 + 2√(2m + 64)` for every interval. `Pool.P0222.Tests.Wocc_lt_floor`:
  at length `1000` this is strictly below P0208's rate-floor width `16 + 2√8000` (`widV_le_len` with `xmin = 1/8`).
  This shows the thread benefit on an instance. The good-event and `Fits` hypotheses of `hlo_occ`/`hup_occ` are
  instantiated only on `parL`; on `par2` only the width lemma is instantiated.


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: Tests.lean (all tests)
Problem: Every test uses P0203's one-thread instance parL with xmin = 1/2 = xr 0 and M = 2 = 1/xmin, Θ = 0 and D = 1. The feature that distinguishes Wocc from P0208's existing length-only width hlo_len, a variance part with M < 1/xmin coming from thread-dependent rates (hx with TT/(nn·Bt i) for i ≥ 1), is never instantiated. The occupancy term Θ·ρTT/nn is always 0. A multi-thread parameter check (e.g. D = 2, xr = (1/2, 1/8), Bt = (8, 1), TT = 8, M = 2, ρ = 8, xmin = 1/8, which satisfies hx0/hx/hρ by hand) would show the hypotheses admit M < 1/xmin. Not a defect of the statements.
Author (round 1): [fixed] Added a two-thread instance par2 (D = 2, xr = (1/2, 1/8), Bt = (8, 1, 1, ...), copy in thread 1 with thr0 = 1) and Pool.P0222.Tests.widV_occ_par2, which instantiates widV_le_occ with every occupancy hypothesis discharged: M = 2 < 1/xmin = 8, rho = 8, T = 8, n = 1, Theta = 1. Thread 1 attains 1/x_1 = T/(n*Bt 1) = 8, and Bt 0 = 8 <= rho*Bt 1. Pool.P0222.Tests.Wocc_lt_floor shows the thread benefit numerically: at length 1000, Wocc = 16 + 2*sqrt(2064) is strictly below P0208's rate-floor width 16 + 2*sqrt(8000).
Reviewer A (round 1): resolved — Tests.lean now has par2 (D = 2, xr = (1/2, 1/8), Bt = (8, 1, …), thr0 = 1) and widV_occ_par2, which discharges hx0, hx (inside the thread range at i = 1: 8 ≤ max 2 (8/(1·Bt 1)) = 8, and xrN = 1 beyond D), hρ and hB with M = 2 < 1/xmin = 8 and a positive occupancy term Θ·ρ·TT/nn = 64. I read the proof cases.
Reviewer B (round 1): resolved — Checked Tests.lean. par2 has D = 2, xr = (1/2, 1/8), Bt = (8, 1, 1, …), E = 0, thr0 = 1. widV_occ_par2 instantiates widV_le_occ with M = 2 < 1/xmin = 8, and every occupancy hypothesis is discharged, including hx at i = 1 inside the thread range (8 ≤ max 2 (8/1)) and hρ (Bt 0 = 8 ≤ 8·Bt 1). The occupancy term is positive (Θ·ρ·TT/nn = 64). Wocc_lt_floor shows the width is strictly below the rate-floor width at length 1000.
Reviewer C (round 1): resolved — Tests.widV_occ_par2 instantiates widV_le_occ on a two-thread instance (D = 2, xr = (1/2, 1/8), Bt = (8, 1, ...)) with every occupancy hypothesis discharged, with M = 2 < 1/xmin = 8 and a positive occupancy term. Wocc_lt_floor shows numerically that the width is strictly below the rate-floor width.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean (all tests)
Problem: As in step 1: the tests instantiate only the one-thread parL with M = 1/xmin and Θ = 0, so the thread benefit (M < 1/xmin admissible under hx/hx0/hρ) is not exhibited in Lean. By hand it is admissible, e.g. D = 2, xr = (1/2, 1/8), Bt = (8, 1), TT = 8, M = 2, ρ = 8. The description already says the parameter conditions are checked only on the test instance, so this is test coverage, not a defect.
Author (round 1): [fixed] Same fix as B1: widV_occ_par2 exhibits M < 1/xmin in Lean under hx0/hx/hrho with D = 2, and Wocc_lt_floor compares it with the rate-floor width.
Reviewer A (round 1): resolved — Same revision: M < 1/xmin is exhibited in Lean under the occupancy hypotheses (widV_occ_par2), and Wocc_lt_floor compares numerically with P0208's rate-floor width (16 + 2√2064 < 16 + 2√8000).
Reviewer B (round 1): resolved — Same fix as B1: the D = 2 instance exhibits M < 1/xmin in Lean.
Reviewer C (round 1): resolved — Same fix as B1. M < 1/xmin is now exhibited in Lean under hx0/hx/hρ (widV_occ_par2).

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean (all tests)
Problem: No test exercises the multi-thread case: every instance is P0203's parL with D = 1 and Θ = 0, so the occupancy part Θ·ρ·T/n of Wocc vanishes and hx is only checked for indices beyond the thread range (where xrN = 1). The positive controls therefore do not show that the occupancy hypotheses (Bt(i−1) ≤ ρ·Bt i, 1/x_i ≤ max(M, T/(n·Bt i)) for 1 ≤ i < D) are satisfiable together with nonzero thread benefit. Not a defect of the statements (they are compositions of merged lemmas), but the description should not present the tests as exercising the thread benefit, or a D ≥ 2 instance of widV_le_occ should be added.
Author (round 1): [fixed] widV_occ_par2 checks hx inside the thread range: i = 1 with xrN = 1/8 and 8 <= max 2 (8/(1*Bt 1)) = 8. The occupancy term Theta*rho*T/n = 64 is positive there. PR.md now states that the good-event/Fits parts of hlo_occ/hup_occ are instantiated only on the one-thread parL, and that on par2 only the width lemma is instantiated.
Reviewer A (round 1): resolved — hx is checked inside the thread range (i = 1, xrN = 1/8) with a positive occupancy term; per the author's answer, the description limits the good-event/Fits instantiations of hlo_occ/hup_occ to the one-thread parL, which is accurate (par2 instantiates only widV_le_occ).
Reviewer B (round 1): resolved — widV_occ_par2 checks hx inside the thread range (i = 1, xrN = 1/8) with a positive occupancy term. PR.md now says that the good-event/Fits parts of hlo_occ/hup_occ are instantiated only on the one-thread parL and that only the width lemma is instantiated on par2, so the tests are not overstated.
Reviewer C (round 1): resolved — widV_occ_par2 checks hx inside the thread range: at i = 1, xrN = 1/8, and 8 ≤ max 2 (8/(1·Bt 1)) holds with equality. The occupancy term Θ·ρT/n = 64 is positive. The copy (E = 0, thr0 = 1) really migrates from thread 1 to thread 0 at unit 8, so the occupancy bound is exercised. The author says PR.md now limits the good-event/Fits instantiations to parL.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean (all tests)
Problem: Carried from step 1, and mitigated by the description, which states that the instance has one thread and Θ = 0: no test exercises D ≥ 2. So the occupancy term Θ·ρT/n is never positive in a checked instance, and hx is never checked inside the thread range. An instance with D ≥ 2 would strengthen the positive control. This is not a defect of the statements.
Author (round 1): [fixed] Same fix as C1: a D = 2 instance with positive occupancy term (widV_occ_par2) and the numeric comparison (Wocc_lt_floor). The test description in PR.md is updated accordingly.
Reviewer A (round 1): resolved — Same fix as C1: a D = 2 instance with Θ·ρT/n = 64 > 0, plus the numeric comparison Wocc_lt_floor.
Reviewer B (round 1): resolved — Same fix as C1: D ≥ 2 instance with positive Θ·ρT/n, plus a numeric comparison with the rate-floor width.
Reviewer C (round 1): resolved — Same fix as C1: a D = 2 instance with a positive occupancy term, plus the numeric comparison Wocc_lt_floor.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct compositions of merged lemmas: Wocc is P0208's occupancy width with thr0 bounded by Θ and the range part bounded via the rate floor; hlo_occ derives the entry condition from activity; hup_occ applies it on [E c, e). The horizon-T limitation and the inherited hypotheses are stated up front. The only issues (B1, B2, C1, C2: test coverage of the multi-thread case) were fixed by the D = 2 instance par2 (widV_occ_par2 with M < 1/xmin and a positive occupancy term) and the numeric comparison Wocc_lt_floor, which I checked in Tests.lean.
- Reviewer B: accept — The statements correctly compose merged lemmas (P0208's widV_le_sqrt_occ and hlo_of_good, P0218's hup_rec) into one monotone width Wocc for both slot tails. The description matches the Lean and states its limitations. The only issues were about test coverage, and the revision fixes them with a two-thread instance whose hypotheses are all discharged.
- Reviewer C: accept — The statements are correct compositions of merged lemmas (P0208 widV_le_sqrt_occ, hlo_of_good; P0218 hup_rec), and the description matches the Lean. The only issues were test coverage. The revision adds a two-thread instance where the thread benefit (M < 1/xmin, positive occupancy term) is exercised, and a numeric comparison with the rate-floor width.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands