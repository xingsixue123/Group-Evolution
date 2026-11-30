# P0250: lemma — ALG's term of P0217/P0234/P0245 (algT for P0225's withAlgG, e.g. the self-rounding ALG of P0236's finite twin) in expectation over P0194's round coins, for fixed sampling/filter bits: a concrete walk-shape family f(m) = A + B√m discharges every walk-shape hypothesis of P0242's per-run bound, giving algT ≤ wE·(T·(A/Bt₀ + B/√Bt₀) + E[Σ_{1≤j<D} ρ(A + B√Bt_j)·nBad_{j−1} + (A + B√Bt_{D−1})·nBad_{D−1}] + E[[G]·Σ_{u<T}((η/2)VR + slT)]) (per-thread weights; thread-dependent rule-margin budget) + wE·T·(P(¬FitA) + P(¬FitF) + 4|ι|(T+1)²e^{−Ls} + 2(T+1)²e^{−Lb} + (|ι|+1)(T+1)²e^{−Lc} + (T+1)²e^{−Lt}); E[nBad_j], E[[G]·ΣV] and the overflow probabilities are NOT bounded here

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: ALG's term of P0217/P0234/P0245 (algT for P0225's withAlgG, e.g. the self-rounding ALG of P0236's finite twin) in expectation over P0194's round coins, for fixed sampling/filter bits: a concrete walk-shape family f(m) = A + B√m discharges every walk-shape hypothesis of P0242's per-run bound, giving algT ≤ wE·(T·(A/Bt₀ + B/√Bt₀) + E[Σ_{1≤j<D} ρ(A + B√Bt_j)·nBad_{j−1} + (A + B√Bt_{D−1})·nBad_{D−1}] + E[[G]·Σ_{u<T}((η/2)VR + slT)]) (per-thread weights; thread-dependent rule-margin budget) + wE·T·(P(¬FitA) + P(¬FitF) + 4|ι|(T+1)²e^{−Ls} + 2(T+1)²e^{−Lb} + (|ι|+1)(T+1)²e^{−Lc} + (T+1)²e^{−Lt}); E[nBad_j], E[[G]·ΣV] and the overflow probabilities are NOT bounded here
tags: assembly, expectation, design-z, walk, upper-bound
depends: P0242, P0234, P0228, P0226, P0222, P0218, P0216, P0231, P0240, P0225, P0186, P0065

**Limitations first.**
- **Fixed sampling/filter bits.** The expectation is over P0194's round coins only. P0217/P0234 take `E_arr` outside.
  `E_arr E[Σ_j nBad_j]` is P0207's `exp_walkRHS_round` territory. Bridging this file's `nbad` (P0242's run:
  `rhD`, `lay`, `zc`, `lev`) to P0207's form (entry-order layout, `levTh`, `rhXR`, `zE`) is **not done**.
  P0207 gives `E[NE·a₀ + Σ Bt(j−1)·nBad·a_j + nBad·c] ≤ NE·a₀ + M·count` with `Bt(j−1)·a_j ≤ M` and `c ≤ M`. This
  family meets that per thread with `Bt(j−1)·a_j ≤ ρ(A + B√Bt_j)` (`weight_le`).
- **Three terms stay open.**
  - `E[[G]·Σ_{u<T}V]`, where `V = (η/2)·VR + slT`. This is P0233/P0243's `vOK`; P0243, in review, bounds it per
    fitting round by `Cb`.
  - `P(¬FitA)`, no overflow of the actual run (P0221 bounds P0217's `ovf`, a related event).
  - `P(¬FitF)`, no overflow of the forced runs of the unsampled comparator copies (not bounded anywhere yet).
- **Whether `A` is √(T/n)·polylog is not checked here.** `A = θ + R(2αT + 2Γ) + (R+1)(2Ls/xmin + 2√(Ls·Θ·ρT/n)) + Lt/κ`
  (`Pool.P0250.AP`) contains P0226's `αT`, which has the horizon term `2δT(2L+1)/η`. For P0225's ρ⋆, `δ = ε`, so `ε`
  must be about `η/T` for `A` to be √(T/n)-scale. `B = (R+1)·2√(Ls·M)` (`BP`). The tests contain an arithmetic scale
  check only (`T = 10⁶`, `n = 100`: the horizon part is `2√(nT)` when `A = √(T/n)`, `B = 1`, `Bt₀ = T/n`).
- **Scale (revised after review).** The rule-margin budget is THREAD-DEPENDENT: `wP i` is exactly P0186's `hw` left
  side for thread `i`, `Σ_{j−1 ≥ i} Bt(j−1)·a_j + c`. So `wP i ≤ D·ρ·(A + B√Bt_{i+1})` (by `weight_le`). The process
  margins (hypothesis `hΛ'`) must dominate `ΛP` at the copy's current thread. These are fine-scale for fine threads,
  not the coarse `B√Bt₀`. The walk's bad-epoch part is charged PER THREAD (`rhs_le_thread`, `walkW`): a bad start of
  thread `j−1` costs `ρ(A + B√Bt_j)`. Two things remain:
  - `ΛP` still contains P0226's `αT` (with its horizon term `2δT(2L+1)/η`), `Wocc(age)` and the B̂ width, as P0242's
    `hΛ` requires.
  - Reaching `√(nT)` from `E[walkW]` needs per-thread bounds on `E[nBad_j]`. The natural input is
    `E[nBad_j] ≲ min(n·polylog, T/Bt_j)`, which gives `Σ_j ρB·min(n√Bt_j, T/√Bt_j) ≤ ρBD√(nT)`. Neither bound is
    proved here. The pathwise bound `nBad_j ≤ T/Bt_j` (number of epoch starts) is not stated.
  - Whether P0194's `Λ` is set to dominate `ΛP` is a parameter choice, not checked here.
- Further hypotheses: `1 ≤ A + B` (for P0186's `hfB` with `Bt(D−1) = 1`), `0 ≤ Θ·(ρ·TT/nn)`. All other hypotheses are
  P0242's `run_bound_occ`'s. (`1 ≤ ρ` is no longer needed and was removed.)
- **Coverage gap (conceded).** `run_bound_param`, `alg_expect_param`, `prob_not_goodAll` and `alg_expect_final` are
  not instantiated on a concrete run, as for P0242/P0235. The joint satisfiability of `hΛ'` (process margins ≥ `ΛP`)
  with `h1`, `hT`, `BtHyp`, the `cstar` facts and P0242's occupancy hypotheses on a `withAlgG` instance is not
  exhibited in Lean. The generic step `alg_expect_of` and the deterministic lemmas (`hbig_P`, `hsmall_P`, `hfB_P`,
  `wP`, `rhs_le_thread`, `walkW`, `Wocc_le`) are instantiated.

**Why.** P0217 reduces the machine's regret to open terms, and P0234/P0246 absorb the probing credit. P0245 plugs
P0236's finite twin in: `algT(twin) ≤ algT(withAlgG … ρStar) + wE·T·ovf`, with "no bound on the self-rounding ALG's
term". P0242 gives the per-run walk bound for `withAlgG`, but with the walk-shape parameters (`ff`, `aa`, `cc`, `w`,
`Λ'`) as hypotheses. P0226/P0235/P0242 all list "whether one parameter family meets all of them" as unchecked. This PR
(1) exhibits such a family and evaluates the walk's right-hand side, and (2) takes the expectation over the round coins
of P0234's `algTerm` for `withAlgG`, with all concentration failures of the good event collected.

**Proved.**
`Pool/P0250/AlgExp.lean`:
- **`Pool.P0250.alg_expect_of`** (generic, any `ParD`): if on a decidable event `G` of the `T`-coin path
  `Σ_{u<T}(aPol − ℓ_u(i)) ≤ rest`, then `algTerm ≤ wE·E[[G]·rest] + wE·T·P(¬G)` (P0228's `marg`; off `G` the gap is
  at most `T`).

`Pool/P0250/WalkParam.lean`:
- `ffP A B m = A + B√m`, `aaP A B Bt j = A/Bt j + B/√(Bt j)`, `ccP = A + B√(Bt(D−1))`, and the thread-dependent budget
  `wP i = Σ_{1≤j<D} [i ≤ j−1]·Bt(j−1)·aaP j + [i ≤ D−1]·ccP` (P0186's `hw` left side of thread `i`).
- `hbig_P` (`m ≥ Bt j > 0 ⇒ f(m) ≤ m·a_j`), `hsmall_P`, `hw_P` (with equality), `hfB_P` (under `Bt(D−1) = 1`,
  `1 ≤ A + B`), `aaP_nonneg`, `ccP_nonneg`.
- **`weight_le`**: `Bt(j−1) ≤ ρ·Bt j ⇒ Bt(j−1)·a_j ≤ ρ(A + B√Bt_j)`. `walkW` (the per-thread weight),
  `walkW_nonneg`.
- **`rhs_le_thread`**: `T·a₀ + Σ_{1≤j<D} Bt(j−1)·nb(j−1)·a_j + nb(D−1)·c ≤ T·(A/Bt₀ + B/√Bt₀) + walkW(nb)`.
- `Wocc_le`: `Wocc(m) ≤ (2Ls/xmin + 2√(Ls·Θ·(ρT/n))) + 2√(Ls·M)·√m` (`sqrt_add_le'`).
- `AP`, `BP` (the constants for P0242's `hf`), `ΛP` (the margins for `hΛ`), `nbad` (P0242's `nBadB` as a real).
- **`run_bound_param`**: P0242's `run_bound_occ` with `ff, aa, cc, w, Λ'` := this family. Every walk-shape hypothesis
  is discharged (`w = wP` thread-dependent). On the good events,
  `Σ_{u<T}(aPt − ℓ_u(i) − V) ≤ T·(A/Bt₀ + B/√Bt₀) + walkW(nbad)`.
- `GoodAll` (the eight path events of P0242's bound as one predicate), `FitA`, `FitF`.
- **`alg_expect_param`**: `algTerm ≤ wE·E[[GoodAll]·(the right side above + Σ_{u<T}V)] + wE·T·P(¬GoodAll)`.
- **`prob_not_goodAll`**: `P(¬GoodAll) ≤ P(¬FitA) + P(¬FitF) + 2·|ι|·2(T+1)²e^{−Ls} + 2(T+1)²e^{−Lb} +
  |ι|(T+1)²e^{−Lc} + (T+1)²e^{−Lc} + (T+1)²e^{−Lt}`, from P0218's `prob_not_goodRec` (slot + forced-run events),
  P0216's `prob_not_goodB`, P0231's `prob_not_ixGood_all`/`_meta` and P0240's `prob_not_goodHT`.
- `split_good` (averaging `C + K·nb + V` on an event; used with `K = 1`, `nb = walkW`).
- **`alg_expect_final`**: the title's bound.

**Tests (`Pool/P0250/Tests.lean`).**
- Positive controls of `hbig_P` (`A = B = 1`, `Bt₀ = 4`, `m = 9`: `f(9) = 4 ≤ 27/4`, with `ffP_9`, `aaP_0` evaluated),
  `hsmall_P`, `hfB_P` and `Wocc_le` at a concrete point (two-thread schedule `bt4`).
- **Negative control** `hbig_fails_short`: for a record shorter than its thread's epoch (`m = 1 < Bt₀ = 4`),
  `f(1) = 2 > 1·a₀ = 3/4`. So `hbig_P`'s hypothesis `Bt j ≤ m` is needed.
- **Thread-dependent budget**: `wP_fine` (`wP 1 = 2`), `wP_coarse` (`wP 0 = 10`), `wP_fine_lt_coarse` on `bt4`.
- `rhs_le_thread` instantiated on `bt4` and `walkW_bt4` (`= 10`, below the coarse `rhs_le` weight `24`).
- Scale check (arithmetic only): `10⁶·(100/10⁴ + 1/√10⁴) = 2·√(100·10⁶)`.
- `alg_expect_of` instantiated on P0194's `par` with `G = True` and the trivial bound `rest = 2`.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: WalkParam.lean / ΛP, wP, run_bound_param (hΛ', application of P0242's hw with w := fun _ => wP)
Problem: The walk-shape family uses a THREAD-INDEPENDENT margin budget w ≡ wP = Σ_{1≤j<D} Bt(j−1)·aa_j + cc, the maximum (i = 0) of P0242's hw left sides; ΛP ignores its thread argument. P0242 allows w i = (its hw left side for thread i), which is ≈ ρ·D·(A + B√Bt_i) for thread i. With wP every rule margin (hΛ'), also on the finest threads, must be ≥ B·√(Bt 0) (Evidence/WPHorizon.lean), i.e. horizon-scale when Bt 0 ≈ T. In P0223/P0238's probing bound each copy pays x_j·(margin), so horizon-scale margins on fine threads cost ≈ n√T, not √(nT). The theorem is correct but its hypothesis hΛ' is only satisfiable with margins that make the combined (ALG + probing) bound uninformative at the √(nT) rate; this should be stated up front, or w should be thread-dependent (w i = Σ_{j>i} Bt(j−1)·aa_j + cc).
Evidence Evidence/WPHorizon.lean: does NOT compile (or was refused): i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
warning: Pool/P0250/WalkParam.lean:455:44: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
warning: Pool/P0250/WalkParam.lean:456:44: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
warning: Pool/P0250/WalkParam.lean:457:44: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
✖ [18749/18750] Building Pool.P0250.EvA1 (2.3s)
error: Pool/P0250/EvA1.lean:10:66: Type mismatch
  wP A B Bt D
has type
  ℕ → ℝ
but is expected to have type
  ℝ
Some required targets logged failures:
- Pool.P0250.EvA1
error: build failed

```lean
-- evidence: other Ev.wP_ge_horizon
import Pool.P0250.WalkParam

open Pool.P0250

/-- With at least two threads, `0 ≤ A`, `0 ≤ B`, positive epochs and `Bt 1 ≤ Bt 0`, the uniform margin budget
`wP` (which `ΛP` adds to EVERY thread's margin, its thread argument being unused) is at least `B·√(Bt 0)`, i.e.
horizon-scale when the coarsest epoch `Bt 0` is of order `T`. -/
theorem Ev.wP_ge_horizon {A B : ℝ} {Bt : ℕ → ℕ} {D : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hpos : ∀ j, 0 < Bt j)
    (h10 : Bt 1 ≤ Bt 0) (hD : 2 ≤ D) : B * Real.sqrt (Bt 0 : ℝ) ≤ wP A B Bt D := by
  unfold wP
  have hb0 : (0 : ℝ) < Bt 0 := by exact_mod_cast hpos 0
  have hb1 : (0 : ℝ) < Bt 1 := by exact_mod_cast hpos 1
  have h1mem : 1 ∈ Finset.Ico 1 D := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  have hsum : (Bt (1 - 1) : ℝ) * aaP A B Bt 1 ≤ ∑ j ∈ Finset.Ico 1 D, (Bt (j - 1) : ℝ) * aaP A B Bt j :=
    Finset.single_le_sum (f := fun j => (Bt (j - 1) : ℝ) * aaP A B Bt j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (aaP_nonneg hA hB j)) h1mem
  have hcc : 0 ≤ ccP A B Bt D := ccP_nonneg hA hB
  have hkey : B * Real.sqrt (Bt 0 : ℝ) ≤ (Bt 0 : ℝ) * aaP A B Bt 1 := by
    unfold aaP
    have hs1 : 0 < Real.sqrt (Bt 1 : ℝ) := Real.sqrt_pos.2 hb1
    have hs10 : Real.sqrt (Bt 1 : ℝ) ≤ Real.sqrt (Bt 0 : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast h10)
    have hs0 : Real.sqrt (Bt 0 : ℝ) * Real.sqrt (Bt 0 : ℝ) = Bt 0 := Real.mul_self_sqrt hb0.le
    have ha : 0 ≤ (Bt 0 : ℝ) * (A / Bt 1) := mul_nonneg hb0.le (div_nonneg hA hb1.le)
    have hbb : B * Real.sqrt (Bt 0 : ℝ) ≤ (Bt 0 : ℝ) * (B / Real.sqrt (Bt 1 : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hs1]
      have := mul_le_mul_of_nonneg_left hs10 (mul_nonneg hB (Real.sqrt_nonneg (Bt 0 : ℝ)))
      nlinarith
    nlinarith
  simp only [Nat.sub_self] at hsum
  linarith

```
Author (round 1): [fixed] w is now thread-dependent. `wP A B Bt D i` is exactly P0186/P0242's hw left side for thread i: Σ_{1≤j<D} [i ≤ j−1]·Bt(j−1)·a_j + [i ≤ D−1]·c. `hw_P` now holds with equality, and `ΛP j m` adds `wP … j` at its thread argument, so hΛ' is checked against the copy's current thread. With the new `weight_le` (Bt(j−1)·a_j ≤ ρ(A + B√Bt_j)), wP i ≤ D·ρ·(A + B√Bt_{i+1}), which is fine-scale on fine threads. Tests: `wP_fine` (= 2), `wP_coarse` (= 10), `wP_fine_lt_coarse` on bt4. Evidence/WPHorizon.lean no longer applies: for i = D−1 the budget is only c = A + B√Bt_{D−1}.
Reviewer A (round 1): resolved — Revision checked: wP now takes the thread argument i and is exactly P0242's hw left side for thread i (finer threads only); ΛP j m adds wP … j, so fine-thread margins no longer carry the coarsest budget. My Evidence/WPHorizon.lean targeted the old thread-independent wP and no longer applies; I withdraw it.
Reviewer B (round 1): resolved — Checked WalkParam.lean: wP now takes the thread i and equals P0186/P0242's hw left side for thread i (lines 34-36); ΛP j m adds wP … j (line 188); run_bound_param passes w := fun j => wP … j (line 280). Fine-thread margins no longer carry the coarsest budget.
Reviewer C (round 1): resolved — Checked in the revision: wP A B Bt D i is exactly the hw left side for thread i (finer threads only), hw_P holds by le_rfl, and ΛP j m adds wP … j at the copy's current thread (min (curT …) (D−1) in hΛ').

### Issue A2 (reviewer A, severity minor)
Location: WalkParam.lean / rhs_le, run_bound_param, alg_expect_param, alg_expect_final
Problem: rhs_le bounds every term Bt(j−1)·aa_j by ρ(A + B√(Bt 0)), so every bad epoch start of every thread is charged at the coarsest scale √(Bt 0). The final bound's walk term is ρ(A + B√(Bt 0))·E[Σ_j nBad_j]; with E[nBad_j] of order n·polylog this is ≈ n·√T (for Bt 0 ≈ T), whereas the per-thread form Σ_j Bt(j−1)·aa_j·E[nBad_{j−1}] ≈ Σ_j min(n, T/Bt_j)·√Bt_j is what reaches √(nT). The loss is avoidable (keep the per-thread sum). Not a correctness defect, but the final form is not informative at the √(nT) rate unless E[Σ nBad] ≪ n; the limitation should be stated.
Author (round 1): [fixed] The main theorems now keep the per-thread weights. The new `rhs_le_thread` bounds the walk right-hand side by T·(A/Bt₀ + B/√Bt₀) + walkW, with walkW = Σ_{1≤j<D} ρ(A + B√Bt_j)·nBad_{j−1} + (A + B√Bt_{D−1})·nBad_{D−1} (`weight_le`, per thread). run_bound_param, alg_expect_param and alg_expect_final are restated with walkW (E[walkW] in the final form). The coarse `rhs_le` is removed. PR.md states the remaining input for √(nT): per-thread bounds E[nBad_j] ≲ min(n·polylog, T/Bt_j), which give Σ_j ρB·min(n√Bt_j, T/√Bt_j) ≤ ρBD√(nT). Neither bound is proved here, and the pathwise bound nBad_j ≤ T/Bt_j is not stated.
Reviewer A (round 1): resolved — rhs_le is removed; rhs_le_thread with walkW charges thread j−1's bad starts ρ(A + B√Bt_j) (weight_le), and run_bound_param / alg_expect_param / alg_expect_final are restated with walkW. The remaining input (per-thread E[nBad_j] bounds) is stated as unproved.
Reviewer B (round 1): resolved — rhs_le is replaced by rhs_le_thread with walkW = Σ_{1≤j<D} ρ(A + B√Bt_j)·nb(j−1) + cc·nb(D−1) (lines 97-98), with the per-thread weight_le; the main theorems are restated with walkW (line 531). The remaining per-thread E[nBad_j] input is stated as unproved.
Reviewer C (round 1): resolved — rhs_le is gone. rhs_le_thread with walkW charges thread j−1's bad starts ρ(A + B√Bt_j) (weight_le), and the main theorems are restated with walkW.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean
Problem: No instance of run_bound_param / alg_expect_param / alg_expect_final with the parameter hypotheses discharged (hΛ', hT, hBt, cstar facts, h1, …); joint satisfiability of the main statements is not exhibited in Lean (only the generic step alg_expect_of and the scalar lemmas are instantiated).
Author (round 1): [concede] Coverage gap conceded and stated in PR.md Limitations ('Coverage gap (conceded)'). run_bound_param, alg_expect_param, prob_not_goodAll and alg_expect_final are not instantiated on a concrete withAlgG run, and the joint satisfiability of hΛ' with h1, hT, BtHyp, the cstar facts and P0242's occupancy hypotheses is not exhibited. The deterministic lemmas (including the new wP, rhs_le_thread, walkW) and alg_expect_of are instantiated.
Reviewer A (round 1): resolved — Conceded and stated as a limitation in PR.md; it is a coverage gap, not a defect, and the deterministic pieces and alg_expect_of are instantiated.
Reviewer B (round 1): resolved — Coverage gap only; conceded and disclosed in PR.md Limitations. The statements are correct implications whose extra hypotheses are parameter-level.
Reviewer C (round 1): resolved — Coverage gap conceded and disclosed in PR.md. This is not a statement defect.

### Issue A4 (reviewer A, severity minor)
Location: PR.md limitations / ΛP, rhs_le
Problem: Step-1 issues 1–2, restated for the description: please add explicitly that (i) since w ≡ wP is thread-independent, hΛ' requires EVERY thread's margin to be ≥ wP ≥ B·√(Bt₀) (Evidence/WPHorizon.lean), and (ii) rhs_le charges each bad epoch at ρ(A + B√Bt₀). So the bound reaches the √(nT) scale only when Bt₀ ≲ T/n (as in the scale check). With Bt₀ ≈ T, both the margin-driven probing cost and the walk term are ≈ n√T. A thread-dependent w i (P0242 allows it) and a per-thread rhs would avoid this.
Evidence Evidence/WPHorizon.lean: does NOT compile (or was refused): i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
warning: Pool/P0250/WalkParam.lean:455:44: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
warning: Pool/P0250/WalkParam.lean:456:44: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
warning: Pool/P0250/WalkParam.lean:457:44: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
✖ [18749/18750] Building Pool.P0250.EvA4 (2.1s)
error: Pool/P0250/EvA4.lean:10:66: Type mismatch
  wP A B Bt D
has type
  ℕ → ℝ
but is expected to have type
  ℝ
Some required targets logged failures:
- Pool.P0250.EvA4
error: build failed

```lean
-- evidence: other Ev.wP_ge_horizon
import Pool.P0250.WalkParam

open Pool.P0250

/-- With at least two threads, `0 ≤ A`, `0 ≤ B`, positive epochs and `Bt 1 ≤ Bt 0`, the uniform margin budget
`wP` (which `ΛP` adds to EVERY thread's margin, its thread argument being unused) is at least `B·√(Bt 0)`, i.e.
horizon-scale when the coarsest epoch `Bt 0` is of order `T`. -/
theorem Ev.wP_ge_horizon {A B : ℝ} {Bt : ℕ → ℕ} {D : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hpos : ∀ j, 0 < Bt j)
    (h10 : Bt 1 ≤ Bt 0) (hD : 2 ≤ D) : B * Real.sqrt (Bt 0 : ℝ) ≤ wP A B Bt D := by
  unfold wP
  have hb0 : (0 : ℝ) < Bt 0 := by exact_mod_cast hpos 0
  have hb1 : (0 : ℝ) < Bt 1 := by exact_mod_cast hpos 1
  have h1mem : 1 ∈ Finset.Ico 1 D := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  have hsum : (Bt (1 - 1) : ℝ) * aaP A B Bt 1 ≤ ∑ j ∈ Finset.Ico 1 D, (Bt (j - 1) : ℝ) * aaP A B Bt j :=
    Finset.single_le_sum (f := fun j => (Bt (j - 1) : ℝ) * aaP A B Bt j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (aaP_nonneg hA hB j)) h1mem
  have hcc : 0 ≤ ccP A B Bt D := ccP_nonneg hA hB
  have hkey : B * Real.sqrt (Bt 0 : ℝ) ≤ (Bt 0 : ℝ) * aaP A B Bt 1 := by
    unfold aaP
    have hs1 : 0 < Real.sqrt (Bt 1 : ℝ) := Real.sqrt_pos.2 hb1
    have hs10 : Real.sqrt (Bt 1 : ℝ) ≤ Real.sqrt (Bt 0 : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast h10)
    have hs0 : Real.sqrt (Bt 0 : ℝ) * Real.sqrt (Bt 0 : ℝ) = Bt 0 := Real.mul_self_sqrt hb0.le
    have ha : 0 ≤ (Bt 0 : ℝ) * (A / Bt 1) := mul_nonneg hb0.le (div_nonneg hA hb1.le)
    have hbb : B * Real.sqrt (Bt 0 : ℝ) ≤ (Bt 0 : ℝ) * (B / Real.sqrt (Bt 1 : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hs1]
      have := mul_le_mul_of_nonneg_left hs10 (mul_nonneg hB (Real.sqrt_nonneg (Bt 0 : ℝ)))
      nlinarith
    nlinarith
  simp only [Nat.sub_self] at hsum
  linarith

```
Author (round 1): [fixed] Both causes are removed in the Lean (thread-dependent wP in ΛP; per-thread walkW in all main theorems; see A1 and A2). PR.md's Limitations now have a 'Scale (revised after review)' item. It says the margin budget at thread i is ≤ D·ρ(A + B√Bt_{i+1}) and each bad start of thread j−1 costs ρ(A + B√Bt_j). It also says what remains: ΛP still contains αT's horizon term, Wocc(age) and the B̂ width, as P0242's hΛ requires, and E[nBad_j] bounds are not proved here.
Reviewer A (round 1): resolved — The two causes are removed in the Lean (A1, A2), and the 'Scale' limitation now names what still depends on parameters (αT's horizon term in A and ΛP, Wocc(age), the B̂ width, unproved E[nBad_j] bounds).
Reviewer B (round 1): resolved — Both causes (thread-uniform budget, coarse-scale charging) are removed in the Lean; the Scale limitation names what still depends on parameters (αT horizon term, Wocc(age), B̂ width, E[nBad_j]).
Reviewer C (round 1): resolved — Both coarse-scale causes are removed in the Lean, and the remaining parameter dependence (αT's horizon term, Wocc, the B̂ width, unproved E[nBad_j]) is stated.

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0250/Tests.lean (coverage of run_bound_param / alg_expect_param / alg_expect_final)
Problem: The three main theorems are never instantiated. alg_expect_final has only parameter-level hypotheses (the events are inside the expectation), so a joint-satisfiability example is possible in principle, but the new coupling hypothesis hΛ' (process margins Λ c u ≥ ΛP, which contains the horizon-scale αT, Wocc(age), widV and the full credit wP) together with h1, hT (Bt 0 ∣ T), cstar/hE/hthr/harm and P0242's occupancy hypotheses is not shown jointly satisfiable on any ParD. Coverage gap, same limitation as P0242; the Lean is correct.
Author (round 1): [concede] Same as A3: the coverage gap is conceded and stated in PR.md. The main theorems are not instantiated on a concrete run, and the joint satisfiability of hΛ' with h1, hT, cstar/hE/hthr/harm and P0242's occupancy hypotheses is not shown on any ParD.
Reviewer A (round 1): resolved — Coverage gap conceded and disclosed in PR.md, the same limitation as P0242; no statement defect.
Reviewer B (round 1): resolved — My coverage issue is conceded and stated in PR.md Limitations; it is not a statement defect, and new deterministic tests (wP_fine, wP_coarse, walkW_bt4) were added.
Reviewer C (round 1): resolved — Same coverage gap as A3: conceded and disclosed.

### Issue C1 (reviewer C, severity minor)
Location: WalkParam.lean / Pool.P0250.rhs_le and its use in run_bound_param / alg_expect_param / alg_expect_final
Problem: rhs_le bounds every thread's walk weight Bt(j−1)·aa_j by the single coarsest constant K = ρ(A + B√Bt0), so the bad-epoch part becomes K·Σ_j nBad_j. P0186/P0153's exact form charges thread j only ≈ 2(A + B√Bt_j). With the merged counts (E[Σ_j nBad_j] ≈ D·Lv·S·2n by P0185, mostly in fine threads) and P0244's parameters (coarsest epoch Bt 0 = 2^(⌊log₂T⌋+1) > T), this term is ≈ ρ·B·√T·n·polylog = n√T·polylog, a factor √n above the √(nT) target. The bound is informative at √(nT) only if Bt 0 ≈ T/n, as in P0150. The Lean is correct, but the simplification may not serve downstream. The coarsest-epoch requirement (or a per-thread version of rhs_le) should be stated.
Author (round 1): [fixed] rhs_le is replaced by the per-thread `rhs_le_thread` in run_bound_param, alg_expect_param and alg_expect_final. Thread j−1's bad starts are charged ρ(A + B√Bt_j) (`weight_le`), so a coarsest epoch Bt₀ > T (P0244) no longer inflates the fine-thread terms. PR.md states the remaining requirement: per-thread E[nBad_j] bounds (≲ min(n·polylog, T/Bt_j)) to reach √(nT); these are not proved here.
Reviewer A (round 1): resolved — Same fix as A2: per-thread rhs_le_thread/walkW; a coarsest epoch Bt₀ > T no longer inflates fine-thread charges.
Reviewer B (round 1): resolved — Same fix as A2: per-thread rhs_le_thread/walkW, so a coarsest epoch Bt₀ > T (P0244) no longer inflates fine-thread charges.
Reviewer C (round 1): resolved — My issue. Fixed by the per-thread rhs_le_thread/walkW; a coarsest epoch Bt₀ > T no longer inflates fine-thread charges. I checked weight_le and walkW's definition.

### Issue C2 (reviewer C, severity minor)
Location: WalkParam.lean / Pool.P0250.ΛP (thread argument `_j` unused) and hw_P / wP
Problem: P0186's hw allows a thread-dependent budget (thread i needs only Σ_{j>i} Bt(j−1)·a_j + c, i.e. the finer threads). The PR picks the thread-independent maximum wP, and ΛP ignores its thread argument. So hΛ' forces EVERY copy's (b″) margin Λ to be ≥ wP ≈ ρ·B·√Bt0 + D·A. With P0244's Bt 0 > T that is ≈ polylog·√T even for finest-thread copies, whereas P0150 needs ≈ √(T/n) there. Downstream probing costs (P0223: Σ_x rate·margin, ≈ T/Bt_j copies at rate ≈ n·Bt_j/T per thread) then become ≈ n·√T·polylog per thread. Not a defect of the statement, but the description should say that the margins are thread-uniform and what that costs, or ΛP/wP should use thread i.
Author (round 1): [fixed] ΛP now uses its thread argument: ΛP j m = … + wP … j, where wP i is P0186's hw left side for thread i (finer threads only), and hw_P holds with equality. Fine-thread copies' margins only need ≈ D·ρ(A + B√Bt_{i+1}) plus the widths. Tests wP_fine/wP_coarse show the difference on bt4.
Reviewer A (round 1): resolved — Same fix as A1: ΛP uses its thread argument via wP … j, and hw_P holds with equality per thread (tests wP_fine = 2 < wP_coarse = 10).
Reviewer B (round 1): resolved — Same fix as A1: ΛP uses its thread argument through wP … j; hw_P holds with equality per thread; tests show wP 1 = 2 < wP 0 = 10 on bt4.
Reviewer C (round 1): resolved — My issue. ΛP now uses its thread argument through wP … j. Tests wP_fine = 2 < wP_coarse = 10 on bt4 show the difference.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean
Problem: Test coverage only: run_bound_param, alg_expect_param, prob_not_goodAll and alg_expect_final are not instantiated. Their joint hypotheses (hΛ' with ΛP, h1, the BtHyp/occupancy conditions together with a withAlgG instance) are not shown satisfiable in the PR. The deterministic pieces (hbig_P, hsmall_P, hfB_P, rhs_le, Wocc_le) and alg_expect_of are tested.
Author (round 1): [concede] Conceded, as A3/B1: stated in PR.md Limitations. New deterministic tests for wP and rhs_le_thread/walkW are added. The main theorems remain uninstantiated.
Reviewer A (round 1): resolved — Conceded and disclosed; new deterministic tests for wP and rhs_le_thread/walkW were added.
Reviewer B (round 1): resolved — Conceded and disclosed coverage gap; deterministic pieces and alg_expect_of are instantiated.
Reviewer C (round 1): resolved — Conceded and disclosed; deterministic tests for the new pieces were added.

### Issue C4 (reviewer C, severity minor)
Location: PR.md Limitations / Pool.P0250.rhs_le, Pool.P0250.ΛP
Problem: Carried from step 1, now against the description. The bad-epoch coefficient ρ(A + B√Bt₀) and the thread-uniform margin budget wP (ΛP ignores its thread argument) are informative at √(nT) only when the coarsest epoch Bt₀ ≈ T/n, which is the scale check's choice. The merged concrete parameters (P0244, Bt 0 = 2^(⌊log₂T⌋+1) > T) give ≈ n√T·polylog through E[Σ_j nBad_j] ≈ n·polylog (P0185) and through margins ≈ √T·polylog for every copy. A one-line limitation, e.g. 'needs Bt₀ = O(T/n), or a per-thread version of rhs_le/wP', would prevent misuse with P0244's parC.
Author (round 1): [fixed] The coarse-scale charging behind the requested limitation is removed (thread-dependent wP, per-thread walkW), so the 'needs Bt₀ = O(T/n)' caveat no longer applies to these two terms. PR.md's 'Scale' limitation states what still depends on parameters: αT's horizon term inside A and ΛP, and the unproved per-thread E[nBad_j] bounds.
Reviewer A (round 1): resolved — The coarse-scale charging behind the requested caveat is gone; the remaining parameter dependence (αT's horizon term, E[nBad_j]) is stated.
Reviewer B (round 1): resolved — The coarse-scale terms that motivated the caveat are gone in the revised Lean; remaining parameter dependencies are listed in the Scale limitation.
Reviewer C (round 1): resolved — The caveat I asked for is moot after the fix, and the description's Scale limitation states what still depends on parameters.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and match the revised description. The two scale issues (thread-uniform margin budget, coarse bad-epoch charging) were fixed in the Lean: wP takes the thread argument and ΛP uses it, and rhs_le_thread/walkW charge per thread. The coverage gap is conceded and disclosed. No valid evidence of a defect stands: my evidence targeted the old wP and no longer compiles; I withdraw it.
- Reviewer B: accept — The Lean statements are correct and mean what the description says. The revision makes the margin budget thread-dependent (wP i = P0242's hw left side for thread i, used in ΛP at the copy's thread) and keeps per-thread weights (rhs_le_thread/walkW) in all main theorems. The remaining gaps (uninstantiated main theorems; E[nBad_j], E[[G]ΣV], overflow probabilities, αT's horizon term) are disclosed limitations, not defects. No valid evidence stands: Evidence/WPHorizon.lean does not compile on the current revision and was withdrawn by its author.
- Reviewer C: accept — The Lean correctly discharges P0242's walk-shape hypotheses with the family A + B√m. After the revision it uses a thread-dependent margin budget (wP … i = the hw left side for thread i, which ΛP uses at the copy's current thread) and per-thread walk weights (rhs_le_thread/walkW). It takes ALG's term in expectation over the round coins with a correct union bound. The open inputs (E[nBad_j], E[[G]ΣV], overflow probabilities, αT's horizon term) and the coverage gap are stated. No valid evidence of a defect stands: the evidence filed for A1/A4 does not compile on the current revision and targets the removed thread-independent wP.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands