# P0249: lemma — P0186's walk needs its (b″)-margin condition hΛ only at REACHABLE ages m ≤ lenOf j (P0238's deterministic lifetime of thread j, via P0171's occupancy): run_bound_mix_age, and P0235's run_bound_occ (ALG withAlg) and P0242's run_bound_occ (ALG withAlgG) re-derived with hΛ restricted to m ≤ lenOf j; motivation (argued, not proved in Lean): P0235/P0242's unrestricted hΛ (Λ'(j,m) ≥ Wocc(m) for EVERY age m; only Wocc's unboundedness is kernel-checked) is incompatible with P0238's clock-bounded margins Λ ≤ Λbar(curT)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0186's walk needs its (b″)-margin condition hΛ only at REACHABLE ages m ≤ lenOf j (P0238's deterministic lifetime of thread j, via P0171's occupancy): run_bound_mix_age, and P0235's run_bound_occ (ALG withAlg) and P0242's run_bound_occ (ALG withAlgG) re-derived with hΛ restricted to m ≤ lenOf j; motivation (argued, not proved in Lean): P0235/P0242's unrestricted hΛ (Λ'(j,m) ≥ Wocc(m) for EVERY age m; only Wocc's unboundedness is kernel-checked) is incompatible with P0238's clock-bounded margins Λ ≤ Λbar(curT)
tags: walk, margins, assembly, upper-bound
depends: P0186, P0235, P0242, P0238, P0171, P0065, P0222

**Limitations up front.**
- Interface change and re-derivation only; no new probability or expectation. The re-derived theorems have EXACTLY
  the hypotheses of P0186's `run_bound_mix`, P0235's `run_bound_occ` and P0242's `run_bound_occ`, except that `hΛ`
  is weakened to ages `m ≤ Pool.P0238.lenOf Θn T Bt j`. They also take a natural number `Θn` bounding every `thr0`
  (`hΘn`). Their conclusions are identical.
- This removes ONE of two obstructions to a margin family that satisfies P0235/P0242 and P0238 together. A second
  obstruction remains, and it is NOT addressed here (CLAIMED, analysed in the description of the follow-up). P0238's clock
  hypothesis reads the thread at round `c`, while the margin link `hΛ'` of P0235/P0242 reads it at `c + 1`. At a
  copy's last round before a coarse restart these differ.
- No concrete margin family is given here.

**Why.** For the final assembly (P0166's C11) the rule margins `Λ x c` must satisfy two merged interfaces at once:
- P0235/P0242's `hΛ'` (margins dominate `Λ'(curT(c+1), age)`) and `hΛ : ∀ j m, Ψ + α + Γ + WB(m) + Wocc(m) + w j ≤
  Λ' j m`, for EVERY age `m`;
- P0238's `hΛ : ∀ x c, Λ x c ≤ Λbar(curT x c)` with a per-thread constant `Λbar j` (antitone), which its count bound
  charges per copy.

P0222's `Wocc(m)` is unbounded in `m` (kernel-checked: `Pool.P0249.Tests.Wocc_unbounded`). So the unrestricted `hΛ`
forces `Λ'(j, m) → ∞` with the age (kernel-checked for the bounded margin family below:
`Pool.P0249.Tests.restricted_not_unrestricted`). The further step, that through `hΛ'` (quantified over every copy `c`,
e.g. a thread-0 copy at large ages) this is incompatible with any finite `Λbar`, is ARGUED here in prose, not proved in
Lean. The walk never
needs ages a copy cannot reach. `hΛ` is used only at a (b″)-record of thread `j = curT c e` (P0186's `outMix_bev`), and
there the copy is `e − E c` rounds old. `curT` is a DETERMINISTIC function of the copy and the round (P0065), and P0171
bounds the rounds a copy spends in each thread `i ≥ 1` by `Bt(i−1)`. So `e − E c ≤ Σ_{i∈[j,Θn]} Bt(i−1)` for `j ≥ 1`
(and `≤ T` for `j = 0`), in the actual run and in every forced run alike. With the restriction a margin bounded per thread becomes admissible for the walk, e.g.
`Λ'(j, m) = Cst_j + Wocc(lenOf j) + w j` with a PER-THREAD constant `Cst_j ≥ Ψ + α + Γ + WB(lenOf j)` (this needs `WB`
monotone, so that `WB(m) ≤ WB(lenOf j)` at reachable ages; `hΛ` also contains `WB(m)`, which grows with `m`).

**Proved (`Pool/P0249/AgeWalk.lean`).**
- `Pool.P0249.age_le`: if `E c ≤ e`, `thr0 c ≤ Θn` and `curT c e = j ≥ 1`, then
  `e − E c ≤ Σ_{i∈[j,Θn]} Bt(i−1)` (P0171's `card_curT_eq_le` summed over the threads `[j, Θn]` that the rounds of
  `[E c, e)` visit, by `curT_mono`/`curT_le_thr0`). This is P0238's `life_le` with no run.
- `Pool.P0249.age_le_lenOf`: `e − E c ≤ lenOf Θn T Bt (curT c e)` for `E c ≤ e ≤ T`.
- **`Pool.P0249.run_bound_mix_age`**: P0186's `run_bound_mix` with `hΛ` only for `n ≤ lenOf Θn T Bt j`. In the
  (b″)-record case the record's level is `i = min (curT c e) (D − 1) = curT c e` (P0186's `outMix_bev`, `curT ≤ thr0
  < D`), and its age is `≤ lenOf i` by `age_le_lenOf`.
- **`Pool.P0249.run_bound_occ_age`**: P0235's `run_bound_occ` (ALG `withAlg`) via `run_bound_mix_age`.
- **`Pool.P0249.run_bound_occG_age`**: P0242's `run_bound_occ` (ALG `withAlgG`, the one P0236's finite twin
  simulates) via `run_bound_mix_age`.

**Tests (`Pool/P0249/Tests.lean`).**
- `Wocc_unbounded`: for `L, M > 0`, `Wocc` exceeds every bound. This is why the unrestricted `hΛ` cannot coexist with
  per-thread margin bounds.
- A two-thread instance (`D = 2`, epochs `BtA = (2, 1, …)`, a copy entering thread `1` at round `0`):
  `canonT_one`, `curT_one` (the copy is in thread `1` at round `1`), **`age_le_instance`** (an application of `age_le`
  with `j = 1 ≥ 1`: age `1 ≤ Bt 0 = 2`), `lenOf_one` (`lenOf 1 10 BtA 1 = 2 < T = 10`), **`age_le_lenOf_instance`**.
- **`restricted_not_unrestricted`**: for `L, M > 0`, the per-thread bounded margin `Λ'(j, m) := C + Wocc(lenOf j)` (constant
  in the age) satisfies the RESTRICTED condition `∀ j m, m ≤ lenOf j → Wocc m + C ≤ Λ' j m`, and the UNRESTRICTED one
  fails (via `Wocc_unbounded`). **`restricted_instance`**: the same on the two-thread instance, thread `1` (`lenOf = 2`).
  This is the regime the PR is about, shown on the margin condition itself (not on `run_bound_mix_age`'s conclusion).
- Joint satisfiability of `run_bound_mix_age` on P0186's degenerate test instance (two copies, one thread, horizon 2,
  all sampled, no retirement, zero data), with `Θn = 0`. With `D = 1` the restriction is `n ≤ lenOf 0 = T` and changes
  nothing there. A full instantiation of `run_bound_mix_age` (or of `run_bound_occ_age`/`run_bound_occG_age`) with
  `D ≥ 2` and a nonzero margin is NOT given; the multi-thread content is tested on `age_le`/`age_le_lenOf` and on the
  margin condition above.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: No test exercises the regime that motivates the PR: a per-thread-bounded margin Λ' (e.g. Λ'(j, m) = constant(j)) satisfying the RESTRICTED hΛ with an unbounded width such as Wocc, while the unrestricted hΛ fails for the same Λ'. The only instance of run_bound_mix_age is the all-zero degenerate one, where restricted and unrestricted hΛ coincide. A small test showing that some bounded Λ' meets `∀ j m, m ≤ lenOf Θn T Bt j → Wocc m + C ≤ Λ' j m` (and violates the unrestricted form, via Wocc_unbounded) would make the claimed benefit checkable.
Author (round 1): [fixed] Added Tests.restricted_not_unrestricted: for L, M > 0 the per-thread bounded margin Λ'(j,m) := C + Wocc(lenOf j) (constant in the age) satisfies the restricted condition ∀ j m, m ≤ lenOf j → Wocc m + C ≤ Λ' j m (by Wocc_mono) and violates the unrestricted one (via Wocc_unbounded). Tests.restricted_instance shows the same on a two-thread instance, thread 1, lenOf = 2 < T = 10.
Reviewer A (round 1): resolved — Tests.restricted_not_unrestricted proves that the per-thread bounded margin C + Wocc(lenOf j) meets the restricted condition (Wocc_mono) and fails the unrestricted one (Wocc_unbounded). Tests.restricted_instance shows the same on a concrete thread 1 with lenOf = 2 < T = 10. I read both proofs.
Reviewer B (round 1): resolved — Tests.restricted_not_unrestricted (gate-printed) shows that the age-constant margin C + Wocc(lenOf j) satisfies the restricted condition (via Wocc_mono) and fails the unrestricted one for L, M > 0. Tests.restricted_instance does the same on thread 1 with lenOf 1 = 2 < T = 10. I read the proofs. The second conjunct of restricted_not_unrestricted is a trivial le_rfl, which is harmless.
Reviewer C (round 1): resolved — Tests.restricted_not_unrestricted (gate-printed) shows the bounded margin C + Wocc(lenOf j) meets the restricted condition and fails the unrestricted one for L, M > 0. Tests.restricted_instance does the same on thread 1 with lenOf = 2 (lenOf_one).

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean
Problem: (From step 1.) The only joint-satisfiability instance of run_bound_mix_age is P0186's all-zero instance, where restricted and unrestricted hΛ coincide. No test exhibits a per-thread-bounded Λ' satisfying the restricted hΛ with an unbounded width (e.g. Wocc), which is the regime the PR is about.
Author (round 1): [fixed] Same fix as A1 (restricted_not_unrestricted, restricted_instance). A full instantiation of run_bound_mix_age with D ≥ 2 and a nonzero margin is still not given; the PR's Tests section now says so explicitly and points to the tests of age_le, age_le_lenOf and the margin condition.
Reviewer A (round 1): resolved — Same tests as A1. A D ≥ 2 instantiation of run_bound_mix_age itself is still missing, but the PR now says so, and the content that is new relative to P0186 (the age bound and the restricted margin condition) is exercised on a two-thread instance.
Reviewer B (round 1): resolved — Same tests as A1 cover the regime that is new relative to P0186. The remaining D = 1-only instantiation of run_bound_mix_age is disclosed, and run_bound_mix_age is P0186's statement with a weaker hypothesis.
Reviewer C (round 1): resolved — The content that is new relative to P0186 (age bound, restricted margin condition) is now exercised on a two-thread instance. The missing D ≥ 2 instantiation of run_bound_mix_age itself is disclosed in the description.

### Issue A3 (reviewer A, severity minor)
Location: PR.md title
Problem: 'contradicts P0238's clock-bounded margins' is supported in Lean only through Wocc_unbounded. The step from there to a contradiction with hΛ' and Λ ≤ Λbar is informal (sound on paper). The description could mark it as argued rather than proved.
Author (round 1): [fixed] Title and Why now mark the incompatibility as argued, not proved in Lean. Only Wocc's unboundedness (Wocc_unbounded) and the failure of the unrestricted condition for the bounded margin family (restricted_not_unrestricted) are kernel-checked.
Reviewer A (round 1): resolved — The revised title in the gate header reads 'motivation (argued, not proved in Lean)' and names what is kernel-checked (Wocc's unboundedness).
Reviewer B (round 1): resolved — The gate-printed title now reads 'motivation (argued, not proved in Lean) ... is incompatible with' and names Wocc's unboundedness as the kernel-checked part.
Reviewer C (round 1): resolved — The revised title reads 'motivation (argued, not proved in Lean) ... is incompatible with' and names Wocc's unboundedness as the only kernel-checked part.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean
Problem: No test exercises the new restriction for a thread j ≥ 1. The only run_bound_mix_age instance has D = 1, so hΛ is guarded only by n ≤ lenOf 0 = T. Nothing exhibits a case where the restricted hΛ holds while the unrestricted one fails, for example Λ'(1, m) bounded with lenOf 1 < T. age_le's own example (Bt = (2,1,…), age 1 ≤ 2) is a decide on numbers, not an application of age_le. The new instance theorems are not instantiated. Coverage only; the statements are sound.
Author (round 1): [fixed] Added a D = 2 instance with epochs BtA = (2,1,…) and a copy entering thread 1 at round 0. canonT_one and curT_one compute its thread. age_le_instance is an actual application of age_le with j = 1, replacing the numeric decide example. age_le_lenOf_instance applies age_le_lenOf. lenOf_one shows lenOf 1 = 2 < T = 10, so the restriction bites for thread 1. restricted_instance shows a bounded margin meeting the restricted condition but not the unrestricted one on that thread. run_bound_occ_age and run_bound_occG_age are still not instantiated (stated in PR.md).
Reviewer A (round 1): resolved — age_le_instance and age_le_lenOf_instance now apply the lemmas to a concrete copy in thread 1 (curT_one, canonT_one), lenOf_one gives lenOf 1 = 2 < T, and restricted_instance exercises the restriction for j = 1.
Reviewer B (round 1): resolved — age_le_instance and age_le_lenOf_instance are genuine applications of age_le / age_le_lenOf to a copy whose current thread is 1 (curT_one via canonT_one, D = 2, Bt = (2,1,…)). lenOf_one gives lenOf 1 = 2 < T = 10, so the restriction bites. restricted_instance exhibits the restricted-but-not-unrestricted margin on that thread. The non-instantiation of the occ theorems is disclosed.
Reviewer C (round 1): resolved — age_le_instance and age_le_lenOf_instance (Tests.lean, lines 46–59) apply age_le and age_le_lenOf to a concrete copy whose current thread is 1 (curT_one). lenOf_one gives lenOf 1 = 2 < T = 10, so the restriction bites.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean
Problem: Carried from step 1. No test exercises the restriction for a thread j ≥ 1: the only run_bound_mix_age instance has D = 1, so the guard is n ≤ lenOf 0 = T. The 'example of the age bound' is a decide on numbers, not an application of age_le. run_bound_occ_age / run_bound_occG_age are not instantiated. Coverage only.
Author (round 1): [fixed] Same fix as B1.
Reviewer A (round 1): resolved — Same fix as B1. The remaining non-instantiation of the occ theorems is disclosed.
Reviewer B (round 1): resolved — Same fix as B1. The decide example is replaced by a real application of age_le.
Reviewer C (round 1): resolved — Same fix as B1. The non-instantiation of run_bound_occ_age and run_bound_occG_age is disclosed.

### Issue B3 (reviewer B, severity minor)
Location: PR.md title / Why
Problem: The title asserts that the unrestricted hΛ 'contradicts' P0238's clock-bounded margins. In Lean only Wocc_unbounded is proved; the contradiction (via a thread-0 copy at large ages through hΛ') is argued in prose. The argument is correct, but the description should mark it as CLAIMED/argued rather than proved, as it already does for the second obstruction.
Author (round 1): [fixed] Title now reads 'motivation (argued, not proved in Lean) … is incompatible with'. The Why section marks the step through hΛ' as argued in prose and lists exactly what is kernel-checked.
Reviewer A (round 1): resolved — The title is rephrased as argued. The kernel-checked parts are named.
Reviewer B (round 1): resolved — The title (as printed by the gate) now marks the incompatibility as argued, not proved in Lean.
Reviewer C (round 1): resolved — Title and Why now mark the incompatibility as argued, not proved.

### Issue B4 (reviewer B, severity minor)
Location: PR.md Why (last sentence)
Problem: The admissible margin 'Λ'(j, m) = Cst + W(min m (lenOf j)) + w j' omits the WB(m) term of hΛ, which grows with m. It works only if Cst is per-thread and includes WB(lenOf j) (plus Ψ + α + Γ). Wording should say so.
Author (round 1): [fixed] Wording corrected. The admissible margin is now Λ'(j,m) = Cst_j + Wocc(lenOf j) + w j with a per-thread constant Cst_j ≥ Ψ + α + Γ + WB(lenOf j). This requires WB to be monotone, which the text states, together with the fact that hΛ contains WB(m).
Reviewer A (round 1): resolved — The author reports the admissible margin is now Cst_j + Wocc(lenOf j) + w j with Cst_j ≥ Ψ + α + Γ + WB(lenOf j), assuming WB monotone. This is mathematically correct for hΛ restricted to m ≤ lenOf j.
Reviewer B (round 1): resolved — The corrected admissible margin Λ'(j,m) = Cst_j + Wocc(lenOf j) + w j, with Cst_j ≥ Ψ + α + Γ + WB(lenOf j) and WB monotone, is exactly what the restricted hΛ needs for m ≤ lenOf j (Wocc and WB monotone). I could not open the revised PR.md in this workspace, so this rests on the author's quoted text, which is mathematically correct and matches what both other reviewers report.
Reviewer C (round 1): resolved — The admissible margin is now stated with a per-thread constant Cst_j ≥ Ψ + α + Γ + WB(lenOf j) and WB monotone. That is correct for hΛ restricted to m ≤ lenOf j.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean
Problem: No test exhibits the new content. The only instantiation of run_bound_mix_age is a one-thread (D = 1) instance, where lenOf 0 = T and the restricted hΛ is no weaker than in practice. The 'age bound on an instance' example is a decide on a numeric sum and never applies age_le or age_le_lenOf. A test with D ≥ 2 would show the PR's point: age_le on a concrete copy, and a margin Λ that violates the unrestricted hΛ but satisfies the restricted one (e.g. Λ j m := RHS(lenOf j) for j ≥ 1).
Author (round 1): [fixed] Added the D = 2 tests: age_le_instance and age_le_lenOf_instance apply the lemmas on a concrete copy in thread 1. restricted_not_unrestricted and restricted_instance give a margin (Λ' 1 m = Wocc(lenOf 1)) that fails the unrestricted hΛ-type condition and satisfies the restricted one.
Reviewer A (round 1): resolved — The D = 2 tests apply age_le and age_le_lenOf, and exhibit a margin that fails the unrestricted condition and satisfies the restricted one (restricted_instance).
Reviewer B (round 1): resolved — The D = 2 tests (age_le_instance, age_le_lenOf_instance, lenOf_one, restricted_instance) apply the new lemmas on a concrete copy in thread 1 and exhibit a margin that separates the restricted from the unrestricted condition.
Reviewer C (round 1): resolved — The D = 2 tests apply age_le and age_le_lenOf on a concrete copy. restricted_instance gives a margin that satisfies the restricted condition but not the unrestricted one.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean / PR.md 'Tests' section
Problem: The age-bound 'example' does not invoke age_le or age_le_lenOf (it is a decide on Σ_{i∈Icc 1 1} Bt(i−1) ≥ 1). The only instantiation of run_bound_mix_age is a D = 1 instance, where lenOf 0 = T and the restriction does not change anything. No test shows a margin that fails the unrestricted hΛ but satisfies the restricted one on a multi-thread instance, which is the PR's point.
Author (round 1): [fixed] The numeric decide example is replaced by age_le_instance, an application of age_le. The multi-thread restricted-versus-unrestricted margin test is added (restricted_instance). PR.md states that run_bound_mix_age itself is instantiated only on the D = 1 instance.
Reviewer A (round 1): resolved — The decide example is replaced by age_le_instance, and a multi-thread restricted-versus-unrestricted test is added. The D = 1-only instantiation of run_bound_mix_age is disclosed.
Reviewer B (round 1): resolved — The decide example is replaced by age_le_instance. A multi-thread restricted-vs-unrestricted test is added, and the D = 1-only instantiation of run_bound_mix_age is disclosed.
Reviewer C (round 1): resolved — The numeric decide example is replaced by a real application of age_le (age_le_instance). A multi-thread restricted-versus-unrestricted test is added. The remaining D = 1-only instantiation of run_bound_mix_age is disclosed.

### Issue C3 (reviewer C, severity minor)
Location: PR.md title
Problem: The title asserts that the unrestricted hΛ 'contradicts P0238's clock-bounded margins'. Only Wocc's unboundedness is kernel-checked (Tests.Wocc_unbounded). The incompatibility itself (via P0235's hΛ' quantified over all c) is a prose argument, so it should be marked CLAIMED or rephrased as 'is incompatible with (argued)'.
Author (round 1): [fixed] Title rephrased to 'is incompatible with (argued, not proved in Lean)'. The Why section separates the kernel-checked parts from the prose argument.
Reviewer A (round 1): resolved — The title is rephrased to 'incompatible with (argued, not proved in Lean)'.
Reviewer B (round 1): resolved — Same as A3/B3: the title is rephrased as argued and incompatible, with the kernel-checked part named.
Reviewer C (round 1): resolved — The title is rephrased as 'incompatible with (argued, not proved in Lean)'.


## Panel 1 (first): final votes
- Reviewer A: accept — The three main theorems are P0186/P0235/P0242's merged statements with one hypothesis weakened (hΛ only at ages ≤ lenOf j), justified by a correct deterministic age bound (age_le via P0171's occupancy). The revision adds two-thread tests that apply age_le and age_le_lenOf and separate the restricted from the unrestricted margin condition, and it rewords the title to mark the motivation as argued. No defect remains.
- Reviewer B: accept — The three re-derived theorems are P0186's run_bound_mix and P0235/P0242's run_bound_occ with only hΛ weakened to reachable ages m ≤ lenOf j (plus a bound Θn on thr0); the conclusions are identical, which I checked by statement diff. age_le/age_le_lenOf correctly sum P0171's occupancy. The revision adds genuine two-thread tests of the age lemmas and of a margin separating the restricted from the unrestricted condition, and marks the motivation as argued rather than proved. No defect remains.
- Reviewer C: accept — The three walk bounds are strict generalizations of merged theorems (P0186's run_bound_mix, P0235's and P0242's run_bound_occ): the margin condition hΛ is weakened to ages ≤ lenOf j, and age_le_lenOf proves that every age the (b″)-record step uses lies in that domain. All issues were minor and are fixed in the revision. Two-thread tests now really apply age_le and age_le_lenOf and separate the restricted from the unrestricted margin condition. The title marks the incompatibility motivation as argued, not proved. The remaining gaps (no D ≥ 2 run of the walk bound, the ALG-specific versions not instantiated) are disclosed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands