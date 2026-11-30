# P0159: lemma — Dwell times of a migrating copy in P0065's threads, and the variance proxy of thread-dependent probe rates (P0150 §1.1, the combinatorial half of N2): a copy stays in a thread i ≥ 1 fewer than Bt(i−1) consecutive units and never returns, so Σ_{u∈[a,b), u≥E c} w(curT c u) ≤ Σ_{i∈[i0, thr0 c]} Bt(i−1)·w(i) + (b−a)·max_{i<i0} w(i); with uncapped Bt(i−1)·w(i) ≤ K0 this is ≤ (thr0 c + 1 − i0)·K0 + (b−a)·W

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Dwell times of a migrating copy in P0065's threads, and the variance proxy of thread-dependent probe rates (P0150 §1.1, the combinatorial half of N2): a copy stays in a thread i ≥ 1 fewer than Bt(i−1) consecutive units and never returns, so Σ_{u∈[a,b), u≥E c} w(curT c u) ≤ Σ_{i∈[i0, thr0 c]} Bt(i−1)·w(i) + (b−a)·max_{i<i0} w(i); with uncapped Bt(i−1)·w(i) ≤ K0 this is ≤ (thr0 c + 1 − i0)·K0 + (b−a)·W
tags: rates, threads, concentration, upper-bound
depends: P0065, P0150, P0158

**What this is.** P0150 (merged note) makes Design Z's probe rate follow a member's **current** thread `curT c u`. Its
§1.1 claims that the importance-weighting variance proxy of any copy on any interval `I` of its life satisfies
`Σ_{u∈I} 1/x_{cur(u)} ≤ Σ_{uncapped i} B_{i−1}/x_i + |I|/x_max` (= `ρR·T/n + |I|/x_max`). This needs one combinatorial
fact about P0065's `curT`, which this PR proves. Combined with P0158 (interval Freedman with clock-determined variance; not imported here) it **should** give the
per-copy width `w(I) = 2√(L·Var(I)) + 2L·max rate⁻¹` of N2. That combination is **CLAIMED**: no declaration of this
PR or of the pool states it; it is left to the assembly.

**Proved (`Pool/P0159/Dwell.lean`).** All under P0065's `BtHyp D Bt`.
- **`Pool.P0159.dwell_lt`**: if `curT c x = curT c y = i ≥ 1` with `E c ≤ x ≤ y`, then `y − x < Bt (i − 1)`.
  - Proof: `(x, x + Bt (i−1)]` contains a multiple `m` of `Bt (i−1)`.
  - If `y ≥ x + Bt (i−1)`, P0065's `curT_le_canonT` and `canonT_le_of_dvd` give `curT c y ≤ i − 1`, a contradiction.
  - Together with monotonicity of `curT` (P0065's `curT_mono`, not restated here), the copy is in thread `i` for one
    contiguous stretch of fewer than `Bt (i−1)` units, and never returns. The proofs need only `dwell_lt`.
- **`Pool.P0159.card_dwell_le`**: in any range `[a, b)`, the units `u ≥ E c` with `curT c u = i ≥ 1` number at most
  `Bt (i − 1)`.
- **`Pool.P0159.sum_weight_le`**: let `w ≥ 0` be weights, `i0 ≥ 1` a threshold (threads `< i0` are "capped"), and
  `W ≥ w i` for every `i < i0`. Then
  `Σ_{u∈[a,b), u≥E c} w (curT c u) ≤ Σ_{i∈[i0, thr0 c]} Bt (i−1)·w i + (b − a)·W`.
  The proof groups the units by current thread. Capped units are bounded by `W`, and thread `i ≥ i0` contributes at
  most `Bt (i−1)` units (`card_dwell_le`).
- **`Pool.P0159.sum_weight_le'`** (P0150's form): if additionally `Bt (i−1)·w i ≤ K0` for every `i ≥ i0`, the bound is
  `(thr0 c + 1 − i0)·K0 + (b − a)·W`. With `w i = 1/x_i`, `x_i = n·Bt i/T` on uncapped threads and ratio
  `Bt (i−1) = ρ·Bt i`, we have `K0 = ρT/n` and `W = 1/x_max`, which is P0150 §1.1's bound with `R ≥ thr0 c + 1 − i0`. This substitution
  is **informal**: no declaration instantiates these rates.

**Tests (`Pool/P0159/Tests.lean`).** The schedule has two threads with `Bt = (2, 1)`
(`Pool.P0159.Tests.hB2`: `BtHyp` holds). A copy enters thread 1 at unit 0.
- `cur0` and `cur2`: it is in thread 1 at units 0 and 1, and in thread 0 at unit 2.
- **`Pool.P0159.Tests.dwell_tight`**: it spends exactly `Bt 0 = 2` units in thread 1. So `card_dwell_le` is attained,
  and the bound cannot be improved to `Bt (i−1) − 1`.
- The next example instantiates `card_dwell_le` on this instance.
- Positive controls for the main results: two examples instantiate `sum_weight_le` and `sum_weight_le'` on the
  same copy (unit weights, `i0 = 1`, `W = 1`, `K0 = 2`; left side 3, bounds 5).
- **Negative control** `Pool.P0159.Tests.thread0_unbounded`: the hypothesis `1 ≤ i` cannot be dropped. A copy entering
  the coarsest thread 0 stays there (P0065's `curT_le_thr0`), so it spends all 3 units of `[0, 3)` there, more than
  `Bt (0 − 1) = Bt 0 = 2`.

**Limitations.**
- Only the combinatorial part of N2. The probabilistic part is P0158, which is under review. Combining them with
  `c u = 1/x_{curT c u}` per copy, and the union over copies, is left to the assembly.
- No statement about rate jumps' cost (P0150 §3 / N4) or about per-thread slot laws (N1).
- The coarsest thread (`i = 0`) has no dwell bound (`Bt (−1)` does not exist). It must be capped (`i0 ≥ 1`), as P0150
  does.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: The tests only instantiate card_dwell_le. The main statements sum_weight_le and sum_weight_le' have no positive control, and there is no negative control (e.g. that the hypothesis 1 ≤ i cannot be dropped: a copy in thread 0 stays forever, so card > Bt 0). Both compile easily (I checked in a scratch file); adding them would document the intended behaviour.
Author (round 1): [fixed] Added positive controls instantiating sum_weight_le and sum_weight_le' on the Bt = (2,1) copy (unit weights, i0 = 1, W = 1, K0 = 2), and the negative control Pool.P0159.Tests.thread0_unbounded: a copy entering thread 0 stays there (curT_le_thr0), spending 3 > Bt(0-1) = 2 units in [0,3), so 1 ≤ i cannot be dropped. PR.md Tests section updated.
Reviewer A (round 1): resolved — Tests.lean now has positive controls for sum_weight_le and sum_weight_le' (lines 54-67, checked) and the gate-printed negative control thread0_unbounded (a thread-0 copy spends 3 > Bt(0−1) units), so 1 ≤ i is shown necessary.
Reviewer B (round 1): resolved — Tests.lean now has positive controls instantiating sum_weight_le and sum_weight_le' on the Bt = (2,1) copy (checked in the current file), and the negative control Pool.P0159.Tests.thread0_unbounded (in the gate report) shows a thread-0 copy spends 3 > Bt(0−1) units in [0,3), so the hypothesis 1 ≤ i cannot be dropped.
Reviewer C (round 1): resolved — Tests.lean now has positive controls instantiating sum_weight_le and sum_weight_le' on the Bt = (2,1) copy, and the negative control thread0_unbounded (gate-printed): a thread-0 copy spends 3 > Bt(0−1) = 2 units, so 1 ≤ i is necessary. I read the new tests; they compile under the gate.

### Issue A2 (reviewer A, severity minor)
Location: Dwell.lean module docstring ('and it never comes back')
Problem: The 'never returns' (monotonicity of curT after entry) is asserted in the docstring but no declaration of this PR states it; the proofs use it only implicitly via the dwell argument. Either cite the P0065 lemma that gives it or rephrase.
Author (round 1): [fixed] Docstring and PR.md now cite P0065's curT_mono for 'never comes back' and state that it is not restated here; the proofs use only dwell_lt.
Reviewer A (round 1): resolved — The Dwell.lean module docstring now attributes 'never comes back' to P0065's curT_mono (which exists) and says it is not restated here.
Reviewer B (round 1): resolved — The module docstring now attributes 'never comes back' to P0065's curT_mono, which exists (P0065/Threads.lean, curT_mono: non-increasing after entry), and says it is not restated here.
Reviewer C (round 1): resolved — The module docstring (Dwell.lean line 10) now cites P0065's curT_mono for 'never comes back' instead of asserting it as a result of this PR.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean / PR.md Tests section
Problem: Carried over from step 1: the tests instantiate only card_dwell_le. The main results sum_weight_le / sum_weight_le' have no positive control, and there is no negative control (the 1 ≤ i hypothesis cannot be dropped: a copy in thread 0 stays forever). Both compile (my scratch file). Documentation/test coverage only.
Author (round 1): [fixed] Same fix as A1 (positive controls for both main results, negative control for 1 ≤ i).
Reviewer A (round 1): resolved — Same revision as A1: both main results instantiated, negative control added.
Reviewer B (round 1): resolved — Same revision as A1: both main results have positive controls and the 1 ≤ i hypothesis has a kernel-checked negative control.
Reviewer C (round 1): resolved — Same fix as A1 (positive controls for both main results, negative control for 1 ≤ i), checked in Tests.lean.

### Issue B1 (reviewer B, severity minor)
Location: PR.md, 'What this is', sentence 'With P0158 (interval Freedman with clock-determined variance), it gives the per-copy width w(I) = 2√(L·Var(I)) + 2L·max rate⁻¹ of N2'
Problem: No declaration of this PR (or of the pool) states this width: P0158 is not merged and is not imported, and the combination with c u = 1/x_{curT c u} is left to the assembly (as the Limitations say). The sentence reads as an established consequence; it should be marked CLAIMED / conditional on P0158 and the assembly.
Author (round 1): [concede] Rephrased: the width w(I) from combining with P0158 is now marked CLAIMED, stating that no declaration of this PR or the pool proves it and that it is left to the assembly.
Reviewer A (round 1): resolved — Conceded; the width w(I) from combining with the unmerged P0158 is now labelled CLAIMED and left to the assembly. The Lean never states it, so the corrected wording matches what is proved.
Reviewer B (round 1): resolved — Conceded and rephrased: the N2 width obtained by combining with the unmerged P0158 is now marked CLAIMED and left to the assembly, which matches what the Lean proves (nothing about P0158).
Reviewer C (round 1): resolved — Conceded and rephrased: the width obtained by combining with P0158 is marked CLAIMED and left to the assembly. PR.md is not in my workspace copy, so I rely on the author's itemized account; the Lean side never claimed it.

### Issue B2 (reviewer B, severity minor)
Location: PR.md, sum_weight_le' bullet, 'which is P0150 §1.1's bound with R ≥ thr0 c + 1 − i0'
Problem: The specialisation to w i = 1/x_i, x_i = n·Bt i/T, Bt(i−1) = ρ·Bt i (giving K0 = ρT/n, W = 1/x_max) is not instantiated by any declaration. It is a correct substitution, but it should be labelled informal (or a one-line corollary added).
Author (round 1): [concede] The specialisation w i = 1/x_i, K0 = ρT/n, W = 1/x_max is now labelled informal in both the PR.md bullet and the module docstring (no declaration instantiates these rates).
Reviewer A (round 1): resolved — The specialisation w i = 1/x_i, K0 = ρT/n, W = 1/x_max is labelled an informal substitution in the docstring (verified: 'no declaration here instantiates these rates') and in PR.md; the substitution is correct.
Reviewer B (round 1): resolved — The specialisation w i = 1/x_i, K0 = ρT/n, W = 1/x_max is now labelled an informal substitution (visible in Dwell.lean's docstring: 'no declaration here instantiates these rates') and in PR.md per the author's answer.
Reviewer C (round 1): resolved — The specialisation w i = 1/x_i, K0 = ρT/n, W = 1/x_max is now labelled an informal substitution (verified in the Dwell.lean docstring, line 19; PR.md per the author's account). The substitution itself is correct.


## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands