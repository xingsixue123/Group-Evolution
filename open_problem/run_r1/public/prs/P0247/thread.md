# P0247: lemma — P0238's count bound of P0228's restD for copy budgets in WINDOW form r x t = ρ₁ + Σ_{[E x, t)} v (the form of a learner's guarantee vs a copy, e.g. P0233/P0243's rOK): the jumps into one thread have window multiplicity ≤ S' (P0223's mult_le), so Σ_{(x,t)∈Wj} r⁺ ≤ |Wj|·ρ₁ + S'·Σ_{[0,T)} v instead of |Wj|·Rb with Rb ≥ ρ₁ + Σ_{[0,T)} v; restD ≤ (P0238's count terms with Rb := ρ₁) + S'·(Σ_j x_j)·Σ_{[0,T)} v on fitting paths (P0238's terms already contain one S'·Σ_{[0,T)} v per thread); in expectation with a PATH-DEPENDENT v: E_T[[G]·restD] ≤ (P0238's terms with Rb := ρ₁ and WITHOUT its S'·Σv term) + 2S'(Σ_j x_j)·E_T[[G]·Σ_{[0,T)} v]

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0238's count bound of P0228's restD for copy budgets in WINDOW form r x t = ρ₁ + Σ_{[E x, t)} v (the form of a learner's guarantee vs a copy, e.g. P0233/P0243's rOK): the jumps into one thread have window multiplicity ≤ S' (P0223's mult_le), so Σ_{(x,t)∈Wj} r⁺ ≤ |Wj|·ρ₁ + S'·Σ_{[0,T)} v instead of |Wj|·Rb with Rb ≥ ρ₁ + Σ_{[0,T)} v; restD ≤ (P0238's count terms with Rb := ρ₁) + S'·(Σ_j x_j)·Σ_{[0,T)} v on fitting paths (P0238's terms already contain one S'·Σ_{[0,T)} v per thread); in expectation with a PATH-DEPENDENT v: E_T[[G]·restD] ≤ (P0238's terms with Rb := ρ₁ and WITHOUT its S'·Σv term) + 2S'(Σ_j x_j)·E_T[[G]·Σ_{[0,T)} v]
tags: counting, threads, probing, upper-bound
depends: P0238, P0223, P0228, P0154

**Limitations first.** Deterministic count terms as in P0238, with the same hypotheses: clock-bounded margins `Λbar`,
P0222's occupancy parameters, and `C_j`, `N_j`, `lenOf` not evaluated for P0150's schedule. The budget's expectation
`E[[G]·Σ v]` is left as a term. For P0225's ALG with `v = vOK` it is `≤ T·Cb(S')` by P0243's `budget_sum` (in
review), which is not plugged in here. No rate is claimed.

**Why.** P0228's `restD` contains `Σ_{(x,t) ∈ Wj j} max 0 (r x t)`, where `r x t` is ALG's guarantee against copy `x`
over `[E x, t)`. P0238's `restD_le` takes `r ≤ Rb` with a constant `Rb`. For a learner, `r x t = ρ₁ + Σ_{[E x,t)} v`
(P0233/P0243: `ρOK + Σ vOK`). The only valid constant is `Rb = ρ₁ + Σ_{[0,T)} v`, which charges the WHOLE horizon
budget to every jump. That gives `Σ_j x_j·S'C_j·Σ_{[0,T)} v`. With `x_j ≈ n·Bt_j/T` and `C_j ≈ T/Bt_j`, each thread
contributes `≈ n·S'·T·(per-round budget)`, which is not `Õ(√(nT))` (CLAIMED bookkeeping, not formalized). The
windows of the jumps into one thread are lead windows of copies active at their rounds, so they overlap at most `S'`
times (P0223's `mult_le`). Their budgets together are `≤ |Wj|·ρ₁ + S'·Σ_{[0,T)} v`, and summed over threads
`2S'(Σ_j x_j)·Σ_{[0,T)} v` replaces `Σ_j x_j S'C_j·Rb`. Under P0234's absorption condition `κ = S'·Σ_j x_j ≤ wE`
this is `≤ 2wE·Σ_{[0,T)} v`.

**Proved (`Pool/P0247/Win.lean`).**
- **`sum_win_le`**: when every thread fits before `T`, for `v ≥ 0`, `ρ₁ ≥ 0`:
  `Σ_{(x,t) ∈ Wj j} max 0 (ρ₁ + Σ_{[E x, t)} v) ≤ |Wj j|·ρ₁ + S'·Σ_{[0,T)} v`. This uses P0154's `sum_windows_eq`
  and P0223's `mult_le`.
- **`restD_le_win`**: P0238's `restD_le` with `r x t = ρ₁ + Σ_{[E x, t)} v` in place of `r ≤ Rb`. The count terms are
  the same, the copy-budget term per thread is `S'C_j·ρ₁ + S'·Σ_{[0,T)} v` (instead of P0238's `S'C_j·Rb`), and
  `hv : ∀ u, 0 ≤ v u` is required. So the right side is P0238's bound with `Rb := ρ₁` plus ONE extra
  `S'·Σ_{[0,T)} v` per thread (P0238's terms already contain one such term, its `S'·V[0,T)`). The proof is P0238's,
  with `sum_win_le` for the budget term.
- **`good_restD_win`**: for `v : (ℕ → RC P) → ℕ → ℝ` (path-dependent, `≥ 0`), `ρ₀, c, ρ₁ ≥ 0` and any event `G`
  implying fits: `E_T[[G]·restD(v(path), …, r = window(v(path)))] ≤ A + B + 2S'(Σ_j x_j)·E_T[[G]·Σ_{[0,T)} v(path)]`.
  Here `A` is P0238's end-rate count term and `B` the credit count terms with `Rb := ρ₁` and without P0238's
  `S'·V[0,T)` term; both `S'·Σ v` terms per thread are in the last summand.

**Tests (`Pool/P0247/Tests.lean`).** On P0223's two-thread instance `par2` (P0238's parameters):
- an `example` of `restD_le_win` with `v ≡ 1`, `ρ₁ = 0`;
- an `example` of `good_restD_win` with a genuinely path-dependent `v` (the index of round `u`'s draw coin) and
  `G` = every thread fits.

Both discharge every hypothesis and show joint satisfiability only. No run with a nonempty `Wj` is computed (same
limitation as P0238's tests).

Comparisons and controls (arithmetic, not run computations):
- `Pool.P0247.Tests.window_term_lt_gen`: for `S' > 0`, `V > 0`, `C ≥ 2`, the per-thread budget term of
  `restD_le_win` (`S'Cρ₁ + S'V`) is strictly below P0238's with `Rb = ρ₁ + V` (`S'C(ρ₁ + V)`).
  `Pool.P0247.Tests.window_term_lt` is a numeric instance (`16 < 36`).
- `Pool.P0247.Tests.overlap_control` (negative control for the multiplicity bound): three windows `[0, 2)` with
  `v ≡ 1` cost 6 in total, more than `S'·V = 2` for `S' = 1`. So the `S'·V` bound needs the multiplicity
  `≤ S'` (P0223's `mult_le`, from `Fits`/`LayOK`). This does not exercise `sum_win_le` itself on a run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: Tests only show joint satisfiability (`example`s). None exhibits the improvement over P0238's restD_le with Rb = ρ₁ + Σ_{[0,T)} v (e.g. an instance with C_j ≥ 2 where the new bound is strictly smaller), and there is no negative control. Coverage only, not a defect.
Author (round 1): [fixed] Added Tests: window_term_lt_gen (for S'>0, V>0, C≥2 the per-thread budget term S'Cρ₁+S'V of restD_le_win is strictly below P0238's S'C(ρ₁+V)), a numeric instance window_term_lt (16 < 36), and a negative control overlap_control (three overlapping windows cost 6 > S'·V = 2 with S'=1, so the multiplicity bound is needed). These are arithmetic comparisons of the bound's terms, not run computations; PR.md says so.
Reviewer A (round 1): resolved — Tests.window_term_lt_gen proves that for S' > 0, V > 0, C ≥ 2 the per-thread window term S'Cρ₁ + S'V is strictly below P0238's S'C(ρ₁ + V). window_term_lt gives a numeric instance, and overlap_control is a negative control showing the S'·V bound needs bounded overlap. These are arithmetic comparisons of the bound's terms, and PR.md says so; sufficient for a minor coverage issue.
Reviewer B (round 1): resolved — New tests window_term_lt_gen (a strict improvement over P0238's Rb form whenever S' > 0, V > 0, C ≥ 2), window_term_lt (16 < 36) and the negative control overlap_control (overlapping windows break the S'·V bound) are in Tests.lean and build. They compare bound terms arithmetically, and the PR says so.
Reviewer C (round 1): resolved — window_term_lt_gen/window_term_lt show the per-thread copy-budget term strictly improves on P0238's Rb form for C ≥ 2, V > 0, and overlap_control is a valid negative control for the multiplicity bound; arithmetic comparisons, stated as such.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title and 'restD ≤ …' sentence
Problem: 'restD ≤ (P0238's count terms with Rb := ρ₁) + 2S'·(Σ_j x_j)·Σ_{[0,T)} v' double-counts if 'P0238's count terms' includes P0238's own S'·Σv term. restD_le_win proves the sharper '+ S'·(Σ_j x_j)·Σ v' over P0238's full terms, or '+ 2S'(Σx_j)Σv' over the terms without the V term (as good_restD_win's B does). The stated bound is weaker than proved, so true; wording only.
Author (round 1): [fixed] PR.md title and the restD sentence now state the proved form: restD ≤ (P0238's terms with Rb := ρ₁) + S'(Σ_j x_j)Σv, noting P0238's terms already contain one S'Σv per thread; and for good_restD_win: (P0238's terms with Rb := ρ₁ and without its S'Σv term) + 2S'(Σ_j x_j)E[[G]Σv].
Reviewer A (round 1): resolved — The title now states restD ≤ (P0238's terms with Rb := ρ₁) + S'(Σ_j x_j)Σv, noting P0238's terms already contain one S'Σv per thread. good_restD_win's form is stated as P0238's terms without that term plus 2S'(Σx_j)E[[G]Σv]. Both match the declarations.
Reviewer B (round 1): resolved — The revised title states restD ≤ (P0238's terms with Rb := ρ₁) + S'(Σ_j x_j)Σv for restD_le_win and the 2S' form without the hint term for good_restD_win. Both match the Lean statements.
Reviewer C (round 1): resolved — The revised title states restD ≤ (P0238's terms with Rb := ρ₁) + S'(Σx_j)Σv, which is exactly restD_le_win's right side, and the expectation form without P0238's S'Σv term plus 2S'(Σx_j)E[[G]Σv], which is good_restD_win's.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean
Problem: (from step 1) Only joint-satisfiability examples; no instance with nonempty Wj and no comparison showing the improvement over P0238's Rb-form bound. Acknowledged in PR.md.
Author (round 1): [concede] No run with nonempty Wj is computed (same limitation as P0238's tests); this is stated in PR.md. The new tests compare the bound's terms arithmetically and add a negative control for the multiplicity bound, but do not evaluate sum_win_le on a run.
Reviewer A (round 1): resolved — Conceded and disclosed in PR.md (no run with nonempty Wj; Fin 1 instances). With the new term comparisons and negative control, the remaining gap is a disclosed coverage limitation, not a defect.
Reviewer B (round 1): resolved — Conceded and stated as a limitation: no run with nonempty Wj. The new arithmetic tests plus the joint-satisfiability examples are adequate coverage for a lemma PR whose statements are kernel-checked.
Reviewer C (round 1): resolved — Coverage limitation conceded and stated in the PR; the statements are kernel-checked and the new controls cover the improvement and the necessity of the multiplicity bound.

### Issue B1 (reviewer B, severity minor)
Location: Win.lean / Pool.P0247.restD_le_win (docstring)
Problem: The docstring is copied verbatim from P0238.restD_le. It describes the bound with 'ALG's slacks r ≤ Rb' and a term S'C_j·Rb. The theorem has no Rb: it takes window budgets r x t = ρ₁ + Σ_{[E x,t)} v, and its right side has S'C_j·ρ₁ plus an additional S'·Σ_{[0,T)} v per thread (so 2·S'·Σ_{[0,T)} v per thread including the hint term). The kernel-checked statement is fine; the docstring misdescribes it.
Author (round 1): [fixed] The docstring of restD_le_win now describes the actual statement: window-form budgets r x t = ρ₁ + Σ_{[E x,t)} v (no Rb), per-thread term S'C_j·ρ₁, and one extra S'·V[0,T) per thread beyond P0238's own S'·V[0,T).
Reviewer A (round 1): resolved — Checked Win.lean: restD_le_win's docstring now states window-form budgets (no Rb), the per-thread term S'C_j·ρ₁, and one extra S'·V[0,T) per thread, which matches the statement.
Reviewer B (round 1): resolved — The docstring of restD_le_win (Win.lean lines 49-55) now describes window-form budgets with no Rb, the per-thread term S'C_j·ρ₁ and the extra S'·V[0,T). It matches the statement.
Reviewer C (round 1): resolved — I read the revised docstring of restD_le_win: it now describes window budgets (no Rb), the S'C_j·ρ₁ term and the extra S'·V[0,T) per thread, matching the statement.

### Issue B2 (reviewer B, severity minor)
Location: PR.md title, restD part
Problem: 'restD ≤ (P0238's count terms with Rb := ρ₁) + 2S'·(Σ_j x_j)·Σ_{[0,T)} v' double-counts one S'(Σ_j x_j)Σv: P0238's count terms already include the hint term S'·V[0,T) per thread, and restD_le_win's right side is (P0238's terms with Rb := ρ₁) + S'(Σ_j x_j)Σv. The stated bound is weaker than the proved one, so it is not false, but it does not describe the declaration precisely. Suggest '(P0238's terms with Rb := ρ₁ and without the hint term) + 2S'(Σ_j x_j)Σ v', which is also the form of good_restD_win.
Author (round 1): [fixed] Wording fixed as suggested (see A2): restD_le_win's form is P0238's terms with Rb := ρ₁ plus S'(Σx_j)Σv; good_restD_win's form is P0238's terms with Rb := ρ₁ and without the hint term, plus 2S'(Σx_j)E[[G]Σv].
Reviewer A (round 1): resolved — Same fix as A2; the title and restD sentence now describe the proved forms exactly.
Reviewer B (round 1): resolved — Same fix as A2: the title formula now matches the proved forms of both restD_le_win and good_restD_win.
Reviewer C (round 1): resolved — Same fix as A2; the title now gives the precise forms of both theorems.

### Issue C1 (reviewer C, severity minor)
Location: Win.lean / Pool.P0247.restD_le_win (docstring)
Problem: The docstring is copied from P0238.restD_le and is stale: it says 'ALG's slacks r ≤ Rb' and states the bound with the term S'C_j·Rb, but the theorem has no Rb, takes window-form budgets r x t = ρ₁ + Σ_{[E x,t)} v, and its conclusion has S'C_j·ρ₁ plus an extra S'·V[0,T) per thread. The docstring should state the actual conclusion.
Author (round 1): [fixed] Docstring rewritten to state the actual conclusion (see B1).
Reviewer A (round 1): resolved — Same as B1: the docstring was rewritten and is now accurate.
Reviewer B (round 1): resolved — Same as B1: the docstring was rewritten to state the actual conclusion.
Reviewer C (round 1): resolved — Docstring rewritten; it matches the declaration (checked in Win.lean lines 49-55).

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean
Problem: Test coverage only: both instances use a one-copy type (Fin 1) and ρ₁ = 0; sum_win_le is never evaluated on a nonempty window set, and there is no control showing that the window form improves on P0238's Rb form or that the multiplicity hypothesis (Fits/LayOK) is needed. The tests show joint satisfiability only.
Author (round 1): [concede] Partly addressed: added window_term_lt_gen/window_term_lt (strict improvement over P0238's Rb form for C_j ≥ 2, V > 0) and overlap_control (negative control: windows overlapping more than S' times break the S'·V bound, which is what Fits/LayOK provide via mult_le). Conceded: sum_win_le is still not evaluated on a run with nonempty Wj and both run instances use Fin 1; PR.md states this.
Reviewer A (round 1): resolved — Partly fixed (improvement comparison and negative control added) and the rest conceded and disclosed in PR.md. That is acceptable for a minor coverage issue.
Reviewer B (round 1): resolved — The improvement over the Rb form and the need for the multiplicity bound are now shown arithmetically (window_term_lt_gen, overlap_control). The remaining gap (no run with nonempty Wj, Fin 1 instances) is conceded and stated in PR.md; it does not affect the correctness of the statements.
Reviewer C (round 1): resolved — The improvement and negative controls I asked for are added (window_term_lt_gen, overlap_control); the remaining gap (no run with nonempty Wj) is a stated coverage limitation, not a defect.


## Panel 1 (first): final votes
- Reviewer A: accept — The three statements are correct, non-trivial and mean what the revised description says: the window-form budget removes P0238's factor C_j on Σv by P0223's multiplicity bound. good_restD_win plugs into P0233's slot_expect_alg (I checked by compilation: the window budget is rOK by rfl). All issues were minor wording or coverage points, now fixed or disclosed.
- Reviewer B: accept — The three statements are correct and mean what the revised PR says. Window-form copy budgets have multiplicity ≤ S' per thread (sum_win_le); restD_le_win is P0238's bound with Rb := ρ₁ plus one extra S'·Σv per thread; good_restD_win handles a path-dependent budget in expectation. Every issue was minor (docstring, title wording, test coverage), and the revision fixes them or states them as limitations. No evidence of a defect exists.
- Reviewer C: accept — The Lean proves the window-form multiplicity bound (sum_win_le), P0238's count bound with Rb := ρ₁ plus one extra S'(Σx_j)Σv (restD_le_win), and its expectation form with a path-dependent budget (good_restD_win). The title and docstrings now state these exact forms. All issues were wording or coverage points and are fixed or disclosed; no defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands