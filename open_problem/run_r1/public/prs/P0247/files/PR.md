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
