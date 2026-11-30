type: lemma
title: Variance form of the dyadic sleeping-Hedge learner hypothesis for nonnegative, unbounded losses (P0131 §2's missing step): P0089's learner is within (2L+1)(log|Spec|+2δT)/η + (η/2)·Σ_I palgVar of every present copy on every interval, and P0086's run bound with a per-round budget V in place of β·len; deterministic, no bound on E[palgVar] here
tags: hedge, sleeping-experts, walk, upper-bound
depends: P0089, P0086, P0131

**What this is.** P0131 §2 retunes the single-η dyadic Hedge (P0089) for the one-query line, applied to
importance-weighted estimates (IX losses, nonnegative but up to 1/γ). It notes that P0089's
`hedge_interval_hyp`, the "within α + β·len of every copy" form that P0086's run bound consumes, assumes
`0 ≤ cu ≤ 1`. It says the per-copy hypothesis must be re-derived in variance form, pathwise, with the variance
term kept random. This PR does that.

**Proved (Lean, module `Pool.P0138.VarHyp`).**
- `Pool.P0138.hedge_interval_hyp_var`. Setting: P0089's learner (uniform prior, specialists = copy ×
  aligned dyadic block, normaliser perturbation |ρ| ≤ δ, T ≤ 2^L). Assumption: only `0 ≤ cu` (no upper
  bound). Conclusion: for every copy `f` present on `[s, s')`,
  `Σ_{[s,s')} A ≤ Σ_{[s,s')} cu f + (2L+1)(log|Spec| + 2δT)/η + (η/2)·Σ_{[s,s')} V`.
  Here `A u` is the learner's loss and `V u` its own **uncentred second moment** `palgVar` (the
  learner-weighted local norm ⟨p, c²⟩; not a variance, "variance form" only follows P0054's `algVar`
  naming). Both are `0` at rounds `≥ T` **and at rounds `< T` with no awake specialist (empty start
  pools)**, as in P0089's `hedge_interval_hyp`. The proof is P0089's, with the step `palgVar ≤ 1` removed.
- `Pool.P0138.palgVar_nonneg` (helper).
- `Pool.P0138.run_bound_var` and `Pool.P0138.run_bound_closed_var`. These are P0086's `run_bound` and
  `run_bound_closed` with the learner hypothesis `Σ_I A ≤ Σ_I cu f + α + Σ_I V` (any `V ≥ 0`) in place of
  `… + α + β·len`. The conclusions:
  - `Σ_{u<T}(A u - g u) ≤ (θ+Rα)·|W| + Σ_{u<T} V u + Bep·(bad length)`;
  - `Σ_{u<T}(A u - g u) ≤ (θ+Rα)·(T/B₀ + Σ_j B_j H_j/B_{j+1}) + Σ_{u<T} V u + Bep·B_{D-1}H_{D-1}`.
  Proof: apply P0086 to `A - V` with `β = 0`. The same one-line shift applies to any run bound in the
  pool stated with `β·len` (P0091, P0112, P0126), but only P0086's is instantiated here.
- `Pool.P0138.run_bound_closed_hedge` (per-run bound for P0089's learner). Take P0089's learner over P0065's threaded pools
  (present = in a start pool), with covers on the same nonnegative data `cu`. Then P0086's closed-form
  bound holds with `α = (2L+1)(log|Spec|+2δT)/η` and the budget `(η/2)·Σ_{u<T} palgVar` in place of `β·T`.
  Scope: since `A u = 0` at rounds with no present copy, `Σ_{u<T}(A u − g u)` is not the regret of an
  algorithm that plays every round; the empty-pool rounds must be handled downstream (P0089's caveat).

**Tests (module `Pool.P0138.Tests`).**
- `Pool.P0138.Tests.hedge_interval_hyp_of_var` (consistency): for losses in `[0,1]` the variance form
  implies P0089's `hedge_interval_hyp` (via `Pool.P0138.Tests.palgVar_le`: palgVar ≤ M² for losses in
  [0, M]).
- `Pool.P0138.Tests.run_bound_closed_hedge_instance` (joint satisfiability): on P0065's concrete instance
  (copy type `Fin 4`, two threads, T = 2), with every copy's loss equal to 3, every hypothesis of
  `run_bound_closed_hedge` is discharged, including `hBep` via `Pool.P0138.Tests.palgLoss_le`. So the
  hypotheses are jointly satisfiable with data above 1. **The conclusion is trivial on this instance**
  (all losses equal `g = 3`, so `Σ(A − g) ≤ 0`); no test exhibits an instance where the second-moment
  term is informative.
- `Pool.P0138.Tests.instance_not_bounded` (negative control): that instance violates P0089's `cu ≤ 1`, so
  P0089's `hedge_interval_hyp` does not apply to it.

**Limitations.**
- Deterministic. No bound on `Σ_u palgVar` (or its expectation) is proved. For IX estimates P0131 §2 uses
  E⟨p, ℓ̃²⟩ ≤ s/(1-q) per round; that needs the coin model and is not done here.
- `run_bound_closed_hedge` is about P0086's process with covers on the data `cu` itself (exact cumulative
  `cumL cu`). With IX data this is "covers among members on L̃" (P0108 §1), deterministically. Nothing
  here relates `cu` to true losses: no IX bias or concentration, no certificate for a probe comparator,
  and no one-query machine.
- No new rate. This removes one "not done" item of P0131 §2. It does not touch (L2) (P0133) or the walk
  with (b′)-ends (P0135).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
