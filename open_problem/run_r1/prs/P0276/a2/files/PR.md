type: lemma
title: F6 of P0262's endgame (as narrowed in P0274), averaged over the sampling/filter arrays: for a generic process, E_arr[badTermP] ≤ B + exponential terms + E_arr[P(¬AlgOK)] (B any bound on P0257's averaged P(¬FitAll), e.g. P0257's sum_not_fitAll_le); for P0236's finite twin with P0243's budgets, E_arr[P(¬AlgOK)] ≤ exponential terms + B_QG, and composed, E_arr[badTermP_twin] ≤ B_TW + B_QG + exponential terms (two no-overflow bounds); numerics c·(T+1)²e^{−L} ≤ 1/(T+1) for L ≥ 3·log(T+1) + log c; no parameter choice, the overflow bounds are not evaluated for a concrete family
tags: overflow, assembly, upper-bound
depends: P0246, P0263, P0257, P0253, P0243, P0236, P0228, P0221, P0185, P0091, P0048, P0274

**Limitations first.**
- **Generic in the process parameters.** No concrete family. The overflow bound B (P0257/P0221's
  `T·D·δs + T·D·(Lt+1)·K·delta`) is NOT evaluated for P0261's `parC`. P0042's `delta` and P0261's `hs` give its size,
  which is P0262's F7. `badTermP_avg_ovf` inherits all of P0257's hypotheses: entry-order layout `sortLay`, P0185's
  slot condition `hsl` (EVERY thread block holds the member bound, as in P0251/P0266), and P0221's merge/sampling
  conditions.
- **Not covered here (already in the pool).** The ALG term's good event `P(¬GoodAll)` averaged over the arrays is
  P0266's `sum_notFit_le` (its fit part; its exponential terms come from P0250's `prob_not_goodAll`). It is not
  repeated. T·E_arr[ovf] is P0221's.
- **Instance bookkeeping.** P0263/P0217 work with a separate `[DecidableEq ι]`, and P0257/P0253 use `LinearOrder`'s.
  `badTermP_avg` takes `[DecidableEq ι]` as a variable, so it matches P0263's machine form exactly (tested). The
  corollary `badTermP_avg_ovf` and `algOK_twin_avg` use `LinearOrder`'s instance, matching P0257/P0253.
  (A planned instance-transfer lemma was dead code and is removed.)
- **The generic bound keeps an AlgOK term.** `badTermP_avg` and `badTermP_avg_ovf` bound `E_arr[badTermP]` by
  `B + exponential terms + E_arr[P(¬AlgOK)]` for ANY process and budgets. The last term is bounded here only for
  P0236's finite twin `TW` with P0243's budgets (`vOK`, `ρOK`, `c = 0`, `rOK`): `algOK_twin_avg`, composed in
  `badTermP_twin_avg`.
- **Twin vs self-rounding process: two no-overflow bounds.** `algOK_twin_avg`'s `hB` is P0257's FitAll bound for the
  self-rounding process `QG = PG …`, because P0253 reads the fit event there. `badTermP_twin_avg` therefore takes two
  bounds: `B₁` for `TW`'s FitAll (the `badTermP` part) and `B₂` for `QG`'s. Their equality (the twin's actual and
  forced runs equal `QG`'s, cf. P0253's `sp_twin`) is NOT proved. P0257's `sum_not_fitAll_le` applies to `TW` and to
  `QG` separately, as to any `ParD`, so both are available under P0257's hypotheses. `(TW).IsLaw` is definitionally
  `(QG).IsLaw` (used in the proof).
- `algOK_twin_avg` keeps both `hη : 0 ≤ η` and `hη' : 0 < η`, as P0253's argument list does (redundant).

**Why.** P0263's `regret_le_absorbedS` (machine regret) contains `E_arr[(X₁ + κ)·T·badTermP]`, where P0246's
`badTermP = P(¬Fits) + |ι|·2(T+1)²e^{−L} + 2(T+1)²e^{−L} + P(¬AlgOK)` for each array. For the machine with the finite
twin (P0245's `mTwin`), `P(¬AlgOK)` is P0253's twin bound. P0262 lists the union bounds over these bad events as F6.
P0274 (merged coordination note, narrowed by its review) assigns (1) `E_arr[badTermP]`, (2) `E_arr[P(¬AlgOK_twin)]`
and (4) the numerics to this author.

**Proved (`Pool/P0276/Bad.lean`).**
- `avg_le`: averaging a pointwise bound `f ≤ g + C` against a probability weight.
- **`exp_term_le`**: `c > 0` and `L ≥ 3·log(T+1) + log c` ⇒ `c·((T+1)²·e^{−L}) ≤ 1/(T+1)`.
- **`badExp_le`**: the exponential part of `badTermP`, `|ι|·2(T+1)²e^{−L} + 2(T+1)²e^{−L} ≤ 1/(T+1)` once
  `L ≥ 3·log(T+1) + log(2|ι| + 2)`.
- `prob_le_fitAll`: for fixed arrays, an event implied by P0257's `FitAll` fails with at most `FitAll`'s
  probability over the round coins (`[DecidablePred G]`, so it matches the instances of the consumer's `if`).
- `wtv_nonneg'`: P0091's array law `pC (NE := T) ps q` has nonnegative weights.
- **`badTermP_avg`**: if `E_arr[P_T(¬FitAll)] ≤ B`, then
  `E_arr[badTermP(v arr, r arr)] ≤ B + (|ι|·2(T+1)²e^{−L} + 2(T+1)²e^{−L}) + E_arr[P_T(¬AlgOK(v arr, r arr))]`,
  for budgets `v`, `r` that may depend on the array and the coin path (P0263's form).
- **`badTermP_avg_ovf`**: the same with `B := T·D·δs + T·D·(Lt+1)·K·delta(|ι|, q, R, kk, M0)`, from P0257's
  `sum_not_fitAll_le` under its hypotheses.
- **`algOK_twin_avg`**: if `E_arr[P_T(¬FitAll)] ≤ B` for the self-rounding process `QG`, then for P0236's finite
  twin `TW` with P0243's budgets (`vOK`, `ρOK`, `rOK` with `δ = ε`; P0253's hypotheses),
  `E_arr[P_T(¬AlgOK_twin)] ≤ (|ι|+2)(T+1)²e^{−Lc} + B` (P0253's `prob_not_algOK_twin_alg` at every array; its fit
  event is the first conjunct of `FitAll`).
- **`badTermP_twin_avg`**: the composition for the twin `TW` with P0243's budgets: `E_arr[badTermP_TW] ≤ B₁ +
  (|ι|·2(T+1)²e^{−Lp} + 2(T+1)²e^{−Lp}) + ((|ι|+2)(T+1)²e^{−Lc} + B₂)`, with `B₁` for `TW`'s FitAll and `B₂` for
  `QG`'s. Every term on the right is a no-overflow bound or an explicit exponential term.

**Tests (`Pool/P0276/Tests.lean`).**
- `exp_term_le` at `T = 1`, `c = 6`, `L = 3·log 2 + log 6` (positive control). **Negative control**
  `exp_term_needs_L`: at `L = 0`, `T = 1`, `c = 1` the conclusion is false (`4 > 1/2`), so the lower bound on `L` is
  needed.
- `badExp_le` at `ι = Fin 2`, `T = 3`.
- `avg_le` on a two-point weight.
- **Machine form**: for every `m : P0201.MPar`, the array average of `badTermP` written EXACTLY as in P0263's
  `regret_le_absorbedS` (arrays `Arr (pp m) T`, law `pC m.ps m.q`, shifted losses `sh ℓ`, array-dependent budgets,
  P0263's separate `[DecidableEq ι]`) is an instance of `badTermP_avg` (`P := m.P`, `Lt := m.Lf`).
- **Not instantiated** (conceded in review): `badTermP_avg_ovf`, `algOK_twin_avg` and `badTermP_twin_avg` on a
  concrete process with all hypotheses discharged. Their hypotheses are P0257's and P0253's, passed through
  unchanged, so joint satisfiability rests on those PRs. The machine-form example shows only that the types compose.
