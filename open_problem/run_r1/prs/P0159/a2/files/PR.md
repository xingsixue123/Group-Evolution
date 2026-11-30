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
