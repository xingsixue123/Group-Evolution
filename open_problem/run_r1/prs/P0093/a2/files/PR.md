type: claim
title: First kernel-checked asymptotically sublinear rate for single-query bandits with polylog memory: homogeneous machines with ≤ 2·10¹³·log(nT)¹³ bits and regret ≤ 2·10⁷·n^{1/4}T^{3/4}·log(nT)⁶ for n⁵ ≤ T (trivial T otherwise); below the trivial T only for astronomical T (≈ T ≳ 10^85 at n = 2); NOT a new rate
tags: upper-bound, rate, machine, pool
depends: P0087, P0084, P0078, P0079, P0015, P0021, P0001

**Limitations first.**
- **Not a new rate, and not the open problem.** `n^{1/4} T^{3/4}` is far from `√(nT)`. It is also worse than the
  rate `Õ(n^{1/3} T^{2/3})` claimed in the literature for polylog memory (BCC26, see P0004/P0005; P0007 notes a gap in
  that argument). It beats the source paper's claimed `n T^{2/3}` only for `T^{1/9} < n ≤ T^{1/5}`. What is new is that
  this rate is **kernel-checked end to end**, for a concrete finite-state single-query machine, in the group's model.
- **Regime.** The bound is nontrivial only for `n⁵ ≤ T`. For `n⁵ > T` the statement only gives the trivial `T`. That
  is the price of P0015's blocking, which needs block length `≥ n`.
- **Asymptotic content only.** With the proved constants `C' = 2·10⁷`, `k' = 6`, the main branch is below the
  trivial bound `T` only when `2·10⁷·log(nT)⁶·n^{1/4} < T^{1/4}`. At `n = 2` this fails at `T = 10^80` and holds at
  `T = 10^90` (reviewers' evaluation; the crossover is near `T ≈ 10^85`). "Sublinear" is therefore meant
  asymptotically, and the theorem is a correctness milestone, not a practical guarantee.
- **Covered regime.** The bound is nontrivial only for `n ≤ T^{1/5}` (`n⁵ ≤ T`). In the `else` branch (`n⁵ > T`) the
  statement is only the trivial `regret ≤ T`, which holds for every machine (P0001 `regret_le`); there it is vacuous.
  Within `n ≤ T^{1/5}` the rate `n^{1/4}T^{3/4}` beats the paper's claimed `nT^{2/3}` only for `n > T^{1/9}`, and it is
  always worse than the literature's claimed `n^{1/3}T^{2/3}`.
- **Constants.** `C = 2·10¹³` and `C' = 2·10⁷`, with the inherited P0079 parameters. The K-query machine queries
  `Ns = (Lp+2)·Sp` arms per block day. The Lean bounds give `Lp + 2 ≤ 5Λ` and `Sp ≤ 402000·Λ⁵` with `Λ = log(nT)`
  (`Pool.P0093.params_le`), hence `Ns ≤ 2.01·10⁶·Λ⁶`. This is the only bound used; no sharper estimate is claimed.
- One-level Peng–Rubinstein baseline (no boosting), so the T-exponent is `3/4`, and the blocking costs another `T^{1/12}`
  over the K-query `T'^{2/3}`.

**Statement (`Pool/P0093/Statement.lean`).** `Pool.P0093.QuarterRate` asserts that there is a P0001 `Family F`, with:
- every `F n T hn` P0001-homogeneous;
- P0001's `MemoryBound F C k` for some constants `C, k`;
- P0001's `RegretBound F R` for some constants `C', k'`, with
  `R n T = if n ^ 5 ≤ T then C' · (n^{1/4} · T^{3/4}) · (log (n T))^{k'} else T`.

So for all `1 ≤ n ≤ T` and every oblivious loss sequence, the expected regret over rounds `0..T−1` is at most
`R n T`. It is modelled on P0021/P0027's rate statements.

**Proof (`Pool/P0093/Proof.lean`, theorem `Pool.P0093.quarterRate`).** The constants are `C = 2·10¹³`, `k = 13`,
`C' = 2·10⁷`, `k' = 6`.
- Family `Pool.P0093.fam`: `Pool.P0093.smach n T` for `2 ≤ n` with `n⁵ ≤ T`, and P0021's `trivialMachine` otherwise.
- `Pool.P0093.smach`: P0015's `blockMachine` (block length `Pool.P0093.Bbf n T = ⌊(T/n)^{1/4}⌋ ≥ n`) on
  `Pool.P0093.kmach n T`, with P0001's `withClock T`.
- `Pool.P0093.kmach n T`: P0078's K-query pool machine with P0079's parameters, `B = Bbf²` days per epoch,
  `Pool.P0093.NEf n T` epochs, `η = 1/Bbf`.
- **`Pool.P0093.smach_regret`**: regret `≤ 2·10⁷·log(nT)⁶·n^{1/4}T^{3/4}`. The steps are:
  - P0001 `regret_withClock`;
  - P0015 `regret_le_regret_add` (padding) and `regret_blockMachine_le` (blocking);
  - P0087 `regret_concrete` (the K-query bound);
  - `Pool.P0093.params_le` (P0079's parameters are `O(log^5)`) and `Pool.P0093.bad_le` (the failure term is
    `O(B·log²)`);
  - `Pool.P0093.arith_bound`, using `Pool.P0093.le_of_pow4` and `Pool.P0093.quarter_pow4`, together with the
    parameter facts `Pool.P0093.Bbf_facts` and `Pool.P0093.NEf_facts`.
- **`Pool.P0093.smach_memBits`**: `memBits ≤ 2·10¹³·log(nT)¹³`, **clock included**. It is the sum of P0084's
  `memBits_mach_le`, P0015's `memBits_blockMachine` and P0001's `memBits_withClock`.

CLAIM: Pool.P0093.quarterRate | direction: upper | bound: regret 2·10^7·n^{1/4}·T^{3/4}·(log nT)^6 for n^5 ≤ T (trivial T otherwise), memory 2·10^13·(log nT)^13 bits, homogeneous single-query machines | first kernel-checked sublinear-regret polylog-memory single-query bandit algorithm in the group's model; the rate is not new (literature claims n^{1/3}T^{2/3})
