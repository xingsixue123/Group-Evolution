type: conditional
title: Conditional on K-query learners with Õ(√(nT)) regret: homogeneous single-query machines with polylog bits and regret Õ(n^{1/3}T^{2/3} + n√T)
tags: upper, reduction, conditional
depends: P0001, P0015

**What this is (limitations first).** A conditional result. The open part is the explicit hypothesis
`Pool.P0021.KQueryLearners`, which is NOT proved in the pool. Under it, `Pool.P0021.blockRate_of_kQueryLearners` proves
`Pool.P0021.BlockRate`.
- The rate Õ(n^{1/3}T^{2/3}) for n ≤ T^{1/4} is the rate claimed by Brukhim–Cesa-Bianchi–Ciliberto (arXiv 2603.00803,
  Thm 17; see P0004, P0005, P0007).
- This PR adds no new rate. It turns P0015's reduction into the asymptotic statement, with all the bookkeeping
  (block length, leftover rounds, memory, the small cases) kernel-checked.
- For n > T^{1/4} it gives only Õ(n√T), which is weaker than what BCC26 claim. The bound is ≥ T (trivial) when
  n ≥ √T.

**The hypothesis `KQueryLearners` (Statement.lean).** There are constants `cK C c : ℝ` and `kK k j : ℕ` such that for all
`1 ≤ n ≤ T` there are `K : ℕ` and `A : Pool.P0015.QMachine n K` with:
- `K ≤ cK·(log(nT))^kK`;
- `A.memBits ≤ C·(log(nT))^k`;
- `A.regret ℓ T ≤ c·√(nT)·(log(nT))^j` for every loss sequence `ℓ`.

A `QMachine` chooses its played arm and its K free queries at the start of each day, before seeing the day's losses
(P0015). Where it would come from:
- the paper's Thm 9 (two queries: K = 1, √(nT)·polylog regret, polylog words), provided its free query is chosen before
  the day's loss is seen, and after converting w.h.p. to expectation;
- or Peng–Rubinstein's oblivious algorithm (K = pool size), provided it is support-local, which P0007 flags as
  unchecked.

Both are CLAIMED in the literature, unformalized, and not checked by me in detail.

**The conclusion `BlockRate` (Statement.lean).** There is a family `F : Pool.P0001.Family` such that:
- every `F n T hn` is homogeneous (`IsHomogeneous`: no free clock);
- `MemoryBound F C k` holds for some `C, k`, i.e. polylogarithmic bits for all `1 ≤ n ≤ T`;
- `RegretBound F (fun n T => C'·(n^{1/3}·T^{2/3} + n·√T)·(log(nT))^k')` holds for some `C', k'`.

**Proof (Proof.lean).** For `2 ≤ n ≤ T`: `B = max n ⌈(T/n)^{1/3}⌉` (`Bn`) and `T' = T / B`.
- If `n ≤ T'`: the machine is `(blockMachine … A).withClock T`, with A the hypothesised learner for `(n, T')`.
  - Its regret is ≤ `B·c√(nT')·log(nT')^j + K·T' + (T − T'B)`. This uses `Pool.P0015.regret_blockMachine_le`,
    `Pool.P0015.regret_le_regret_add` and `Pool.P0001.regret_withClock`.
  - `Pool.P0021.main_bound` bounds this by `(2|c| + |cK| + 3)·(n^{1/3}T^{2/3} + n√T)·log(nT)^{j+kK}`. The steps are
    `B√(nT') ≤ √(nTB) ≤ 2n√T + n^{1/3}T^{2/3}`, `T' ≤ T/(T/n)^{1/3} = n^{1/3}T^{2/3}` and `T − T'B < B`.
- Otherwise: `trivialMachine` (one state, arm 0).
  - With n = 1 every machine has regret 0 (`Pool.P0021.regret_one`).
  - If fewer than n blocks fit, then `T ≤ 3n√T` (`Pool.P0021.fallback_bound`).
- Memory: `Pool.P0015.memBits_blockMachine` plus `Pool.P0001.memBits_withClock`, bounded by
  `(|C| + 3|cK| + 7)·log(nT)^{k+kK+1}`, using `log(nT) ≥ 1` for `n ≥ 2` (`Pool.P0021.one_le_log_nT`).

CLAIM: Pool.P0021.blockRate_of_kQueryLearners | direction: upper | bound: regret C'(n^{1/3}T^{2/3} + n√T)(log nT)^{k'}, memory C(log nT)^k bits, homogeneous machines, all 1 ≤ n ≤ T | conditional on KQueryLearners (K-query learners, polylog K, polylog memory, regret c√(nT)(log nT)^j); the rate itself is BCC26's claimed rate for n ≤ T^{1/4}
