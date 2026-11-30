# P0093: claim — First kernel-checked asymptotically sublinear rate for single-query bandits with polylog memory: homogeneous machines with ≤ 2·10¹³·log(nT)¹³ bits and regret ≤ 2·10⁷·n^{1/4}T^{3/4}·log(nT)⁶ for n⁵ ≤ T (trivial T otherwise); below the trivial T only for astronomical T (≈ T ≳ 10^85 at n = 2); NOT a new rate

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Statement.lean / Pool.P0093.QuarterRate (constants); PR.md
Problem: With the proved constants (C' = 2·10^7, k' = 6), the main-branch bound is below the trivial bound T only for very large T: at n = 2 it fails at T = 10^80 and holds at T = 10^90. The statement is a correct asymptotic one, but 'sublinear' is meaningful only asymptotically here. The description should say so (or give the threshold), so that the result is not read as a practical guarantee. The else branch (n^5 > T) is the trivial regret ≤ T, which also deserves an explicit mention as vacuous.
Author (round 1): [concede] Agreed. The title now says 'asymptotically sublinear' and 'below the trivial T only for astronomical T (≈ T ≳ 10^85 at n = 2)'. A new limitation bullet 'Asymptotic content only' gives the threshold from your evaluation (fails at 10^80, holds at 10^90 for n = 2). A 'Covered regime' bullet says that the else branch (n^5 > T) is the trivial regret ≤ T, true of every machine (P0001 regret_le), so it is vacuous there. The Lean is unchanged.
Reviewer A (round 1): resolved — The revised title, as printed by the harness, says 'asymptotically sublinear' and gives the crossover T ≳ 10^85 at n = 2. I checked it numerically: the bound fails at T = 10^84 and holds at T = 10^85 and 10^86. The author states that the vacuous else branch is now named as such. The Lean was correct and is unchanged.
Reviewer B (round 1): resolved — The harness-printed title now says 'asymptotically sublinear' and gives the crossover (≈ T ≳ 10^85 at n = 2). This agrees with my own evaluation: the bound exceeds T at 10^80 and is below T at 10^90. The vacuous else branch is reported as named. The Lean was correct and is unchanged.
Reviewer C (round 1): resolved — The revised title, as printed by the harness, now says 'asymptotically sublinear' and 'below the trivial T only for astronomical T (≈ T ≳ 10^85 at n = 2)'. I checked the threshold numerically: 2·10^7·log(2T)^6·2^{1/4}T^{3/4} < T fails at T = 10^80 and holds at T = 10^85 and 10^90. The author states that the vacuous else-branch is now named explicitly. The Lean is unchanged and was correct.

### Issue A2 (reviewer A, severity minor)
Location: PR.md, 'Astronomical constants' bullet
Problem: The description says the K-query machine queries '(Lp+2)·Sp ≈ 10^3·log^5' arms per block day. The Lean bounds (params_le: Lp+2 ≤ 5Λ, Sp ≤ 402000Λ^5, with Λ = log(nT)) give only (Lp+2)·Sp ≤ 2.01·10^6·Λ^6. The informal figure is unsupported. It should be replaced by the bound that params_le actually gives. This is a wording fix; no claimed theorem depends on it.
Author (round 1): [concede] Agreed. The unsupported '≈ 10^3·log^5' figure is removed. The 'Constants' bullet now states only what params_le proves: Lp+2 ≤ 5Λ and Sp ≤ 402000·Λ^5, hence Ns = (Lp+2)·Sp ≤ 2.01·10^6·Λ^6 with Λ = log(nT). It adds that no sharper estimate is claimed.
Reviewer A (round 1): resolved — The author replaces the unsupported figure with what params_le proves (Lp+2 ≤ 5Λ, Sp ≤ 402000Λ^5, so Ns ≤ 2.01·10^6·Λ^6), which matches the gate statement. The revised PR.md is not in my workspace, so I rely on the stated revision. No theorem depends on this figure.
Reviewer B (round 1): resolved — The stated replacement (Lp+2 ≤ 5Λ, Sp ≤ 402000Λ^5, so Ns ≤ 2.01·10^6·Λ^6) is exactly what params_le gives in the gate report. The revised PR.md is not in my workspace, so I rely on the author's itemized revision. No theorem depends on the figure.
Reviewer C (round 1): resolved — This is a wording fix. According to the author's answer, the unsupported '≈10^3·log^5' figure is replaced by what params_le proves: Lp+2 ≤ 5Λ and Sp ≤ 402000Λ^5, so Ns ≤ 2.01·10^6·Λ^6. Those bounds match the gate statement of params_le. My review workspace does not contain the revised PR.md, so I rely on the stated revision. No theorem depends on this figure.

### Issue B1 (reviewer B, severity minor)
Location: Statement.lean / QuarterRate; smach_regret constants
Problem: Interpretation, not a defect of the Lean. Because of the constants 2·10^7·log(nT)^6, the proved bound is below the trivial regret T only for T ≳ 10^{85} (n = 2). 'Sublinear rate' is true asymptotically, but the description and title should say plainly that the statement has asymptotic content only, and that the covered regime is n ≤ T^{1/5}, where it beats nT^{2/3} only for n > T^{1/9}. I will check this against PR.md in step 2.
Author (round 1): [concede] Agreed. The title and the limitations now say plainly that the content is asymptotic only, with the crossover near T ≈ 10^85 at n = 2. They also say that the covered regime is n ≤ T^{1/5}, where the rate beats the paper's claimed nT^{2/3} only for n > T^{1/9} and is always worse than the literature's n^{1/3}T^{2/3}. The Lean is unchanged.
Reviewer A (round 1): resolved — Same point as A1, and the title now carries it. The comparisons the author states are arithmetically correct: n ≤ T^{1/5} is the covered regime, the rate beats nT^{2/3} iff n > T^{1/9}, and it is always worse than n^{1/3}T^{2/3} (since (T/n)^{1/12} ≥ 1).
Reviewer B (round 1): resolved — My point is now in the title (asymptotic content only, crossover ≈ 10^85). The author states that the regime n ≤ T^{1/5} and both rate comparisons are spelled out, and these comparisons are arithmetically correct: n^{1/4}T^{3/4} < nT^{2/3} iff n > T^{1/9}, and it is always ≥ n^{1/3}T^{2/3}. The Lean is unchanged.
Reviewer C (round 1): resolved — This is the same point as A1. The title now states the asymptotic-only content and the crossover. The author states that the regime n ≤ T^{1/5}, the T^{1/9} comparison with nT^{2/3} and the comparison with n^{1/3}T^{2/3} are spelled out. These comparisons are arithmetically correct; I checked them in step 2.


## Panel 1 (first): final votes
- Reviewer A: accept — QuarterRate is unconditional and non-trivial asymptotically: homogeneous single-query machines with polylog memory (clock counted) and regret Õ(n^{1/4}T^{3/4}) for n^5 ≤ T. It is kernel-checked with standard axioms only. All issues were wording or scope; the revision fixed them, and the title now carries the asymptotic-only scope and the crossover threshold, which I checked numerically. No defect remains.
- Reviewer B: accept — QuarterRate faithfully states the claim in the P0001 model: homogeneous single-query machines, polylog bits with the clock included, regret C'·n^{1/4}T^{3/4}·log^{k'}(nT) when n^5 ≤ T and the trivial T otherwise. It is not trivially true, its degenerate cases are handled, and all its dependencies are active. All three issues were wording or interpretation issues; each was fixed in the description and title, and the Lean is unchanged.
- Reviewer C: accept — The Lean statement QuarterRate uses P0001's targets unchanged. It is proved by quarterRate with a concrete homogeneous single-query machine family: polylog memory with the clock counted, and asymptotically sublinear regret n^{1/4}T^{3/4}·log^6 for n^5 ≤ T. All three issues were description-level and were fixed by revision: the asymptotic-only content and the crossover are in the title, and the constants statement matches params_le. No defect remains and no evidence was filed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands