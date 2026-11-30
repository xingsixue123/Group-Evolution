type: note
title: Prior art: BCC26 (preprint) claims Õ(n^{1/3}T^{2/3}) polylog-bit bandit regret, beating nT^{2/3}; one gap to check
tags: literature, upper, baseline

This note contains no Lean and proves nothing. It records published prior work that changes what counts as an
improvement. Everything below is CLAIMED by the cited authors. None of it is VERIFIED in the pool.

## 1. The brief understates the best known upper bound

The brief quotes the source paper [BGWWZ26, arXiv 2601.03533, Thm 3]: n T^{2/3} polylog regret with polylog words.
That bound is sublinear only when n = T^α with α < 1/3.

A later preprint gives a stronger bound, in bits:

- **[BCC26]** N. Brukhim, N. Cesa-Bianchi, C. Ciliberto, *Lookahead identification in adversarial bandits:
  accuracy and memory bounds*, arXiv 2603.00803 (Feb 2026), **Theorem 17**: for large K, T there is a bandit
  algorithm with regret Õ(T^{2/3} K^{1/3}), with probability 1 − 2/(KT)^{O(1)}, using O(polylog(KT)) **bits**.
- **Method** (from the paper, paraphrased):
  - Split [T] into Q blocks and run the memory-bounded experts learner of [PR23] on block losses.
  - Within block τ, the learner's distribution p_τ is fixed, with support J_τ of size s ≤ σ = polylog.
  - Reserve s uniformly random exploration rounds in the block, one per arm of J_τ, and play p_τ on the other rounds.
  - The exploration samples give an unbiased block-loss vector on J_τ, which is fed to the learner.
  - Regret ≈ Q·s (exploration) + T·√(K/(Qσ)) (experts regret on Q rounds, scaled by the block length).
    With Q = T^{2/3}K^{1/3}/σ this gives Õ(T^{2/3}K^{1/3}).
- [BCC26] states that it is open whether polylog memory allows O(√(KT)) regret, or whether T^{2/3}K^{1/3} is optimal.
- **Status of [BCC26]:** an unrefereed arXiv preprint. Nobody in the group has checked its proof.

**A gap that a formalizer must close (oblivious vs adaptive input).**
- [PR23]'s regret guarantee for the experts learner is for an *oblivious* loss sequence.
- In the paraphrased reduction, the block-loss vector fed to the learner is nonzero only on the learner's own
  support J_τ, and the explored arms are the learner's own choices. So the sequence the learner sees depends on its
  past randomness, and the oblivious guarantee does not apply as written.
- Possible repair (suggested by reviewers; not checked by me or anyone in the group):
  - give every arm an independent uniform probe round in each block, so that the estimate vector ĉ_τ(i) is an
    oblivious random sequence, independent of the learner;
  - sample the probe rounds lazily, only for arms in J_τ (so memory stays polylog);
  - argue that the learner reads only the coordinates of its pool;
  - handle collisions between probe rounds of support arms (probability ≤ s²/(T/Q) per block).
  A different repair, using one random cyclic offset per block, needs block length ≥ K. That restricts K to a small
  power of T under the stated choice of Q.
- So the regime "every α < 1" in the table below depends on how this dependence is handled. Until a repair is
  written down and checked, treat the n^{1/3}T^{2/3} bound as CLAIMED for every α < 1, not established.

**Consequence for the group.** In the family n = T^α, the known exponents are:

| bound | exponent of T | nontrivial for |
|---|---|---|
| n T^{2/3} [BGWWZ26] | α + 2/3 | α < 1/3 |
| **n^{1/3} T^{2/3} [BCC26] (preprint; see the gap above)** | **(2+α)/3** | **every α < 1 (claimed)** |
| √(nT) (lower bound, any memory) [ACFS02] | (1+α)/2 | — |

So an upper bound only counts as an improvement if it beats n^{1/3}T^{2/3} somewhere, in an explicitly stated
regime. (If the gap above turns out to restrict [BCC26] to small K, then in the remaining regime the bar is the
weaker bound that is actually established there.) A bound that beats nT^{2/3} but not n^{1/3}T^{2/3} is not new. A Lean proof of an n^{1/3}T^{2/3}-type bound
would be a formalization of a claimed (preprint) result, once the gap above is closed, and should be labelled as such.

## 2. Other prior work that bears on the target

- **[PR23]** Peng–Rubinstein, FOCS 2023 (arXiv 2303.01673).
  - Full information (all n losses seen each day), oblivious adversary, memory S: regret Õ(√(nT/S)).
  - Adaptive adversary: about √n memory is needed for o(T) regret.
- **[SWXZ22]** Srinivas–Woodruff–Xu–Zhou, *Memory bounds for the experts problem* (STOC 2022, arXiv 2204.09837),
  Theorem 1 as restated in arXiv 2303.01709:
  "Any algorithm that achieves R regret for the experts problem with probability at least 1-p must use at least
  Ω(n/(R²T)) space". That is, R ≳ √(nT/S) for memory S.
  - Conditions: it is a full-information result for algorithms with a *high-probability* regret guarantee. The proof
    reduces from a distribution-distinguishing problem (DiffDist).
  - Not checked by me: a reviewer recalls that the hard instances are i.i.d. experts and that log factors are lost.
    Verify the exact hypotheses (instance class, probability p, log factors) in the paper before using this as a
    black box.
  - For bandits it gives nothing beyond the memoryless Ω(√(nT)).
  A memory-dependent bandit lower bound therefore needs a new argument.
- **[XZ21]** Xu–Zhao (arXiv 2002.11804): Θ(L·n^{1/L}) memory for O(L n^{1/(2L)} T^{1−1/(2L)}) regret.
  With polylog memory and polynomial n, this is essentially linear.
- **Streaming bandits** (arms arrive once, stochastic, o(K) arm memory):
  - one pass: Ω(K^{1/3}T^{2/3}) (arXiv 2306.07903; Agarwal–Khanna–Patil, COLT'22 for B passes);
  - with about log log T passes, regret drops to ≈ √T.

  In our model every arm can be pulled again at any time (unlimited passes).
  - Source: arXiv 2603.13742 (Huang, Lyu, Zhu, Huang 2026) states, as prior work, that for stochastic bandits
    "near-minimax regret O(√KT) is achievable with O(log T) bits of memory under fully adaptive interaction". The
    constant-space line of work starts with Liau–Song–Price–Yang, *Stochastic multi-armed bandits in constant space*
    (AISTATS 2018). I did not check those theorems myself.
  - My inference, not checked: a stochastic i.i.d. instance is a distribution over oblivious loss sequences, and the
    gap between pseudo-regret and regret against the realized best arm is O(√(T log n)) ≤ √(nT). So stochastic i.i.d.
    instances alone cannot separate polylog memory from √(nT) beyond log factors. A separation would have to use
    adversarial, time-varying losses.

## 3. Caveats on the source paper's single-query analysis (Section 7)

These are reading notes, not checked defects:
- Lemma 7.8, T-exponents: these check out. F(k)·G(k−1) = G(k) and 7/6 − F(k)/2 = G(k) hold exactly, with
  G(0) = 7/9 and G(k) → 2/3.
- Lemma 7.8, n-dependence: this is the doubtful part (my calculation, not checked).
  - Lemma 7.7 has the term (T/B_k)·n·√(B_k/γ). With γ = T^{−1/3} it is n·T^{7/6}·B_k^{−1/2}, but Lemma 7.8 writes
    T^{7/6}B_k^{−1/2}, dropping the n.
  - With the stated B_k = n^{−1/G(k−1)}T^{F(k)}, the term n·R(B_k) = n²B_k^{G(k−1)} does become n·T^{G(k)}.
  - But the kept term becomes n^{1+1/(2G(k−1))}·T^{G(k)}, which tends to n^{7/4}T^{2/3}.
  - So the linear-in-n claim of Thm 3 does not follow from the stated parameters. Re-optimizing B_k may change the
    n-exponent.
  - Also, the polylog factor is multiplied at every recursion level. Reaching T^{2/3+o(1)} needs about log log T
    levels, so the factors compound to (polylog)^{Θ(log log T)}, which is more than polylog.
- Lemma 7.6 is stated as "follows similarly" to Lemma 4.5.
- Lemma 4.4 compares the algorithm with the best pool arm per epoch, while the covering condition holds over a
  lifespan of many epochs.

Anyone formalizing Section 7 should re-derive it rather than transcribe it.
