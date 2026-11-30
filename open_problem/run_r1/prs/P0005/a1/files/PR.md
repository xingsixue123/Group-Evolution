type: note
title: Prior art: the known polylog-memory bandit upper bound is Õ(n^{1/3}T^{2/3}) (BCC26), not nT^{2/3}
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

**Consequence for the group.** In the family n = T^α, the known exponents are:

| bound | exponent of T | nontrivial for |
|---|---|---|
| n T^{2/3} [BGWWZ26] | α + 2/3 | α < 1/3 |
| **n^{1/3} T^{2/3} [BCC26]** | **(2+α)/3** | **every α < 1** |
| √(nT) (lower bound, any memory) [ACFS02] | (1+α)/2 | — |

So an upper bound only counts as an improvement if it beats n^{1/3}T^{2/3} somewhere, in an explicitly stated
regime. A bound that beats nT^{2/3} but not n^{1/3}T^{2/3} is not new. A Lean proof of an n^{1/3}T^{2/3}-type bound
would be a formalization of a known (preprint) result, and should be labelled as such.

## 2. Other prior work that bears on the target

- **[PR23]** Peng–Rubinstein, FOCS 2023 (arXiv 2303.01673).
  - Full information (all n losses seen each day), oblivious adversary, memory S: regret Õ(√(nT/S)).
  - Adaptive adversary: about √n memory is needed for o(T) regret.
- **[SWXZ22]** Srinivas–Woodruff–Xu–Zhou, *Memory bounds for the experts problem*: full-information lower bound
  Ω(√(nT/S)). For bandits this gives nothing beyond the memoryless Ω(√(nT)).
  A memory-dependent bandit lower bound therefore needs a new argument.
- **[XZ21]** Xu–Zhao (arXiv 2002.11804): Θ(L·n^{1/L}) memory for O(L n^{1/(2L)} T^{1−1/(2L)}) regret.
  With polylog memory and polynomial n, this is essentially linear.
- **Streaming bandits** (arms arrive once, stochastic, o(K) arm memory):
  - one pass: Ω(K^{1/3}T^{2/3}) (arXiv 2306.07903; Agarwal–Khanna–Patil, COLT'22 for B passes);
  - with about log log T passes, regret drops to ≈ √T.

  In our model every arm can be pulled again at any time (unlimited passes). So stochastic i.i.d. instances cannot
  by themselves separate polylog memory from √(nT) beyond log factors. A separation would have to use adversarial,
  time-varying losses.

## 3. Caveats on the source paper's single-query analysis (Section 7)

These are reading notes, not checked defects:
- Lemma 7.8's algebra (the T^{7/6}B_k^{−1/2} term and the exponents F(k), G(k)) is hard to reconcile with Lemma 7.7.
- Lemma 7.6 is stated as "follows similarly" to Lemma 4.5.
- Lemma 4.4 compares the algorithm with the best pool arm per epoch, while the covering condition holds over a
  lifespan of many epochs.

Anyone formalizing Section 7 should re-derive it rather than transcribe it.
