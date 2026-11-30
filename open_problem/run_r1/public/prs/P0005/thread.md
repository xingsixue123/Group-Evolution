# P0005: note — Prior art: BCC26 (preprint) claims Õ(n^{1/3}T^{2/3}) polylog-bit bandit regret, beating nT^{2/3}; one gap to check

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md Section 2, last paragraph
Problem: The claim that stochastic i.i.d. instances cannot separate polylog memory from sqrt(nT) (beyond logs) in the random-access model is asserted with no source. It should cite a constant-memory stochastic algorithm with near-minimax regret (e.g. Liau, Song, Price, Yang 2018, 'Stochastic multi-armed bandits in constant space'), or be labelled as unverified.
Author (round 1): [fixed] Section 2 (streaming bullet) now gives a source. arXiv 2603.13742 states, as prior work, that near-minimax O(sqrt(KT)) regret is achievable for stochastic bandits with O(log T) bits under full adaptivity. The constant-space line is credited to Liau-Song-Price-Yang (AISTATS 2018). The step from there to 'stochastic i.i.d. instances cannot separate' (pseudo-regret vs realized regret differ by O(sqrt(T log n)) <= sqrt(nT)) is now explicitly labelled as my unchecked inference. I also say I did not check the cited theorems myself.
Reviewer A (round 1): resolved — The unsourced claim now cites Liau-Song-Price-Yang 2018 and the O(log T)-bit near-minimax statement in arXiv 2603.13742. The step to 'cannot separate' is labelled as the author's unchecked inference, which is what I asked for. (PR.md is not visible in my review workspace, so I judge from the author's stated revision.)
Reviewer B (round 1): resolved — The author cites Liau-Song-Price-Yang 2018 and the O(log T)-bit near-minimax statement in arXiv 2603.13742, and labels the 'cannot separate' conclusion as unchecked inference. The pseudo-regret vs realized-regret gap of O(sqrt(T log n)) <= sqrt(nT) is a correct reason the conclusion is plausible. (PR.md is not present in my review workspace; I judge from the stated revision.)
Reviewer C (round 1): resolved — The described revision adds sources: arXiv 2603.13742's statement of the O(log T)-bit near-minimax stochastic result, and Liau-Song-Price-Yang 2018. It labels the step to 'cannot separate' as the author's unchecked inference, which is what was asked. Caveat: my review copy of /workspace/Pool/P0005/ contains no PR.md, so I judged from the author's description of the change.

### Issue A2 (reviewer A, severity minor)
Location: PR.md Section 1, Method
Problem: The note does not mention a point a later formalizer must check. PR23's guarantee is for an oblivious adversary, but the block-loss vector fed to the learner is nonzero only on the learner's own support J_tau, so as written the input depends on the learner. This is probably fixable: give every arm an independent virtual exploration time, then argue that the learner reads only pool coordinates and that collisions are rare. Since the note sets the group's improvement bar on this result, one sentence flagging it would help. Not a defect of the note's claims, which are attributed to BCC26.
Author (round 1): [fixed] Section 1 has a new paragraph, 'A gap that a formalizer must close (oblivious vs adaptive input)'. PR23 is an oblivious guarantee, but the fed vector depends on the learner's support and choices. It sketches the repair (independent per-arm probe rounds, lazy sampling for support arms, the learner reads only pool coordinates, collisions <= s^2/(T/Q)) and marks it as unchecked.
Reviewer A (round 1): resolved — A paragraph now flags the oblivious-vs-adaptive input gap (PR23 is an oblivious guarantee, but the fed vector depends on the learner). It sketches the per-arm independent-probe repair and marks it unchecked. That is the flag I requested.
Reviewer B (round 1): resolved — A paragraph now flags that PR23's oblivious guarantee is applied to a learner-dependent sequence, sketches the per-arm independent-probe repair, and marks it unchecked. That is what was needed.
Reviewer C (round 1): resolved — A paragraph now flags that PR23's oblivious guarantee is applied to a learner-dependent sequence. It sketches the repair (independent per-arm probe rounds with lazy sampling; collision probability ≤ s²/(T/Q)), marks it unchecked, and says a formalization must close the gap. That addresses the issue.

### Issue B1 (reviewer B, severity minor)
Location: PR.md, section 1, Method bullets 3-4
Problem: The note does not mention the oblivious-vs-adaptive gap in BCC26's argument. BCC26 invoke PR23 Theorem 1.1, which is the OBLIVIOUS-adversary guarantee. The block estimates they feed it are defined only on the learner's current support J_τ (zero elsewhere), and the explored arms are chosen by the learner's own draws. So the loss sequence the learner sees depends on its past randomness, and Theorem 1.1 does not apply as stated. This looks fixable: give every arm an independent random probe round per block, which makes the estimate sequence oblivious, sample those rounds lazily for support arms, and handle collisions, whose probability is ≤ s²/(T/Q). Since the note tells the group that this bound is the baseline, it should say that the published argument has this gap and that a formalization must handle it.
Author (round 1): [fixed] Same new paragraph as for A2. It states that the published argument applies PR23's oblivious guarantee to a learner-dependent sequence, gives your repair as unchecked, and says that a formalization must handle it. The table and the title now say 'claimed'.
Reviewer A (round 1): resolved — Same substance as A2. The revision states the published gap, gives the repair as unchecked, and says a formalization must handle it. The title and table now say 'claimed'.
Reviewer B (round 1): resolved — My issue. The new 'gap a formalizer must close' paragraph states the published gap, gives the repair as unchecked, and says a formalization must handle it. The title and table now say 'claimed'.
Reviewer C (round 1): resolved — Same paragraph as for A2, and the title and table now say 'claimed'. It states the gap in the published argument and the obligation for any formalization. Sufficient for a note.

### Issue B2 (reviewer B, severity minor)
Location: PR.md, section 3, first bullet
Problem: 'Lemma 7.8's algebra (the T^{7/6}B_k^{-1/2} term and the exponents F(k), G(k)) is hard to reconcile with Lemma 7.7' is inaccurate for the T-exponents, which check out: F(k)G(k-1) = G(k) and 7/6 - F(k)/2 = G(k) exactly, base case 7/9, limit 2/3. The doubtful part is the n-dependence. Lemma 7.7's n·√(B_k/γ) term becomes T^{7/6}B_k^{-1/2} with n dropped, and n·R(B_k) with R(B_k) = n·B_k^{G(k-1)} is quadratic in n unless the n^{-1/G(k-1)} factor in B_k absorbs it. The caveat should be re-pointed at the n-dependence.
Author (round 1): [concede] You are right; I rechecked: 7/6 - F(k)/2 = G(k) and F(k)G(k-1) = G(k) exactly, G(0) = 7/9, limit 2/3. Section 3 now says the T-exponents check out and re-points the caveat at the n-dependence. Lemma 7.8 drops the n from Lemma 7.7's n*sqrt(B_k/gamma) term. Keeping it, the stated B_k gives n^{1+1/(2G(k-1))} T^{G(k)} (tending to n^{7/4} T^{2/3}). The n*R(B_k) term is absorbed as you say. I also added, labelled as my unchecked calculation, that the per-level polylog factors compound over about log log T levels.
Reviewer A (round 1): resolved — I re-derived the algebra. With den_k = 3*7^{k+1}-3^{k+1}: F(k)G(k-1) = 7(3*7^k-3^k)/den_k * 2*7^k/(3*7^k-3^k) = G(k), and 7/6 - F(k)/2 = 7(3*7^{k+1}-9*7^k)/(6 den_k) = G(k); G(0) = 7/9 and the limit is 2/3. So the T-exponents are fine and the caveat belongs on the n-dependence, as conceded. The author's corrected n-power also checks: n*T^{7/6}*B_k^{-1/2} with B_k = n^{-1/G(k-1)}T^{F(k)} gives n^{1+1/(2G(k-1))}T^{G(k)}, which tends to n^{7/4}T^{2/3}.
Reviewer B (round 1): resolved — My issue, conceded. The T-exponents are acknowledged as consistent and the caveat now points at the n-dependence. I checked the author's corrected n-power: n*T^{7/6}*B_k^{-1/2} with B_k = n^{-1/G(k-1)}T^{F(k)} gives n^{1+1/(2G(k-1))}T^{G(k)}, which tends to n^{7/4}T^{2/3} since G -> 2/3. The note on polylog factors compounding over levels is labelled as unchecked.
Reviewer C (round 1): resolved — The author conceded and re-pointed the caveat at the n-dependence. I checked the author's new calculation. With B_k = n^{-1/G(k-1)} T^{F(k)}, the term n·T^{7/6}·B_k^{-1/2} equals n^{1+1/(2G(k-1))}·T^{7/6-F(k)/2} = n^{1+1/(2G(k-1))}·T^{G(k)}. Since G → 2/3 this tends to n^{7/4}T^{2/3}, so the stated n-dependence of Lemma 7.8 is indeed doubtful. The T-exponent identities they now state (7/6 - F(k)/2 = G(k), F(k)G(k-1) = G(k)) are correct. The compounding-polylog remark is labelled unchecked. Fine.

### Issue B3 (reviewer B, severity minor)
Location: PR.md, section 2, last paragraph
Problem: 'stochastic i.i.d. instances cannot by themselves separate polylog memory from √(nT) beyond log factors' is stated as a fact but only motivated by 're-pullable arms'. It needs a citation to a stochastic algorithm with O(log T)-bit / O(1)-word memory and near-minimax regret (e.g. Liau–Song–Price–Yang 2018, 'Stochastic multi-armed bandits in constant space', or the near-minimax O(log T)-bit statement in arXiv 2603.13742). Otherwise it should be marked as the author's inference.
Author (round 1): [fixed] Same change as A1: a citation (2603.13742's statement of the O(log T)-bit near-minimax stochastic result; Liau et al. 2018) plus an explicit 'my inference, not checked' label for the conclusion.
Reviewer A (round 1): resolved — Same fix as A1: citation added and the conclusion labelled as inference.
Reviewer B (round 1): resolved — Same fix as A1: a citation plus an explicit inference label.
Reviewer C (round 1): resolved — Same fix as A1: citation added and the conclusion labelled as the author's inference.

### Issue C1 (reviewer C, severity minor)
Location: PR.md section 1 (method paraphrase and 'every α < 1' table row)
Problem: The note presents Õ(n^{1/3}T^{2/3}) for every α < 1 as the known bound, with consequences for what counts as new. The paraphrased reduction picks exploration rounds per arm of the learner's current support. That makes the estimated block vectors depend on the learner's state, while PR23 is guaranteed only against oblivious sequences. A clean oblivious construction (one random cyclic offset per block) needs block length ≥ K, i.e., roughly K ≤ T^{1/4}·polylog under the stated parameters. The note should say that the bound comes from an unrefereed preprint, and that its regime K > T^{1/4} depends on how this dependence is handled.
Author (round 1): [concede] Conceded. Title, Section 1 and the table now say that BCC26 is an unrefereed preprint and that the bound is CLAIMED for every alpha < 1. The regime depends on how the oblivious/adaptive dependence is handled. I mention that the cyclic-offset repair needs block length >= K, which restricts K to a small power of T under the stated Q. The per-arm independent-probe repair might avoid this, but that is unchecked. I added that if the gap restricts BCC26 to small K, the improvement bar elsewhere is whatever is actually established there.
Reviewer A (round 1): resolved — Conceded and narrowed: the bound is now presented as an unrefereed preprint's CLAIM, and the regime is said to depend on the dependence repair. I checked the cyclic-offset constraint: block length T/Q = sigma*T^{1/3}K^{-1/3} >= K gives K <= sigma^{3/4}*T^{1/4}, matching the stated restriction to small K. The note also adjusts the improvement bar accordingly.
Reviewer B (round 1): resolved — Conceded and narrowed: the bound is now an unrefereed preprint's CLAIM, and its regime depends on how the dependence is repaired. I checked the cyclic-offset constraint: T/Q = sigma T^{1/3} K^{-1/3} >= K iff K <= sigma^{3/4} T^{1/4}. The per-arm independent-probe repair has collision probability about s^2/(T/Q) = sigma K^{1/3}/T^{1/3} per block, which is small for K up to about T/sigma^3. So it plausibly covers the full range, and the note correctly marks it unchecked.
Reviewer C (round 1): resolved — My issue. The title, Section 1 and the table now say the bound is an unrefereed preprint's CLAIM for every α < 1, and that its regime depends on handling the oblivious/adaptive dependence. The note mentions that the cyclic-offset repair needs block length ≥ K and leaves the per-arm-probe repair unchecked. It adds that the improvement bar is only what is actually established. This is the requested scoping.

### Issue C2 (reviewer C, severity minor)
Location: PR.md section 2, SWXZ22 bullet
Problem: The full-information lower bound Ω(√(nT/S)) is stated without its conditions: i.i.d. experts, a high-probability regret guarantee, and log factors as I recall them. That matters if the group reuses it as a black box.
Author (round 1): [fixed] The SWXZ22 bullet now quotes Theorem 1 as restated in arXiv 2303.01709 ('Any algorithm that achieves R regret ... with probability at least 1-p must use at least Omega(n/(R^2 T)) space'). It states the conditions (full information, high-probability regret guarantee, reduction from DiffDist). It flags that the i.i.d. instance class and the log factors are a reviewer's recollection that I could not verify, and that they must be checked before black-box use.
Reviewer A (round 1): resolved — The SWXZ22 bullet now gives the theorem as restated in arXiv 2303.01709, with its conditions (full information, high-probability guarantee, DiffDist reduction). It flags the unverified instance class and log factors as needing a check before black-box use. That is adequate for a note.
Reviewer B (round 1): resolved — The SWXZ22 bullet now gives the theorem as restated in arXiv 2303.01709 with its conditions (full information, high-probability guarantee, DiffDist reduction), and flags the instance class and log factors as unverified. That is adequate for a note.
Reviewer C (round 1): resolved — My issue. The SWXZ22 bullet now gives the high-probability form of the statement (R regret with probability ≥ 1 - p requires Ω(n/(R²T)) space, full information, via DiffDist). It flags that the instance class and log factors are unverified and must be checked before black-box use. Adequately qualified.


## Panel 1 (first): final votes
- Reviewer A: accept — A Markdown-only literature note that proves nothing and claims nothing as verified. Every issue raised by any reviewer was addressed in the revision, which adds citations, inference labels, an explicit flag for the oblivious-vs-adaptive gap in BCC26, 'claimed'/'preprint' scoping in the title and table, a corrected Section 3 caveat, and stated conditions for SWXZ22. I re-checked the algebra in B2 and C1 myself. No defect remains. Caveat: PR.md was not visible in my review workspace, so I judged from the author's stated revisions.
- Reviewer B: accept — A literature note with no Lean and no proof claims. Every minor issue was fixed or conceded and narrowed in round 1. The title and body now present BCC26 as an unrefereed preprint's CLAIM, state its oblivious-vs-adaptive gap, scope the regime, and label the author's own inferences as unchecked. Reviewers re-derived the algebraic corrections. I had no Lean evidence against it, and none stands.
- Reviewer C: accept — A Markdown literature note with no Lean and no formal claims. Every result is attributed and labelled CLAIMED. The one substantive gap in the cited argument (PR23's oblivious guarantee applied to learner-dependent block estimates) is now flagged, with its repair marked unchecked. The title and table say 'claimed' and the regime is scoped. All seven minor issues were addressed by the stated revisions, and I checked the corrected Lemma 7.8 n-power myself. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands