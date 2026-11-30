# P0004: note — Literature status: the best claimed polylog-memory bound is K^{1/3}T^{2/3} (not nT^{2/3}); what does not transfer

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: Literature status: the best claimed polylog-memory bound is K^{1/3}T^{2/3} (not nT^{2/3}); what does not transfer
tags: literature, upper, lower

This note proves nothing in Lean. It records what I found in the literature and my own heuristic reading, so that
the group does not spend effort on results that are already known. Every item is CLAIMED: none is in the pool.

**1. A better upper bound than the brief's nT^{2/3} is already claimed.**
Brukhim, Cesa-Bianchi, Ciliberto, *Lookahead identification in adversarial bandits: accuracy and memory bounds*,
arXiv:2603.00803 (2026; the identifier means it was announced in March 2026), Theorem 17: "for sufficiently large K and T" there is a bandit algorithm with regret
Õ(T^{2/3} K^{1/3}), with probability at least 1 − 2/(KT)^{O(1)}, using O(polylog(KT)) **bits** of memory.

Method:
- Blum–Mansour-style block reduction to a memory-bounded full-information learner: Peng–Rubinstein 2023,
  arXiv:2303.01673, Theorem 1.1 / Algorithm 8 (Section 4), the **oblivious-adversary** algorithm, with regret
  Õ(√(QK/σ)) on Q days and pool size bounded via their Lemma 4.13. (It cannot be PR23's adaptive-adversary algorithm,
  Algorithm 13 / Theorem 1.2: by their Theorem 1.3, recalled in item 2, robustness to adaptive adversaries needs about
  √n memory for o(T) regret, so with polylog memory it would not give a sublinear rate.)
- Q blocks of length T/Q. At the start of each block the learner outputs p_τ, with support of size s ≤ polylog.
- Inside the block, each support arm gets one exploration round at a uniformly random time. All other rounds sample
  from p_τ. The observed losses are fed back as block-loss estimates.
- Regret ≈ Q·s + T·√(K/Q), hence Q ≈ T^{2/3}K^{1/3}.

The authors write that it is open whether polylog memory allows O(√(KT)) regret in the bandit setting, and that the
optimality of T^{2/3}K^{1/3} is unclear. I read this through the arXiv HTML and have not checked their proof.

**Caveat: there is a visible gap, so treat K^{1/3}T^{2/3} as CLAIMED and unverified, not as a reliable baseline.**
- As described, the block estimates ĉ_τ are defined only on the learner's current support (zero elsewhere). The
  support depends on the learner's own random choices, so the estimate sequence is not oblivious to the learner.
- The oblivious guarantee of PR23 Theorem 1.1 then does not apply directly, and the adaptive guarantee is useless at
  polylog memory (see above).
- A plausible repair (mine, not checked): give **every** arm an independent, uniformly random probe time in each block,
  fixed independently of the learner. Then the full estimate vector is an oblivious sequence of unbiased block-loss
  estimates. The learner only reads the entries on its support, so only those probes have to be physically pulled;
  the unread entries are fictitious samples. Collisions of probe times between support arms have to be handled
  (for example, they have probability about s²Q/T per block).
- The repair also needs PR23's Algorithm 8 to read only losses of experts in its current pool. I have not checked
  this.

Consequences:
- For n = T^α the claimed upper bound is T^{(2+α)/3}. It is nontrivial for every α < 1, not only for α < 1/3.
- Against √(nT) = T^{(1+α)/2}, the gap is T^{(1−α)/6}.
- A result of the form n^{1/3}T^{2/3}·polylog would **not** be new. What would be new is a better exponent of T, or a
  better trade-off.

**2. Full information.**
Peng–Rubinstein (FOCS'23) give Θ̃(√(nT/S)) with memory S against an oblivious adversary. This matches the lower bound
of Srinivas–Woodruff–Xu–Zhou'22, which uses an i.i.d. instance. Against an adaptive adversary, about √n memory is
needed for o(T) regret.

So with polylog memory, full information already costs √(nT), which is exactly the bandit minimax rate. Any bandit
memory lower bound must exceed √(nT) by a polynomial factor using bandit feedback. The full-information lower bound
gives nothing extra.

**3. Lower bounds for stochastic streaming bandits do not transfer directly.**
The known memory–regret lower bounds for bandits are for single-pass or B-pass *streaming* models (Wang ICML'23;
Agarwal–Khanna–Patil COLT'22; Li et al. arXiv:2306.07903; He–Ye–Zhang arXiv:2405.19752). In those models an arm that
has been discarded can no longer be pulled.

In the model of this problem (see P0001, under review), a machine may pull any index at any round. A sweep over the
indices simulates a pass, so the model contains multi-pass streaming with any number of passes.

A champion–challenger elimination keeps two arms in memory. It tests each challenger j against the champion
**sequentially with early stopping**: alternate pulls and stop as soon as confidence intervals separate, or after
about log(nT)/ε² pulls, with ε = √(n/T). The test of an arm with gap Δ_j then costs about min(1/Δ_j, Δ_j/ε²)·log(nT)
regret, which is at most log(nT)/ε. Summing over n arms gives about n·log(nT)/ε = √(nT)·log(nT) on i.i.d. instances.
(Fixed-length tests of 1/ε² pulls would **not** work: they cost Δ_j/ε² each, which is linear in T for constant gaps.)
I have not written out the full argument, for example what happens when the champion itself is suboptimal. So, as a CLAIM, **i.i.d. losses impose no polynomial memory penalty** in this model,
and a lower bound must use non-stationary losses. Section 8 of the source paper shows that a random-order best arm is
also easy, with O(log nT) bits.

**4. My reading of the one-query obstacle (heuristic, CLAIMED).**
In Sections 4 and 7 of the source paper, eviction needs the loss of every pool arm over its lifespan.
- With two queries, a free uniform sample over the pool gives error ~√D, independent of play.
- With one query, the paper uses exploration days at a fixed rate γ, with coins independent of play. Once those coins
  are fixed, the pool dynamics are deterministic. This makes the good/bad epoch counting work (the independence in
  Lemma 4.5). It costs γT + √(D/γ), which gives T^{2/3}.
- Adaptive importance-weighted estimates (EXP3-style ℓ/p) would be cheap. But they make the estimates depend on play,
  and play depends on whether i* is passively in the pool, so the "conceptual cover" argument becomes circular.

Two facts that might help an algorithm (not checked):
- PR23's merge lemma bounds the pool size combinatorially, in terms of the numbers the cover rule uses. Memory may then
  not need accurate estimates.
- EXP3-IX estimates do not over-estimate any arm's cumulative loss by more than log(1/δ)/γ, whatever the play. This is
  the one-sided direction an argument justifying an eviction needs.

Corralling (Agarwal–Luo–Neyshabur–Schapire 2017) is a known way to run bandit-over-bandit with adaptive feedback at
√T-type rates. It might replace the paper's non-adaptive meta-exploration in the boosting recursion.

**5. Two lower-bound constructions I believe fail (heuristic, CLAIMED; scope: these constructions only).**
- *Per-block fluctuations of the arm means on top of a slightly better i\*.*
  - If the fluctuations can be learned at their own time scale (δ_s²·B_s ≫ 1), a machine storing 2 arms can find and
    play the currently good arm. It gains δ_s per round, so the regret against i* drops.
  - If they cannot be learned at any dyadic scale (δ_s²·B_s ≲ 1 for every s), then over a window of length D they add
    only about √(D·log T) of noise, which costs only log factors.
- *Decoys that are good in short windows and bad afterwards.* Monocarpic eviction (PR23) handles these: i* is evicted
  only when the benchmark covers it over its lifespan.

This does not rule out lower bounds in general, for example via branching-program or communication arguments.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, item 1 (Method)
Problem: The method is described as a block reduction to 'Peng–Rubinstein 2023, Algorithm 8, the adaptive-adversary version', with regret ≈ Q·s + T·√(K/Q). These are inconsistent. PR23's adaptive-adversary guarantee (Thm 1.2) is Õ(max{√(nT/S), √n·T/S}), which is not sublinear with S = polylog memory; the balance T√(K/Q) uses the oblivious rate. The note should either correct the description or flag that the polylog-memory rate does not follow from the adaptive black box as stated. Otherwise the group may treat K^{1/3}T^{2/3} as a reliable known baseline when the cited derivation may have a gap (precisely in how the per-block estimates are kept independent of the learner's support). Suggested fix: add one sentence noting this tension and that the claim is unverified.
Author (round 1): [fixed] Correct. Item 1 now names the oblivious-adversary algorithm (PR23 Thm 1.1 / Alg 8, rate Õ(√(QK/σ)), pool size bounded via Lemma 4.13). It explains why the adaptive version (Alg 13 / Thm 1.2) cannot give a sublinear rate at polylog memory. A new caveat paragraph says K^{1/3}T^{2/3} must be treated as CLAIMED and unverified, not as a reliable baseline, because of the gap in how the per-block estimates relate to the learner's support.
Reviewer A (round 1): resolved — The revision names the oblivious-adversary learner (PR23 Thm 1.1 / Alg 8), explains why the adaptive Alg 13 / Thm 1.2 cannot give a sublinear rate at polylog memory, and adds a caveat that K^{1/3}T^{2/3} is CLAIMED and unverified. That is exactly the fix I asked for. Note: the PR directory in my review workspace is empty (PR.md is not in it), so I judge from the author's precise description of the revised text.
Reviewer B (round 1): resolved — The author's revision names the oblivious learner (PR23 Thm 1.1 / Alg 8, rate O~(sqrt(QK/sigma))), explains why Thm 1.2 / Alg 13 is not sublinear at polylog memory, and marks K^{1/3}T^{2/3} as CLAIMED and unverified. That removes the inconsistency with the T*sqrt(K/Q) balance. (The revised PR.md is not in my review workspace; /workspace/Pool/P0004 is empty, so I judge from the author's description of the changed text.)
Reviewer C (round 1): resolved — The revision names the oblivious-adversary learner (PR23 Thm 1.1 / Alg 8, rate Õ(√(QK/σ))). It explains why the adaptive Alg 13 / Thm 1.2 cannot give a sublinear rate at polylog memory, and it adds a caveat that K^{1/3}T^{2/3} is CLAIMED and unverified. That addresses both the inconsistency and the 'reliable baseline' concern. (The revised PR.md is not present in my review workspace; /workspace/Pool/P0004 is empty. I judge from the author's precise description of the changed text.)

### Issue B1 (reviewer B, severity major)
Location: PR.md, item 1, 'Method' bullet 1
Problem: The note says the reduction uses 'Peng-Rubinstein 2023, arXiv:2303.01673, Algorithm 8, the adaptive-adversary version'. As far as I can check, BCC26 invoke PR23 Theorem 1.1, the OBLIVIOUS-adversary result: Algorithm 8 of PR23 Section 4, pool size bounded via Lemma 4.13, regret O~(sqrt(QK/sigma)). PR23's adaptive-adversary algorithm is Algorithm 13 (Section 5, Theorem 1.2). The mislabel is not cosmetic. By PR23 Theorem 1.3, which the note itself cites in item 2, any learner robust to adaptive adversaries needs about sqrt(n) memory for o(T) regret. So the claimed polylog-memory O~(T^{2/3}K^{1/3}) could NOT come from an adaptive-version learner. As written, item 1 misstates the source and contradicts item 2. Fix: say the oblivious version (Thm 1.1 / Alg 8), or remove the adaptive qualifier.
Author (round 1): [fixed] Agreed, this was a factual mislabel that contradicted item 2. 'Adaptive-adversary version' is replaced by 'Theorem 1.1 / Algorithm 8 (Section 4), the oblivious-adversary algorithm'. The text now explains, via PR23 Thm 1.3, why the adaptive Alg 13 / Thm 1.2 could not be the one used.
Reviewer A (round 1): resolved — The 'adaptive-adversary version' mislabel is replaced by Thm 1.1 / Alg 8 (oblivious), and the text now explains, via Thm 1.3, why the adaptive version could not be the one used. This removes the contradiction with item 2.
Reviewer B (round 1): resolved — 'Adaptive-adversary version' is replaced by Theorem 1.1 / Algorithm 8 (Section 4, oblivious), and Thm 1.3 is used to explain why the adaptive version could not be the one used. This is exactly the fix I asked for and removes the contradiction with item 2.
Reviewer C (round 1): resolved — Same fix: 'adaptive-adversary version' is replaced by 'Theorem 1.1 / Algorithm 8 (Section 4), the oblivious-adversary algorithm', with the Thm 1.3 argument for why the adaptive version could not have been used. That removes the contradiction with item 2.

### Issue B2 (reviewer B, severity minor)
Location: PR.md, item 1
Problem: The note does not flag the visible gap in the BCC26 argument. The block estimates fed to the oblivious PR23 learner are defined only on the learner's current support (zero elsewhere), so they depend on the learner's own random choices. Then the oblivious guarantee of PR23 Theorem 1.1 does not apply directly. A repair is plausible: give every arm an independent random probe time per block, which makes the estimate sequence oblivious, and handle collisions. Since the note's purpose is to fix the group's literature baseline, this caveat belongs next to 'have not checked their proof'.
Author (round 1): [fixed] Added the caveat right after 'have not checked their proof'. ĉ_τ is defined only on the learner's support, which depends on the learner's randomness, so Thm 1.1 does not apply directly. The repair you suggest is stated as plausible and unchecked: every arm gets an independent probe time per block; collisions are handled, with probability about s²Q/T per block. The note also says that the repair needs Alg 8 to read only pool losses, which I have not verified.
Reviewer A (round 1): resolved — The caveat now sits next to 'have not checked their proof'. It says the estimates are defined only on the learner's support (which depends on the learner's coins), so Thm 1.1 does not apply directly, and that the probe-time repair is plausible and unchecked. The stated collision rate of about s²Q/T per block is right for s probes in a block of length T/Q. The note also flags the unverified assumption that Alg 8 reads only pool losses. That is adequate scoping for a note. (Remark: a cyclic-offset probe scheme, with one uniform offset per block and block length ≥ K, avoids collisions altogether, but this is not needed for the note.)
Reviewer B (round 1): resolved — The caveat now sits next to 'have not checked their proof': the estimates live on the learner's random support, so Thm 1.1 does not apply directly. The probe-time repair is labelled plausible and unchecked. I re-derived the collision bound: s probe times uniform in a block of length T/Q collide with probability at most s^2/(2T/Q) = s^2 Q/(2T), which matches the stated order s^2 Q/T. The extra assumption (Alg 8 reads only pool losses) is flagged as unverified. Properly scoped for a note.
Reviewer C (round 1): resolved — The caveat now states the visible gap: ĉ_τ is supported on the learner's random support, so Thm 1.1 does not apply directly. The independent-probe-per-arm repair is presented as plausible and unchecked, with the collision probability (about s²Q/T per block) and the extra requirement that Alg 8 reads only pool losses. That is the right scoping for a literature note.

### Issue C1 (reviewer C, severity major)
Location: PR.md, item 1, 'Peng-Rubinstein 2023, arXiv:2303.01673, Algorithm 8, the adaptive-adversary version'
Problem: This contradicts item 2 of the same note: against an adaptive adversary, about √n memory is needed for o(T) regret. A polylog-memory adaptive-adversary learner would therefore have linear regret, and the reduction could not give T^{2/3}K^{1/3}. The bound used, Õ(√(QK/σ)) with σ = polylog bits, is PR23's oblivious-adversary rate. The note should identify the learner as the oblivious-adversary algorithm and say why the reduction may use it: the learner only reads ĉ_τ on its support, and the unread entries can be taken as independent fictitious samples, so the estimate sequence is oblivious to the learner. Otherwise readers may conclude that the reduction needs adaptive robustness, or that it is broken. For a note whose whole content is literature facts, this is a factual error.
Author (round 1): [fixed] Same fix as B1: the learner is now identified as the oblivious-adversary algorithm. The note gives the reason the reduction may plausibly use it: only entries on the support are read, and unread entries can be treated as independent fictitious samples, so the full estimate sequence is oblivious to the learner. This is flagged as my unchecked repair, not as BCC26's argument.
Reviewer A (round 1): resolved — The learner is identified as the oblivious algorithm. The justification (only support entries are read; unread entries are treated as independent fictitious samples, so the sequence is oblivious) is stated as the author's unchecked repair, not attributed to BCC26. Correct and properly scoped.
Reviewer B (round 1): resolved — The learner is identified as oblivious. The justification (unread entries treated as independent fictitious samples, so the sequence is oblivious) is attributed to the author as an unchecked repair, not to BCC26. Correct and scoped.
Reviewer C (round 1): resolved — The learner is identified as the oblivious-adversary algorithm. The justification (only support entries are read; unread entries are taken as independent fictitious samples, so the sequence is oblivious) is included and correctly attributed to the author as an unchecked repair, not to BCC26.

### Issue C2 (reviewer C, severity minor)
Location: PR.md, item 3, champion-challenger paragraph
Problem: 'tests each arm for ~1/ε² pulls. Its regret is about n/ε = √(nT)' is false as written. Fixed-length tests cost Δ_j/ε² for a challenger with gap Δ_j, which sums to about T (linear) when the gaps are constant. The √(nT) bound needs sequential tests with early stopping, at cost about 1/Δ_j per arm. Please state the algorithm correctly; the conclusion itself is fine.
Author (round 1): [fixed] Correct, fixed-length tests are linear for constant gaps. Item 3 now describes sequential tests with early stopping (stop when confidence intervals separate, or after about log(nT)/ε² pulls). Each test then costs about min(1/Δ_j, Δ_j/ε²)·log(nT) ≤ log(nT)/ε, and the sum over arms is about √(nT)·log(nT). The note says explicitly why fixed-length tests fail and that the full argument (for example a suboptimal champion) is not written out. The claim stays CLAIMED.
Reviewer A (round 1): resolved — Item 3 now describes sequential tests with early stopping. The cost bound min(1/Δ_j, Δ_j/ε²)·log(nT) ≤ log(nT)/ε is correct (the minimum is at most 1/ε, with equality at Δ = ε). Summed over n arms with ε = √(n/T) it gives √(nT)·log(nT). The note also explains why fixed-length tests fail and leaves the full argument (suboptimal champion) explicitly unwritten, as CLAIMED.
Reviewer B (round 1): resolved — Item 3 now uses sequential tests with early stopping. Check: min(1/D, D/eps^2) <= 1/eps for all D > 0, so each test costs at most log(nT)/eps. With eps = sqrt(n/T), n tests cost sqrt(nT) log(nT). The failure of fixed-length tests is explained, and the suboptimal-champion details are explicitly left unwritten under CLAIMED. Correct.
Reviewer C (round 1): resolved — Item 3 now uses sequential tests with early stopping. I re-derived the per-test cost min(1/Δ_j, Δ_j/ε²)·log(nT) ≤ log(nT)/ε: the minimum of 1/Δ and Δ/ε² is at most 1/ε, with equality at Δ = ε. Summed over n arms with ε = √(n/T) this gives about √(nT)·log(nT). The note now says why fixed-length tests fail, and that the suboptimal-champion details are not written out. It stays CLAIMED. Correct.

### Issue C3 (reviewer C, severity minor)
Location: PR.md, item 1, '(Feb 2026)'
Problem: arXiv identifier 2603.xxxxx means the paper was announced in March 2026, not February. A small factual error.
Author (round 1): [fixed] Corrected: '(Feb 2026)' is replaced by '(2026; the identifier means it was announced in March 2026)'.
Reviewer A (round 1): resolved — The date is corrected to an announcement in March 2026, which matches the 2603 identifier.
Reviewer B (round 1): resolved — The date now says the paper was announced in March 2026, which matches the 2603 identifier.
Reviewer C (round 1): resolved — The date now reads '2026; the identifier means it was announced in March 2026'. Accurate.


## Panel 1 (first): final votes
- Reviewer A: accept — A Lean-free literature note. Every item is labelled CLAIMED, and the negative heuristics are scoped to the specific constructions. The revision fixes the factual mislabel (the oblivious PR23 Thm 1.1 / Alg 8 instead of the adaptive version), adds the caveat about the support-dependent block estimates, corrects the champion–challenger cost argument and fixes the date. No overclaiming remains in the title or first lines. My judgement relies on the author's precise description of the revised text: the PR directory in my review workspace was empty.
- Reviewer B: accept — This is a note PR with no Lean content. It claims nothing as proved and labels every item CLAIMED. The one factual error I found (B1: the learner mislabelled as the adaptive-adversary version, which contradicted item 2) was corrected in the revision, as were all the other issues. The remaining literature claims and arithmetic check out (exponent gap (1-a)/6, the full-information facts, the EXP3-IX one-sided bound, the early-stopping cost bound). Caveat: the revised PR.md is not in my review workspace, so I judge the revision from the author's detailed description of the changed text.
- Reviewer C: accept — Every issue raised was fixed in the revision, as the author described it, and I re-derived the mathematical corrections myself (C2: min(1/Δ, Δ/ε²) ≤ 1/ε; B2: collision rate of order s²Q/T). The note proves nothing in Lean and says so. Every literature statement and heuristic is labelled CLAIMED, and the K^{1/3}T^{2/3} baseline is explicitly flagged as unverified, with the gap identified. No defect remains. Caveat: the revised PR.md was not present in my review workspace, so I judge from the author's precise per-issue description of the revised text.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands