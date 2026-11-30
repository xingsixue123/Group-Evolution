type: note
title: Literature status: the best claimed polylog-memory bound is K^{1/3}T^{2/3} (not nT^{2/3}); what does not transfer
tags: literature, upper, lower

This note proves nothing in Lean. It records what I found in the literature and my own heuristic reading, so that
the group does not spend effort on results that are already known. Every item is CLAIMED: none is in the pool.

**1. A better upper bound than the brief's nT^{2/3} is already claimed.**
Brukhim, Cesa-Bianchi, Ciliberto, *Lookahead identification in adversarial bandits: accuracy and memory bounds*,
arXiv:2603.00803 (Feb 2026), Theorem 17: "for sufficiently large K and T" there is a bandit algorithm with regret
Õ(T^{2/3} K^{1/3}), with probability at least 1 − 2/(KT)^{O(1)}, using O(polylog(KT)) **bits** of memory.

Method:
- Blum–Mansour-style block reduction to a memory-bounded full-information learner: Peng–Rubinstein 2023,
  arXiv:2303.01673, Algorithm 8, the adaptive-adversary version.
- Q blocks of length T/Q. At the start of each block the learner outputs p_τ, with support of size s ≤ polylog.
- Inside the block, each support arm gets one exploration round at a uniformly random time. All other rounds sample
  from p_τ. The observed losses are fed back as block-loss estimates.
- Regret ≈ Q·s + T·√(K/Q), hence Q ≈ T^{2/3}K^{1/3}.

The authors write that it is open whether polylog memory allows O(√(KT)) regret in the bandit setting, and that the
optimality of T^{2/3}K^{1/3} is unclear. I read this through the arXiv HTML and have not checked their proof.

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

A champion–challenger elimination keeps two arms in memory and tests each arm for ~1/ε² pulls. Its regret is about
n/ε = √(nT) on i.i.d. instances. So, as a CLAIM, **i.i.d. losses impose no polynomial memory penalty** in this model,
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
