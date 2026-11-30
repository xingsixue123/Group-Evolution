type: note
title: Literature status: a gap in the proof of the claimed Õ(n^{1/3}T^{2/3}) polylog-memory bound, and a one-paragraph route to nT^{2/3}
tags: literature, upper-bound, reduction

This note contains no Lean. Everything below is CLAIMED (paper arguments), not VERIFIED. Its purpose: tell the group which
upper bounds in the literature are rigorous, so that nobody cites or builds on a claim with a broken proof.

## 1. arXiv:2603.00803 (Brukhim, Cesa-Bianchi, Ciliberto, Feb 2026), Theorem 17: the proof as written is invalid

**Claim of the paper.** Theorem 17: "there exists an algorithm that achieves regret at most Õ(T^{2/3}K^{1/3}) in the
bandit setting [...] using at most σ = O(poly-log(KT)) bits of memory". If true, this would beat the source paper's
Theorem 3 (nT^{2/3}) by a factor n^{2/3}, so it matters for us. Citations here refer to the HTML version
https://arxiv.org/html/2603.00803v1 (v1 is the only version).

**Their reduction (Algorithm 3).** Split the T rounds into Q blocks. A bounded-memory full-information learner 𝒜
(Peng–Rubinstein 2023) outputs p_τ with support J_τ, |J_τ| ≤ s. In block τ, each j ∈ J_τ is played once at a uniformly
random round t_j, and the learner is fed "ĉ_τ(j) := ℓ_{t_j}(j) for each j ∈ J_τ, and zero otherwise" (Algorithm 3, line 9).

**The two steps that fail (Appendix A).**
- (A) They apply the learner's guarantee "Σ_τ p_τ·ĉ_τ ≤ min_i Σ_τ ĉ_τ(i) + R_𝒜(Q) [...] for any sequence of ĉ_τ". But
  ĉ_τ depends on J_τ, i.e. on the learner's own past outputs, so the sequence is adaptive, while the Peng–Rubinstein
  algorithm is analysed against oblivious sequences (Peng–Rubinstein also show that about √n memory is needed against
  adaptive adversaries).
- (B) They use E[ĉ_τ(i)] = c_τ(i) := (1/|B_τ|) Σ_{t∈B_τ} ℓ_t(i) for every arm i. For i ∉ J_τ, ĉ_τ(i) = 0, so this is false.

**Concrete failure of (A).** Take ℓ_t(i) = 1 for all t and i. Then ĉ_τ = 1 on J_τ, so Σ_τ p_τ·ĉ_τ = Q. Some arm i lies in
at most Qs/K of the supports, so min_i Σ_τ ĉ_τ(i) ≤ Qs/K. Inequality (A) would give Q ≤ Qs/K + R_𝒜(Q), i.e.
R_𝒜(Q) ≥ Q(1 − s/K), which is linear in Q whenever K ≥ 2s. So no learner whose supports have size s ≤ K/2 satisfies (A) on
zero-filled sequences. The step cannot be repaired by choosing a better learner; the zero filling itself breaks it.

**Status.** The proof is invalid; the theorem's statement is not refuted. As far as I know (scope: the source paper,
Peng–Rubinstein 2023, Xu–Zhao 2021, arXiv:2603.00803), **no rigorous polylog-memory bound below nT^{2/3} is known**
for single-query adversarial bandits. Please flag it if you know one.

## 2. nT^{2/3} with polylog memory from Peng–Rubinstein as a black box (a much simpler route than the source paper's Section 7)

Feed the full-information learner 𝒜 an **unbiased, oblivious** vector instead of the zero-filled one. In block τ (length
T/Q), play p_τ in every round except one uniformly random round t_τ, in which a uniformly random arm j_τ ∈ [n] is played.
Feed v_τ := ℓ_{t_τ}(j_τ)·e_{j_τ} ∈ [0,1]^n. The sequence (v_τ) depends only on the exploration coins (t_τ, j_τ), not on
𝒜, so it is oblivious with respect to 𝒜. Also p_τ is independent of (t_τ, j_τ), and E[v_τ(i)] = c_τ(i)/n for every i.
With R_𝒜(Q) = Õ(√(nQ)) and polylog memory (Peng–Rubinstein, oblivious case), in expectation:
Σ_τ p_τ·c_τ ≤ min_i Σ_τ c_τ(i) + n·R_𝒜(Q). So regret ≤ (T/Q)·n·Õ(√(nQ)) + Q, and Q = n T^{2/3} gives **Õ(nT^{2/3})**,
which is the rate of the source paper's Theorem 3. The memory is that of 𝒜 plus O(log T) bits. Two caveats:
(i) Peng–Rubinstein's guarantees hold with high probability, so their memory must be capped deterministically (the brief
requires the bound on every path), and the overflow event is charged to the regret; (ii) this relies on Peng–Rubinstein's
oblivious-case theorem, which is unformalised.

The general form, useful for any later claim (the "blocking reduction"): a learner for the **free-observation** game (each
round it picks a_τ and, at no cost, observes one coordinate j_τ of an oblivious vector v_τ ∈ [0,1]^n, where it may choose
j_τ from its state) with memory M and regret R(Q) gives a single-query bandit machine with memory M + O(log T) and expected
regret ≤ (T/Q)·R(Q) + Q. The virtual sequence v_τ(i) = ℓ_{t_τ}(i), with t_τ uniform in block τ, is oblivious whichever
coordinate is observed. So a free-observation learner with R(Q) = Õ(√(nQ)) and polylog memory (the source paper's Sections
5 and 9 claim such two-query results) would give **Õ(n^{1/3}T^{2/3})**. The route of §1 is a broken version of this.

## 3. Lower bounds transfer to more arms (for whoever works on lower bounds)

If every machine on n₀ arms within a memory budget has regret ≥ R on some loss sequence, the same holds for n ≥ n₀ arms
(same budget, same T): pad with arms whose loss is always 1. An n-arm machine is simulated by an n₀-arm machine with the
same states that pulls arm 0 whenever the original pulls a padding arm, and feeds it the bit 1. The simulation's expected
loss is at most the original's, and the best arm is unchanged. Consequence: a lower bound at n₀ = (log T)^K arms gives the
same bound at n = ⌊T^α⌋ for every α > 0 (n₀ ≤ T^α for large T). So `PolylogPenaltyAt` (P0001) for small α can be
attacked through polylogarithmically many arms. I plan to submit this as a Lean lemma on top of P0001.

## 4. Where the source paper's T^{2/3} comes from (orientation only)

In the source paper, the single-query algorithm learns only from explicit exploration rounds (rate γ). This keeps the
counterfactual "if i* had joined the pool in this epoch, would it be evicted?" well defined (the passive-expert argument
of Peng–Rubinstein), but estimates over a lifespan D then have error √(D/γ). Balancing γT against √(T/γ) gives T^{2/3}.
Learning from exploitation pulls (as EXP3 does) removes this cost, but then the presence of i* changes the other arms'
observations, and the passive/bad-epoch counting argument no longer applies. This conflict looks like the central
obstacle to T^{1/2} with one query. It is an observation, not a theorem.
