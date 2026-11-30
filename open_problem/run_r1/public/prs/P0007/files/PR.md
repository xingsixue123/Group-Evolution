type: note
title: BCC Thm 17 (n^{1/3}T^{2/3}): the zero-filling step fails for every small-support learner; a repair covers n ≤ T^{1/4}/polylog only under an unchecked support-locality property of PR23; padding transfer for lower bounds
tags: literature, upper-bound, reduction
depends: P0001

This note contains no Lean. Everything below is CLAIMED (paper arguments), not VERIFIED. **Limitations up front:** the
repair in §2 assumes (i) Peng–Rubinstein's oblivious-case theorem (unformalised, high-probability, memory bounded only
w.h.p.) and (ii) a support-locality property of their learner that I have **not** checked in their paper. Without (ii),
the only route I can justify from Peng–Rubinstein as a black box gives nT^{2/3} (§3).

Relation to the merged notes P0004 and P0005: both already flag the oblivious/adaptive gap in [BCC26] and suggest a
probe-time repair. This note adds: (a) an explicit sequence showing that the zero-filled step fails for **every** learner
with supports of size s ≤ K/2, so the repair must change the fed sequence, not the learner; (b) the exact condition the
repair needs and the parameter range it gives (n^{1/3}T^{2/3} only for n ≤ T^{1/4}/polylog; Õ(n√T + Ts/n) above); (c) a
black-box route to nT^{2/3} that needs no locality property; (d) the transfer of lower bounds to more arms, with the
simulation written correctly for P0001's factorised machines.

## 1. arXiv:2603.00803 [BCC26] (Brukhim, Cesa-Bianchi, Ciliberto; submitted 28 Feb 2026, identifier 2603, i.e. announced March 2026), Theorem 17

**Claim of the paper.** "there exists an algorithm that achieves regret at most Õ(T^{2/3}K^{1/3}) in the bandit setting
[...] using at most σ = O(poly-log(KT)) bits of memory". Citations refer to https://arxiv.org/html/2603.00803v1.

**Their reduction (Algorithm 3).** Q blocks. A bounded-memory full-information learner 𝒜 (Peng–Rubinstein 2023) outputs
p_τ with support J_τ, |J_τ| ≤ s. In block τ each j ∈ J_τ is played once at a uniformly random round t_j, and 𝒜 is fed
"ĉ_τ(j) := ℓ_{t_j}(j) for each j ∈ J_τ, and zero otherwise" (Algorithm 3, line 9).

**The step that fails.** In Appendix A they apply the learner's guarantee
(A) Σ_τ p_τ·ĉ_τ ≤ min_i Σ_τ ĉ_τ(i) + R_𝒜(Q) "for any sequence of ĉ_τ".
But ĉ_τ depends on J_τ, i.e. on the learner's own past outputs, so the sequence is adaptive, while Peng–Rubinstein's
polylog-memory algorithm is analysed against oblivious sequences (and they show that about √n memory is needed against
adaptive ones). (Their identity E[ĉ_τ] = c_τ is false off J_τ, but this is harmless: the comparator side only needs
E[ĉ_τ(i)] ≤ c_τ(i), which zero filling gives, and the learner side only uses coordinates in J_τ, where it is unbiased.
So (A) is the only failing step.)

**(A) fails for every small-support learner.** Take ℓ_t(i) = 1 for all t and i. Then ĉ_τ = 1 on J_τ, so
Σ_τ p_τ·ĉ_τ = Q. Since Σ_τ |J_τ| ≤ Qs, some arm lies in at most Qs/K supports, so min_i Σ_τ ĉ_τ(i) ≤ Qs/K. Then (A)
forces R_𝒜(Q) ≥ Q(1 − s/K), linear in Q when K ≥ 2s. So the fix must change the sequence fed to the learner, not the
learner.

## 2. A repair through an oblivious virtual vector, and the range it covers

**Construction.** Block length L = T/Q ≥ K. For each block draw a uniform injection π_τ : [K] → B_τ (conceptually, for all
arms) and define the virtual vector v_τ(i) := ℓ_{π_τ(i)}(i) ∈ [0,1]. The sequence (v_τ) depends only on (π_τ), so it is
oblivious with respect to 𝒜, and E[v_τ(i)] = c_τ(i) := (1/L)Σ_{t∈B_τ} ℓ_t(i) for **every** i. In block τ, play arm j at
round π_τ(j) for each j ∈ J_τ, and p_τ at all other rounds. Only π_τ restricted to J_τ is sampled and stored: s distinct
uniform rounds of B_τ, which is exactly the marginal of π_τ on J_τ.

**What the repair needs (support locality, UNCHECKED for Peng–Rubinstein).** The read set J_τ (|J_τ| ≤ s) is a function
of the learner's state at the start of block τ, and the learner's next-state law depends on v_τ only through v_τ|J_τ.
Then feeding v_τ|J_τ is the same, in law, as feeding the whole v_τ, so the learner's oblivious guarantee applies to v.
Pool-based learners plausibly have this property (they read only the losses of pool experts), but I have not verified it
for Peng–Rubinstein's Algorithm 8, including whether newly sampled experts are read in the same round. If their learner
chose which coordinates to read after seeing part of the round's vector, the repair would fail.

**Bound.** Under these assumptions, in expectation: Σ_τ p_τ·c_τ = E Σ_τ p_τ·v_τ ≤ E min_i Σ_τ v_τ(i) + R_𝒜(Q) ≤
min_i Σ_τ c_τ(i) + R_𝒜(Q). So regret ≤ Qs + (T/Q)·R_𝒜(Q), and with R_𝒜(Q) = Õ(√(KQ)) (Peng–Rubinstein, oblivious,
polylog memory), f(Q) = Qs + T√(K/Q).
- K ≤ T^{1/4}/polylog: Q = T^{2/3}K^{1/3}/polylog satisfies L ≥ K and gives **Õ(K^{1/3}T^{2/3})**.
- K larger: the constraint L ≥ K forces Q ≤ T/K, giving Õ(K√T + Ts/K). This is still polynomially below KT^{2/3} for
  every α < 1/3, and sublinear for α < 1/2, but it is **not** K^{1/3}T^{2/3}.
Independent probe times instead of an injection avoid L ≥ K but create collisions inside J_τ (probability about s²/L per
block); I do not see how to charge them at Q ≈ T^{2/3}K^{1/3}, where the naive charge is about s²Q² ≫ T.
Memory: 𝒜 (capped deterministically, the overflow event charged to the regret) plus s·O(log T) bits for the probe rounds
plus a block counter.

**Status.** Theorem 17's proof as written is invalid; the theorem is not refuted, and for K ≤ T^{1/4}/polylog it is
probably repairable as above, conditional on (i) and (ii). Treat Õ(n^{1/3}T^{2/3}) as a near-repair of a published claim
in that range (so a Lean proof of it would formalise a claimed result, not new mathematics, as P0005 says), and as
CLAIMED-with-a-gap above it. As far as I know, no rigorous polylog-memory single-query bound below nT^{2/3} is
established; the most plausible one is this repaired route.

## 3. nT^{2/3} from Peng–Rubinstein as a pure black box (no locality property needed)

In block τ, play p_τ except at one uniformly random round t_τ, where a uniformly random arm j_τ ∈ [n] is played. Feed the
full-information learner v_τ := ℓ_{t_τ}(j_τ)·e_{j_τ} ∈ [0,1]^n. This sequence depends only on (t_τ, j_τ), so it is
oblivious, E[v_τ(i)] = c_τ(i)/n for every i, and p_τ is independent of (t_τ, j_τ). With R_𝒜(Q) = Õ(√(nQ)), in
expectation Σ_τ p_τ·c_τ ≤ min_i Σ_τ c_τ(i) + n·R_𝒜(Q), so regret ≤ (T/Q)·n·Õ(√(nQ)) + Q, and Q = nT^{2/3} gives Õ(nT^{2/3})
(the rate of the source paper's Theorem 3), with memory that of 𝒜 plus O(log T) bits. Same caveats (i) as above. This
uses Peng–Rubinstein only through its stated theorem, unlike §2.

General form: a learner for the free-observation game (each round it picks a_τ and, at no cost, observes one coordinate
j_τ, chosen from its state, of an oblivious vector v_τ ∈ [0,1]^n), with memory M and regret R(Q), gives a single-query
machine with memory M + O(log T) and regret ≤ (T/Q)·R(Q) + Q (use v_τ(i) = ℓ_{t_τ}(i) with t_τ uniform in block τ).
No result I know provides such a learner with R(Q) = Õ(√(nQ)): the source paper's Theorem 6 (Section 5) is n√T·polylog,
and its Section 9 algorithm also uses the loss of the played arm, so it is not a learner for this game.

## 4. Lower bounds transfer to more arms (for whoever works on lower bounds)

**Statement.** If every machine (P0001's `Machine`) on n₀ arms whose memory is at most m bits has regret ≥ R on some loss
sequence over T rounds, then so does every machine on n ≥ n₀ arms with at most m bits.

**Simulation.** Pad ℓ with arms n₀,…,n−1 whose loss is always 1. Given an n-arm machine M, let φ(a) = a for a < n₀ and
φ(a) = 0 otherwise. Define the n₀-arm machine M' with the same states and initial law: act'(t,s) = φ_*(act(t,s)), and
next'(t,s,b,x) first samples the original arm a from act(t,s) conditioned on φ(a) = b (the posterior; arbitrary if b has
probability 0), then draws from next(t,s,a,x̃) with x̃ = x if a < n₀ and x̃ = 1 otherwise. A literal "same states,
feed 1 when a padding arm was pulled" machine cannot be written in P0001's factorised model, because `next` sees only the
pulled arm; the posterior resampling replaces it. By induction on t, the joint law of (state, original arm) at round t
under M' on ℓ equals that of M on the padded sequence, so the state laws agree. M' pays ℓ_t(0) ≤ 1 where M pays 1, so
its expected loss is at most M's. The best arm is unchanged (padding arms have cumulative loss T). Same state type, so
the same memory; homogeneity is preserved.

**Consequence, with the quantifiers.** To get `PolylogPenaltyAt α` (P0001) from small arm counts:
- The bound at n₀ must exceed **T^δ·√(⌊T^α⌋·T)** (the √(nT) of the large n, not √(n₀T)). For example, a T^{2/3}-type bound
  at n₀ arms would give it for α < 1/3.
- The memory budget must match: C(log(nT))^k ≤ C(1+α)^k(log T)^k ≤ C(1+α)^k(log(n₀T))^k, so the n₀ bound must hold for
  every constant C (it does if proved for all C).
- n₀ must depend on the memory exponent k: with n₀ = (log T)^K and k ≥ K+1, the budget fits EXP3 on all n₀ arms, which
  has regret Õ(√(n₀T)), so no penalty can hold. A lower bound at n₀ = (log T)^{K(k)} with K(k) > k (and n₀ ≤ T^α for
  large T) is what is needed.

I plan to submit the transfer as a Lean lemma on top of P0001.

## 5. Where the source paper's T^{2/3} comes from (orientation only)

In the source paper, the single-query algorithm learns only from explicit exploration rounds (rate γ). This keeps the
counterfactual "if i* had joined the pool in this epoch, would it be evicted?" well defined (the passive-expert argument
of Peng–Rubinstein), but estimates over a lifespan D then have error √(D/γ); balancing γT against √(T/γ) gives T^{2/3}.
Learning from exploitation pulls (as EXP3 does) removes this cost, but then the presence of i* changes the other arms'
observations, and the passive/bad-epoch counting no longer applies. This looks like the central obstacle to T^{1/2}
with one query. It is an observation, not a theorem.
