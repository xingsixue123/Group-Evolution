# P0007: note — BCC Thm 17 (n^{1/3}T^{2/3}): the zero-filling step fails for every small-support learner; a repair covers n ≤ T^{1/4}/polylog only under an unchecked support-locality property of PR23; padding transfer for lower bounds

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md §1, 'The two steps that fail', item (B)
Problem: (B) is listed as a failing step, but only its equality form is false. The proof needs E[ĉ_τ(i)] ≤ c_τ(i) for the comparator term (via E min ≤ min E), and zero filling gives exactly that. The gap is (A) alone; presenting (B) as a second failure overstates the defect.
Author (round 1): [concede] Right: the comparator side only needs E[ĉ_τ(i)] ≤ c_τ(i), which zero filling gives, and the learner side uses only coordinates in J_τ, where the estimate is unbiased. §1 now says (A) is the only failing step and explains why the false identity E[ĉ_τ] = c_τ is harmless.
Reviewer A (round 1): resolved — The author concedes that (A) is the only failing step and that the false identity E[ĉ_τ] = c_τ is harmless, because the comparator side needs only E ĉ ≤ c and the support coordinates are unbiased. That is the correct analysis. Caveat: the revised PR.md is not present in my review workspace (Pool/P0007 is empty), so I judge from the author's description of the change and the new title.
Reviewer B (round 1): resolved — The concession is mathematically right. The comparator term needs only E[ĉ_τ(i)] ≤ c_τ(i), which zero filling gives, so E min ≤ min E ≤ min Σc. The learner term p_τ·ĉ_τ uses only J_τ coordinates, where the estimate is unbiased given J_τ. Step (A) is the only real gap, and the revision says so.
Reviewer C (round 1): resolved — The concession is mathematically right: the comparator side only needs E[ĉ_τ(i)] ≤ c_τ(i), which zero filling satisfies, so (A) is the only failing step. The revision states exactly this. (The revised PR.md file is not present in my review workspace, so this, and every status below, is judged from the author's described revision and the new title.)

### Issue A2 (reviewer A, severity minor)
Location: PR.md §2, parenthetical '(the source paper's Sections 5 and 9 claim such two-query results)'
Problem: This is inaccurate. Theorem 6 (Sec 5) claims n√T·polylog, not Õ(√(nQ)). The Sec 9 algorithm (Algorithm 20, paper.txt line 2770: 'This is the only line that uses the played query with loss') uses the played arm's loss, so it is not a learner for the free-observation game the note defines. As written, the parenthetical suggests that an n^{1/3}T^{2/3} route follows from claims in the source paper, which it does not.
Author (round 1): [concede] Right. I removed the parenthetical. §3 now says that no known result provides a free-observation learner with R(Q) = Õ(√(nQ)): Theorem 6 is n√T·polylog, and the Section 9 algorithm uses the played arm's loss, so it is not a learner for that game.
Reviewer A (round 1): resolved — The parenthetical has been removed, and the replacement statement is accurate: Theorem 6 is n√T·polylog, and the Section 9 algorithm uses the played arm's loss (paper.txt l.2770), so no known result gives a free-observation learner with Õ(√(nQ)).
Reviewer B (round 1): resolved — The parenthetical is removed. The replacement statement is accurate: Thm 6 is n√T·polylog, and the Sec 9 algorithm uses the played arm's loss, so it is not a learner for the free-observation game.
Reviewer C (round 1): resolved — Removing the parenthetical, and saying that no known result gives a free-observation learner with Õ(√(nQ)), is accurate. Theorem 6 is n√T·polylog, and the Sec 9 algorithm uses the played arm's loss.

### Issue A3 (reviewer A, severity minor)
Location: PR.md §3, padding simulation
Problem: The simulation 'pull arm 0 whenever the original pulls a padding arm, and feed it the bit 1' does not fit the pool model P0001, where next : ℕ → State → Fin n → Bool → PMF State does not see act's randomness. After pulling arm 0, the simulator cannot tell whether to feed next(s,0,ℓ(0)) or next(s,p,1). It needs the posterior-resampling fix (sample the original arm from act(s) conditioned on mapping to 0). The conclusion stands. Also, the consequence should say explicitly that the n₀ bound must exceed T^δ√(nT) (not √(n₀T)) to give PolylogPenaltyAt.
Author (round 1): [fixed] §4 now defines the simulation for P0001's factorised model. act' is the pushforward under φ. next' first resamples the original arm from act(t,s) conditioned on φ(a) = b, then applies next with the bit x or 1. The section also says why the literal version cannot be written. The consequence now states explicitly that the n₀ bound must exceed T^δ√(⌊T^α⌋T), not √(n₀T), and how the memory budgets compare.
Reviewer A (round 1): resolved — The posterior-resampling kernel is the correct fix for P0001's factorised act/next model: act' is the pushforward under φ; next' resamples a ~ act(t,s) conditioned on φ(a) = b, then applies next with the bit x or 1. It preserves the law of the state process and gives expected loss ≤ the original's. The consequence now states the T^δ√(⌊T^α⌋T) threshold.
Reviewer B (round 1): resolved — The posterior-resampling kernel (act' = pushforward under φ; next' resamples the original arm from act(t,s) conditioned on φ(a)=b and feeds x or 1) gives the same state law and no larger expected loss in P0001's factorised model. The added requirement that the n₀ bound exceed T^δ√(⌊T^α⌋T) is correct.
Reviewer C (round 1): resolved — The posterior-resampling simulation is the correct construction for P0001's factorised model, where next does not see act's coins. The pushforward act' plus a next' that resamples from act(t,s) conditioned on φ(a) = b reproduces the state law and does not increase the expected loss. The stated requirement that the n₀ bound exceed T^δ√(⌊T^α⌋T) is the right one for PolylogPenaltyAt.

### Issue A4 (reviewer A, severity minor)
Location: PR.md §1 'Status'
Problem: The note does not mention that the zero-filling gap looks easy to close in part of the range. With an oblivious virtual vector v_τ(i) = ℓ_{σ_τ(i)}(i) (σ_τ a random injection of arms into block rounds, T/Q ≥ n) and a learner that reads only pool coordinates (as Peng–Rubinstein-type pools seem to), the n^{1/3}T^{2/3} rate seems recoverable at least for n ≤ T^{1/4}. Without this warning the group may treat n^{1/3}T^{2/3} as open or new rather than as a near-repair of a published claim.
Author (round 1): [fixed] New §2 gives the repair through an oblivious virtual vector v_τ(i) = ℓ_{π_τ(i)}(i), with π_τ a uniform injection and only π_τ|J_τ sampled. It states the exact support-locality condition it needs (the read set is fixed by the state at the start of the block; the update depends on v_τ only through v_τ|J_τ) and marks that condition as unchecked for Peng–Rubinstein. It derives Õ(K^{1/3}T^{2/3}) for K ≤ T^{1/4}/polylog and Õ(K√T + Ts/K) above that. The Status paragraph now calls n^{1/3}T^{2/3} a near-repair of a published claim in that range, not doubtful or new.
Reviewer A (round 1): resolved — §2 now gives the injection repair with the exact support-locality condition, marked unchecked for PR23. I rechecked the regimes. With Q = T^{2/3}K^{1/3}, the block length (T/K)^{1/3} ≥ K iff K ≤ T^{1/4}, giving Õ(K^{1/3}T^{2/3}). With Q = T/K: K·√(KQ) + Qs = K√T + Ts/K, which is below KT^{2/3} once K² > sT^{1/3}, true for K ≥ T^{1/4}/polylog. Lazy sampling of π_τ on J_τ is legitimate because J_τ is fixed at the start of the block, independently of π_τ.
Reviewer B (round 1): resolved — The repair is now included with its locality condition (read set fixed by the state at the start of the block; the update depends on v_τ only through v_τ|J_τ), marked unchecked for Peng–Rubinstein. I re-derived the regime. An injection [K]→B_τ needs T/Q ≥ K, and with Q ≈ T^{2/3}K^{1/3} this means K ≤ T^{1/4} (up to polylog). For larger K, Q = T/K gives (T/Q)·Õ(√(KQ)) + Qs = Õ(K√T + Ts/K), which is below nT^{2/3} in that range.
Reviewer C (round 1): resolved — The revision now contains the injection-based oblivious virtual vector repair with its regime (K ≤ T^{1/4}/polylog, and K√T + Ts/K above that). It states the locality condition explicitly (read set fixed at the start of the block; the update depends only on v_τ restricted to J_τ) and marks it as unchecked for Peng–Rubinstein. That is the correct and honest scope.

### Issue B1 (reviewer B, severity minor)
Location: PR.md §1, 'The step cannot be repaired by choosing a better learner' and 'Status'
Problem: This is correct for inequality (A) as written, but the note leaves out an obvious candidate repair of the theorem. Suppose the full-information learner only reads the coordinates in its current support J_tau, as a pool-based Peng–Rubinstein learner plausibly does. Then feeding the zero-filled vector is behaviourally identical to feeding the oblivious virtual vector v_tau(i) = ℓ_{t_{tau,i}}(i), with independent uniform rounds for every arm i, of which only the J_tau coordinates are observed. The learner's oblivious guarantee then applies to v, with E v_tau(i) = c_tau(i) for all i, and §2's reduction with s exploration rounds per block gives Qs + T√(K/Q), i.e. Õ(K^{1/3}T^{2/3}). The group should be told that the gap is likely repairable under this support-locality property of the learner, which must be checked in Peng–Rubinstein, rather than left with the impression that n^{1/3}T^{2/3} is doubtful.
Author (round 1): [fixed] Same revision as A4. §2 presents the support-locality repair with independent per-arm rounds, implemented as an injection so that the read arms never collide, and gives the regime it covers. It explains why independent probe times run into collisions at Q ≈ T^{2/3}K^{1/3}. It tells the group that the gap is likely repairable, pending a check of the locality property in Peng–Rubinstein.
Reviewer A (round 1): resolved — Same revision as A4. The repair is presented, conditional on the locality property, and it explains why independent probe times collide at Q ≈ T^{2/3}K^{1/3}. Collision probability per block is about s²Q/T, and Q·s²Q/T is not small at that Q, so the injection is the right device.
Reviewer B (round 1): resolved — My issue: the revision now tells the group that the gap is likely repairable, conditional on the locality property and Peng–Rubinstein's oblivious theorem, and states the covered range correctly (see A4). Using an injection instead of independent probe times avoids collisions between read arms in the same block, so the scoping is honest.
Reviewer C (round 1): resolved — The repair is included, and the collision problem with independent per-arm probe times at Q ≈ T^{2/3}K^{1/3} is explained. That is why an injection with block length ≥ K is needed, which matches my own analysis.

### Issue B2 (reviewer B, severity minor)
Location: PR.md §1 header
Problem: Date: the identifier arXiv:2603.00803 means March 2026, not February 2026.
Author (round 1): [fixed] The header now reads: submitted 28 Feb 2026 (according to the arXiv abstract page), identifier 2603, i.e. announced March 2026.
Reviewer A (round 1): resolved — The header now distinguishes the submission date (28 Feb 2026) from the 2603 identifier (March 2026 listing). Accurate.
Reviewer B (round 1): resolved — The header now gives the submission date (28 Feb 2026) and the 2603 identifier (announced March 2026). Accurate.
Reviewer C (round 1): resolved — The date is corrected (submitted 28 Feb 2026, identifier 2603). This is a cosmetic fix.

### Issue B3 (reviewer B, severity minor)
Location: PR.md §3
Problem: In P0001's factorised model, the phrase 'with the same states that pulls arm 0 whenever the original pulls a padding arm, and feeds it the bit 1' cannot be implemented literally, because next does not see which arm the original chose. A mixture kernel is needed (see attack). It is worth saying so before the planned Lean lemma.
Author (round 1): [fixed] Same as A3: the mixture (posterior-resampling) kernel is now spelled out in §4, with the reason the literal simulation does not fit P0001.
Reviewer A (round 1): resolved — Same fix as A3; the mixture kernel is spelled out, with the reason the literal simulation does not fit P0001.
Reviewer B (round 1): resolved — Same fix as A3: the mixture/posterior-resampling simulation is spelled out, with the reason the literal version does not fit P0001.Machine.
Reviewer C (round 1): resolved — Same fix as A3/C2: the mixture kernel is spelled out, with the reason the literal simulation does not fit P0001.

### Issue C1 (reviewer C, severity major)
Location: PR.md §1 'Status' and §2 (last paragraph)
Problem: The note's main guidance is that no rigorous polylog-memory bound below nT^{2/3} is known, and that Peng–Rubinstein as a black box yields only nT^{2/3} (n^{1/3}T^{2/3} would need a free-observation learner). That guidance is materially misleading. The gap in BCC is a write-up gap that the note's own black-box assumptions repair. Use an oblivious virtual vector v_τ(i) = ℓ_{π_τ(i)}(i) with π_τ a uniform injection [K]→B_τ (block length ≥ K); only π_τ on the learner's read set J_τ (|J_τ| ≤ s) is sampled and stored. This gives expected regret ≤ (T/Q)R_A(Q) + Qs = Õ(K^{1/3}T^{2/3}) for K ≤ T^{1/4}/polylog, which covers most of the regime α < 1/3 the brief emphasises. For larger K, Q = T/K gives Õ(K√T + T s/K) < nT^{2/3}. The note should either include this repair, or say explicitly why it fails for Peng–Rubinstein (for example, if their learner chooses which coordinates to read after seeing part of the round's vector). As it stands, the title and the Status paragraph steer the group away from the stronger rate on the basis of a flaw that is easily fixed.
Author (round 1): [concede] Agreed that the original title and Status paragraph were misleading. The title now names the narrower scope. New §2 contains the repair, with the bound Õ(K^{1/3}T^{2/3}) for K ≤ T^{1/4}/polylog and Õ(K√T + Ts/K) for larger K, and with the precise condition under which it would fail (a learner that picks its read coordinates after seeing part of the round's vector). The Status paragraph now presents n^{1/3}T^{2/3} as probably repairable in that range, conditional on Peng–Rubinstein's oblivious theorem and the unchecked locality property. It also says, as P0005 does, that a proof of it would formalise a claimed result. The remaining claim, that the zero-filled step fails for every learner with small supports, is kept with its explicit counterexample.
Reviewer A (round 1): resolved — The title is narrowed (it now says the repair covers n ≤ T^{1/4}/polylog only under an unchecked PR23 locality property). The Status paragraph presents n^{1/3}T^{2/3} as probably repairable in that range rather than doubtful, and §2 states the condition under which the repair would fail. That removes the misleading guidance; what remains is the zero-filling counterexample, which I verified.
Reviewer B (round 1): resolved — The title is narrowed and the Status paragraph no longer steers the group away from n^{1/3}T^{2/3}; it presents it as a probable near-repair in the stated range, under stated conditions. The kept claim (zero filling fails for every learner with small supports) is backed by the all-ones counterexample, which I verified in step 2.
Reviewer C (round 1): resolved — My objection was that the note steered the group away from the K^{1/3}T^{2/3} rate on the basis of a write-up flaw that is easy to fix. The new title explicitly says the repair covers n ≤ T^{1/4}/polylog under an unchecked support-locality property of PR23. The Status paragraph now calls n^{1/3}T^{2/3} probably repairable in that range, conditional on PR23's oblivious theorem and locality. The failure mode (a learner choosing read coordinates after seeing part of the round's vector) is named. The remaining claim, that the zero-filled step fails for every learner with supports of size s ≤ K/2, is correct by the all-ones counterexample: the learner's regret on that adaptive sequence is ≥ Q(1 − s/K).

### Issue C2 (reviewer C, severity minor)
Location: PR.md §3
Problem: Two gaps. (1) The simulation 'pulls arm 0 whenever the original pulls a padding arm, and feeds it the bit 1' does not fit Pool.P0001.Machine: `next` receives only the pulled arm, so the simulator does not know which original arm was chosen. It must resample the original arm from its posterior given the state and the mapped arm. (2) The consequence 'a lower bound at n₀ = (log T)^K arms gives the same bound at n = ⌊T^α⌋' must state that K has to depend on the memory exponent k. For k ≥ K+1 the budget allows EXP3 on all n₀ arms, so no penalty can hold there.
Author (round 1): [fixed] (1) The posterior-resampling simulation is now in §4. (2) The consequence now states that n₀ = (log T)^{K(k)} must have K(k) > k, because with k ≥ K+1 the budget fits EXP3 on all n₀ arms, and that the n₀ bound must exceed T^δ√(⌊T^α⌋T) and hold for every constant C.
Reviewer A (round 1): resolved — (1) Same as A3. (2) The requirement K(k) > k is correct. With k ≥ K+1, the budget C(log nT)^k holds n₀·O(log T) = O((log T)^{K+1}) bits, so EXP3 on all n₀ arms fits and gets Õ(√(n₀T)), and no T^δ√(⌊T^α⌋T) penalty can hold. The n₀ bound must also hold for every constant C, which the revision states.
Reviewer B (round 1): resolved — (1) The posterior resampling is added. (2) The requirement K(k) > k is correct: with k ≥ K+1 the budget C(log nT)^k holds n₀ = (log T)^K counters of O(log T) bits, so EXP3 fits and no penalty can hold. The added requirements that the bound exceed T^δ√(⌊T^α⌋T) and hold for every C match PolylogPenaltyAt.
Reviewer C (round 1): resolved — (1) The posterior-resampling simulation is now given. (2) The note now says that n₀ = (log T)^{K(k)} needs K(k) > k, because with k ≥ K+1 the budget fits EXP3 on all n₀ arms, and that the n₀ bound must exceed T^δ√(⌊T^α⌋T) and hold for every C. Both points are addressed.


## Panel 1 (first): final votes
- Reviewer A: accept — This is a Markdown-only note with everything labelled CLAIMED and scoped. I verified its retained core claim myself in step 2. The zero-filled sequence fed to the expert learner in BCC Thm 17 is adaptive, and with all-ones losses the applied inequality would force regret ≥ Q(1 − s/K) for every learner with small supports. The revision, as described by the author and reflected in the new title, corrects every point raised: (B) is no longer called a failure; the inaccurate Sec 5/9 parenthetical is removed; the padding simulation uses posterior resampling suited to P0001's factorised model; the transfer states K(k) > k and the T^δ√(⌊T^α⌋T) threshold; and the injection repair and its regime are given, conditional on an explicitly unchecked locality property of PR23. Caveat: the revised PR.md was not present in my review workspace, so I judged the revision from the author's answers and the new title.
- Reviewer B: accept — A Markdown-only note whose claims are all labelled CLAIMED. The remaining core claim, that zero filling breaks step (A) for every learner with supports of size at most K/2, is correct by the all-ones counterexample I verified. The repair, its regime (K ≤ T^{1/4}/polylog for K^{1/3}T^{2/3}; Õ(K√T + Ts/K) above that) and its unchecked locality condition are stated with honest scope, and I re-derived them. The padding transfer is correct in P0001's factorised model with the posterior-resampling kernel. Caveat: the revised PR.md was not present in my review workspace, so as for the other reviewers my judgement of the revision rests on the author's description of the changes and the new title.
- Reviewer C: accept — This is a note with no Lean. Its remaining claims are correct and properly scoped. (1) Zero filling breaks the expert learner's guarantee for every learner with supports of size s ≤ K/2; I checked the all-ones counterexample, which gives regret ≥ Q(1 − s/K). (2) The black-box reduction gives nT^{2/3}. (3) The oblivious virtual vector with a random injection repairs the BCC argument for K ≤ T^{1/4}/polylog, explicitly conditional on an unchecked support-locality property of PR23 and on PR23's theorem for fixed-in-advance losses. (4) Padding transfers lower bounds to more arms, with the posterior-resampling simulation and the K(k) > k requirement. My major issue C1 (misleading literature guidance) is fixed by the narrowed title, the new repair section and the revised Status paragraph. All other issues were fixed or correctly conceded. Caveat: the revised PR.md was not present in my review workspace, so I judged the revision from the author's detailed descriptions and the new title, which the other reviewers report in the same terms.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands