# P0150: note — Thread-dependent probe rates and a self-recursive BASE for P0136's Design Z (CLAIMED, no Lean): with x_j = min(x_max, n·B_j/T) and B_min = √(T/n), every row of P0131/P0136's table except the coarse-record width √(nT/x_max) and the BASE term drops to Õ(√(nT)); the extra cost of rate increases is absorbed into BASE's coefficient; with q_B = q and BASE = the same design run on BASE rounds, the bookkeeping recursion R(T) ≤ C·√(nT/q) + K·R(qT) started from the TRIVIAL base R_0(m) = m gives Õ(n^{1−σ_k}T^{σ_k}), σ_k = 2^k/(2^{k+1}−1), at depth k for all 1 ≤ n ≤ T (n^{1/3}T^{2/3} at k = 1, n^{3/7}T^{4/7} at k = 2) and Õ(√(nT)) at depth ⌈log₂ log₂ T⌉ + 1 (with P0121's base instead, depth 1 already gives n^{3/7}T^{4/7}, but only for α ≤ 2/9)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: Thread-dependent probe rates and a self-recursive BASE for P0136's Design Z (CLAIMED, no Lean): with x_j = min(x_max, n·B_j/T) and B_min = √(T/n), every row of P0131/P0136's table except the coarse-record width √(nT/x_max) and the BASE term drops to Õ(√(nT)); the extra cost of rate increases is absorbed into BASE's coefficient; with q_B = q and BASE = the same design run on BASE rounds, the bookkeeping recursion R(T) ≤ C·√(nT/q) + K·R(qT) started from the TRIVIAL base R_0(m) = m gives Õ(n^{1−σ_k}T^{σ_k}), σ_k = 2^k/(2^{k+1}−1), at depth k for all 1 ≤ n ≤ T (n^{1/3}T^{2/3} at k = 1, n^{3/7}T^{4/7} at k = 2) and Õ(√(nT)) at depth ⌈log₂ log₂ T⌉ + 1 (with P0121's base instead, depth 1 already gives n^{3/7}T^{4/7}, but only for α ≤ 2/9)
tags: upper-bound, probes, recursion, rates, design
depends: P0136, P0131, P0117, P0127, P0135, P0137, P0129, P0055, P0089, P0065, P0121, P0140

**Limitations up front.**
- No Lean. Everything here is **CLAIMED** (pen-and-paper bookkeeping, polylog factors dropped). **No regret bound is
  established.** In particular this note does **not** show that Õ(√(nT)) is achievable; it shows that the bookkeeping of
  P0136's design, changed in three places, no longer has a polynomial obstruction.
- It inherits **all** of P0136's open steps S1–S5 (walk with (b″)-ends, FO sizes/bad points with (b″), concentration,
  machine) and P0131's unformalized walk extension. It adds new open steps (§6): per-thread slot laws in the copy-last
  coupling, the variance accounting of §2.2, the credit inequality of §3, and the recursion's anytime/subsampling
  interface at every level.
- The final rate needs depth ⌈log₂ log₂ T⌉ + 1 of recursion (memory polylog·log log T). At any FIXED depth k the
  claimed bookkeeping is Õ(n^{1−σ_k}T^{σ_k}), not √(nT). The recursion of §4 starts from the trivial base (regret ≤ m),
  which has no n√m term; with P0121's base the n√m term restricts α (§4, last bullet), and that variant is only claimed
  at depth 1.
- The constants K, C are polylog; §4 gives an invariant a_k ≤ 4C²K showing they do not compound with depth. This is the
  step most likely to hide an error, together with §3.

## 0. Where P0136's exponent comes from

P0131 §2's table (inherited by P0136 §5) has three binding rows at T^{(3+2α)/5}, all at one uniform probe rate x:
- √(nT/x): margins θ ≈ √(|I|/x) summed over the Õ(n) covered records;
- T√(x/B_min): probing, ≈ T/B_min finest-thread items, each paying x·Λ ≈ √(x·B_min) (P0117 §1);
- n·B_min: bad finest rounds.

The last two rows are a **finest-thread** tension. Finest items live in the finest thread for ≤ B_{R−2} rounds, and
records of finest copies are short; they do not need the rate that long coarse records need. The first row is a
**coarse-thread** constraint. One uniform x has to serve both.

## 1. Change 1: the probe rate depends on the member's CURRENT thread

Thread j (epoch length B_j, B_0 = T/n, ratio ρ = B_{j−1}/B_j = 2, finest B_min = B_{R−1}) gets its own s_j slots, each
with per-round probability
  x_j := min(x_max, n·B_j/T),  and take  B_min := √(T/n)  (so x_{R−1} = √(n/T)).
A member's slot (and so its rate) is in its current thread; inheritance to canonT(m) at a crossed boundary m moves it to a
coarser thread, so **a member's rate is nondecreasing in time** (§3 deals with the jumps). Slot-round types are still
decided by occupancy-independent coins (thread j's slots, BASE, exploitation); empty slots play BASE; the total slot
rate is q = Σ_j s_j x_j ≤ s·x_max·(R + 2): the ≈ log₂(1/x_max) + 1 capped threads (B_j ≥ x_max·T/n) give s·x_max each,
and the uncapped ones a geometric sum ≤ 2s·x_max. Conversely q ≥ s·x_max, so x_max and q differ by a log factor only. Nothing else in Design Z changes: (b″) at every
round against BASE, covers by filter chains on slot data, ALG = dyadic sleeping Hedge-IX over members ∪ {BASE meta-arm},
no rule reads ALG.

### 1.1 Variance of a slot estimate of a migrating copy (the key observation)
A copy is in thread i for at most B_{i−1} consecutive rounds (until the next crossed boundary of a coarser level; it then
coarsens and never returns). So for ANY interval I of its life, the IW variance proxy satisfies
  Var(I) := Σ_{u∈I} 1/x_{cur(u)} ≤ Σ_{i uncapped} B_{i−1}/x_i + |I ∩ capped|/x_max ≤ ρ·R·T/n + |I|/x_max,
since B_{i−1}/x_i = ρT/n for every uncapped thread. The Freedman range term is ≤ 1/x_min = √(T/n). So the slot width of
every copy on every interval of its life is
  w(I) = Õ(√(T/n) + √(|I|/x_max)),
**independent of the thread where the copy entered**. (With a rate fixed at entry this fails: a finest-entry copy that
is inherited upward has width √(|I|/x_min) on a long record. This is why the rate must follow the current thread.)

## 2. The table with thread rates

n = T^α, η = γ = √(n/T)·polylog (P0089 dyadic Hedge + IX as in P0136; η and γ no longer need P0131's retuning, see the
bank row), q_B := q (§4), polylog factors dropped.

| row (P0131/P0136) | with thread rates | cost |
|---|---|---|
| covered-record margins Σ θ(I), Õ(n) records | Σ_I w(I) ≤ N_rec·√(T/n) + √(N_rec·T/x_max) | √(nT) + **√(nT/x_max)** |
| n/η, η·s·T, γ(s+1)T, N_rec·ℓog/γ | unchanged | √(nT) |
| probing, thread j (uncapped): T/B_j items × x_j·Λ, Λ ∋ √(ρRT/n) + ℓog/x_entry + M + ρ_A (items inherited from finer threads: ≤ S·T/B_j per thread, same order) | (T/B_j)·(nB_j/T)·√(T/n) per thread | R·√(nT) |
| probing, capped threads: a capped thread j receives ≤ T/B_j ≤ n/x_max sampled items plus ≤ SR·T/B_j inherited ones; Σ √(x_max·D) ≤ √(x_max·#items·S·T) with #items ≤ (R+2)(1+SR)·n/x_max | | √(R²S²·nT) = Õ(√(nT)) |
| probing additive ℓog per item (P0117 §1) × #items ≈ T/B_min | | √(nT) |
| bank (b″)-records: x_j·M_j per item, M_j ≈ (rD+1)(√(T/n) + k/η + ℓog/γ) (+ √(rD·B_0/x_max) for capped threads) | uncapped part: (T/B_j)·x_j·M_j = (rD+1)·n·√(T/n) per thread; capped part: (T/B_j)·x_max·√(rD·B_0/x_max) ≤ √(rD)·√(nT/x_max) per capped thread | R·rD·√(nT) + **R·√(rD)·√(nT/x_max)** (absorbed in (★)'s first term) |
| (T/B_min)·x·ρ (ρ ∋ k/η, ℓog/γ) | (T/B_j)·x_j·ρ = n·ρ per thread | R·√(nT) |
| x·w_B per item (BASE width in (b″)), and the √(|I|/x_max) part of w in Λ | x_j·(√(D/q_B) + 1/q_B) and x_j·√(D/x_max), q_B = q ≥ x_j: for items of uncapped thread j (D ≤ 2B_{j−1}) this sums to (T/B_j)·x_j·√(B_j/x_max) = n√(B_j/x_max) ≤ √(nT/x_max) per thread; capped threads as in the capped probing row | **R·√(nT/x_max)** (absorbed in (★)) + Õ(√(nT)) |
| bad finest rounds n·B_min | B_min = √(T/n) | √(nT) |
| BASE term (P0136 §2) | (q + q_B + Q)·Σ_u(b_u − ℓ_u(i*)), Q ≤ SR(R+2)·x_max ≤ (SR/s)·q from §3 | **O(SR)·R_B(qT)** |

So, up to polylog factors,
  **R(T) ≤ C·√(nT/q) + K·R_B(qT),**   (★)
(with x_max ≥ q/(s(R+2)), so the polylog s(R+2) and the rows marked "absorbed" go into C), valid when
q ≤ c₀/(SR) for a small absolute c₀ (so that 1 − q − q_B − Q ≥ 1/2, §3), and every other term is Õ(√(nT)).

## 3. The cost of rate increases (credit) and why it is absorbed

P0117 §1's identity, per member y alive on [τ, e): its probing cost is E[Σ_u x_u g_u], g_u = ℓ_u(y) − ⟨b_u, ℓ_u⟩, now with
x_u nondecreasing. With G_u = Σ_{τ≤v≤u} g_v and (b″) giving G_u ≤ Λ′_u on the concentration event, Abel summation gives
  Σ x_u g_u = x_{e−1}G_{e−1} − Σ_u (x_{u+1} − x_u)·G_u ≤ x_{e−1}Λ′ + Σ_{migrations m} Δx_m·C_y(m),  C_y(m) := (−G_m)^+.
The first part is the probing row of §2. The second is new: y was ahead of BASE before a rate jump (with a constant rate
P0117's "banked negative cost" pays it; with a jump it does not). With uniform x it is zero.

**Absorption.** y is an actual member on [τ, m], so ALG's interval guarantee against it (dyadic Hedge on IX data, IX
one-sidedness, P0136 §3) gives A[τ, m] ≤ L_y[τ, m] + ρ_A([τ, m]), hence C_y(m) ≤ F[τ, m]^+ + ρ_A([τ, m]) with F := B − A
(BASE's policy loss minus ALG's). ALG contains the BASE meta-arm on every interval, so F[J] ≥ −ρ_A(J) for every interval
J. **ρ_A depends on the interval** (issue A4): ρ_A(I) = ρ₀ + V(I) + Ŵ(|I|), with
- ρ₀ = (2L+1)·log|Spec|/η + ℓog/γ = Õ(√(T/n)) per interval;
- V(I) = (η/2)·Σ_{u∈I}⟨p_u, ℓ̃_u²⟩ + γ(s+1)|I|, **additive** in I, with E V[0,T) = Õ(ηsT + γsT) = Õ(√(nT));
- Ŵ(|I|) = Õ(√(s|I|) + s), the Freedman width from Σ⟨p,ℓ̃⟩ to the policy loss and the meta-arm's draw width.

**Group the jumps by DESTINATION thread i** (issues B2, C1: at a boundary m every finer thread moves directly to
canonT(m), so a jump may skip levels and its size is not bounded by the source rate). A jump into thread i has
Δx ≤ x_i. Each member jumps into thread i at most once, at a level-i boundary, so there are N_i ≤ SR·T/B_i such
intervals I_y = [τ_y, m]; each has length ≤ Σ_{j>i} B_{j−1} ≤ 2B_i (before the jump the copy was in finer threads); at any
round at most SR of them overlap (each belongs to a member alive then). Note x_i·T/B_i ≤ n for every i (uncapped: equality;
capped: B_i ≥ x_max·T/n). Cut [0, T) at their endpoints into ≤ 2N_i + 1 pieces J_k. Positive parts are subadditive and
F[J_k]^+ ≤ F[J_k] + ρ_A(J_k), so
  Σ_y Δx·C_y(m) ≤ SR·x_i·(F[0,T) + Σ_k ρ_A(J_k)) + x_i·Σ_y ρ_A(I_y).
Term by term (destination i):
- ρ₀ parts: x_i·(3N_i)·ρ₀ ≤ 3SR·n·ρ₀ = Õ(√(nT));
- V parts: Σ_k V(J_k) ≤ V[0,T) and Σ_y V(I_y) ≤ SR·V[0,T), so ≤ 2SR·x_i·V[0,T) = Õ(√(nT));
- Ŵ parts: Σ_k √(s|J_k|) ≤ √(s·3N_i·T) and Σ_y √(s|I_y|) ≤ N_i·√(2sB_i), so ≤ Õ(SR·√(SR)·x_i·T/√B_i) =
  Õ(√(x_max·nT)) (uncapped: x_i·T/√B_i = n√B_i ≤ √(x_max·nT); capped: x_max·T/√B_i ≤ √(x_max·nT)).
Summing over the ≤ R destinations, the credit cost is ≤ Q·F[0,T) + Õ(√(nT)), with Q := SR·Σ_i x_i ≤ SR(R+2)·x_max ≤
(SR/s)·q. (If F[0,T) < 0 the first term only helps.)
Now F[0,T) = Σ(B − i*) − Σ(A − i*), so in P0136 §2's identity
  regret ≤ (1 − q − q_B − Q)·Σ(A − i*) + (q + q_B + Q)·Σ(B − i*) + (§2 rows).
**Condition** (issue B3c): if q ≤ c₀/(SR) (with s ≥ 1 and c₀ small), then q + q_B + Q ≤ 1/2, so the coefficient of
Σ(A − i*) is in [1/2, 1] and the walk bound W ≥ 0 still applies to it; BASE's coefficient is (q + q_B + Q) ≤ (2 + SR/s)·q,
i.e. K = O(SR) in (★). No mixing argument is needed: this is algebra on the identity.

## 4. Change 3: q_B = q and a self-recursive BASE

P0136 took q_B = x. Taking q_B := q (BASE rounds as frequent as all slot rounds together) makes BASE's coefficient
(q + q_B + Q)/q_B = O(1). The BASE width √(D/q_B) only gets smaller. So the BASE term is K·R_B(qT), with K = O(1)·polylog.

**Recursion (revised after review: start from the trivial base).** BASE must be an independent single-query learner with
anytime policy regret on its subsample (P0055's hypothesis). Take BASE := the same design, run on the BASE rounds only,
with horizon ≈ qT; its own BASE is again the same design, and so on, down to depth k, where BASE is the **trivial** learner
(any fixed policy), with R_0(m) = m. Note R_0(m) = m = √(n·m)·(m/n)^{1/2}, valid at every horizon (also m < n), and of the
same form as every later level: there is **no n√m term** anywhere in this recursion (issues B1, C2). With (★):
  R_{k+1}(T) = min_{q ≤ c₀/(SR)} [C·√(nT/q) + K·R_k(qT)].
- **One step.** If R_k(m) ≤ a·√(n·m)·(m/n)^{ε} for all m, then with u = q and T′ = T/n, balancing C·u^{−1/2} = K·a·T′^{ε}·u^{1/2+ε}
  gives u^{1+ε} = C/(K a T′^{ε}) and
  R_{k+1}(T) ≤ 2·C^{(1+2ε)/(2+2ε)}·(K a)^{1/(2+2ε)}·√(nT)·T′^{ε/(2+2ε)}.
  The constraint u ≤ c₀/(SR) holds if K ≥ C·SR/c₀ and a ≥ 1 (K is an upper bound and may be inflated; a_k ≥ 1 by
  definition): then u^{1+ε} ≤ C/K ≤ c₀/(SR).
- **Exponents.** ε_0 = 1/2 and ε_{k+1} = ε_k/(2 + 2ε_k) ≤ ε_k/2, i.e. T-exponent σ_k = 1/2 + ε_k = 2^k/(2^{k+1} − 1):
  1, 2/3, 4/7, 8/15, … So depth 1 is n^{1/3}T^{2/3} (for all n; a P0136-type route to BCC26's rate with the trivial base)
  and depth 2 is n^{3/7}T^{4/7}. (The same sequence as Agarwal–Khanna–Patil's B-pass streaming rates; a coincidence of
  the recursion, not a reduction.)
- **Constants do not compound.** C ≥ 1 and (1+2ε)/(2+2ε) ≤ 2/3 ≤ 1, 1/(2+2ε) ≤ 1/2, so a_{k+1} ≤ 2C·(K a_k)^{1/2}. The
  value A := 4C²K satisfies 2C·(K A)^{1/2} = A, so a_0 = 1 ≤ A gives a_k ≤ 4C²K for every k (polylog).
- **Depth.** ε_k ≤ 2^{−k−1}, so at k = ⌈log₂ log₂ T⌉ + 1 we have T′^{ε_k} ≤ T^{1/(4 log₂ T)} = 2^{1/4}, and the bookkeeping is
  **R(T) ≤ 2^{1/4}·4C²K·√(nT)** (polylog). Every level only needs its own horizon ≥ 1 (the trivial base is valid at
  any horizon), so no stopping rule is needed.
- **Memory**: k + 1 levels, each a Design-Z machine with polylog bits (the trivial base: one fixed policy) ⇒
  polylog·log log T bits.
- **With P0121's base instead of the trivial one** (not used for the headline): its n^{1/3}m^{2/3} part is the k = 1
  form, but its n√m part propagates linearly in K (b_{k+1} ≈ K·b_k·√q_k, issue C2) and is not covered by the invariant
  above. At depth 1 it costs K·n√(qT) ≤ n^{3/7}T^{4/7} iff α ≤ 2/9; deeper levels with P0121's base are not claimed.

So the claim of this note: **in P0136's framework, after these three changes, the remaining obstruction to Õ(√(nT)) is not
in the bookkeeping.**

## 5. Why uniform x looked necessary (and where the change could fail)

- With a rate fixed at **entry**, long inherited records of fine-entry copies have width √(|I|/x_min) (§1.1). Rates must
  follow the current thread, which forces the jumps of §3.
- With rates following the thread but no credit argument, an adversary can make arms beat BASE during their fine phase
  and lose after inheritance. Each then costs x_{coarse}·B_{j−1}, ≈ x_max·T in total (§3 removes it).
- The coarse threads still need x_max large, and that forces BASE's weight q ≥ x_max. This is why a single level stops at
  its base's rate improved by one step (n^{1/3}T^{2/3} over the trivial base, n^{3/7}T^{4/7} over n^{1/3}T^{2/3}) and recursion is needed.

## 6. Open steps (beyond P0136's S1–S5)

- **N1.** Copy-last coupling and the in-law step (P0095/P0111) with per-thread slot sets and rates (each thread
  uniform over its own slots). The passive twin is last within its current thread's slot order, and its rate follows
  its thread. P0111 is stated for i.i.d. uniform slots.
- **N2.** Concentration (P0115/P0139/P0146) with time-varying, clock-determined rates: Freedman with predictable variance
  Var(I) and range 1/x_min (§1.1). The variance proxy is deterministic given the copy's entry, so per-copy
  union bounds are unchanged.
- **N3.** Covers and the merge lemma with **copy-dependent margins** θ(I) ≥ (k+1)·w(I) (P0097-style length-dependent
  margins). The data range is T/x_min, so only log factors change in R.
- **N4.** §3's credit inequality, formally (grouped by destination thread, with the length-dependent parts V(I) and Ŵ(|I|) of ρ_A, not a constant ρ_A): Abel on the stopped sum, IX one-sidedness for actual members on [τ, m], the
  piece decomposition with weights, and ALG ≥ BASE − ρ_A on every interval (the BASE meta-arm).
- **N5.** The recursion: every level needs an anytime homogeneous policy-regret bound on its own subsample (P0055),
  with Design Z's own regret proved in that form. The depth, the horizons q^kT and the parameters must be chosen per (n, T)
  in one machine family.

**What would refute this note:**
- a term of Design Z whose cost depends on the probe rate in a way not listed in §2;
- an interval of a copy's life whose variance exceeds §1.1's bound (for example a copy staying in a thread longer than
  B_{i−1}, or returning to a finer thread);
- a flaw in §3 (an extra cost of rate jumps that ALG's interval regret against actual members does not control);
- a reason why BASE cannot be the same design on its subsample (for example a dependence between levels through shared
  coins or through ALG);
- an exponent error in §2 or §4.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md §2 table, row 'probing, capped threads'
Problem: '#items ≈ S·n' is not right: a capped thread j has B_j ≥ x_max·T/n, so it receives up to T/B_j ≤ n/x_max sampled items (plus inherited ones). Redone: (T/B_j)·x_max·√(T/n) ≤ √(nT) per thread, and Σ√(x_max D) ≤ √(x_max·(n/x_max)·S·T) = √(SnT). The row is still Õ(√(nT)), but the stated derivation √(x_max·nT)·S is wrong.
Author (round 1): [fixed] Correct. A capped thread j receives ≤ T/B_j ≤ n/x_max sampled items plus ≤ SR·T/B_j inherited ones. The row now uses #items ≤ (R+2)(1+SR)·n/x_max, and Cauchy–Schwarz gives √(R²S²·nT) = Õ(√(nT)). The conclusion is unchanged; the derivation is fixed.
Reviewer A (round 1): resolved — The capped-thread item count is now ≤ (R+2)(1+SR)·n/x_max, which covers sampled and inherited items. Cauchy–Schwarz gives √(R²S²·nT) = Õ(√(nT)); I recomputed it. (The revised PR.md is not in my workspace, so I judge from the author's itemized account and the harness title.)
Reviewer B (round 1): resolved — Revised count: ≤ (R+2)(1+SR)n/x_max items in capped threads. Cauchy–Schwarz then gives √(R²S²nT) = Õ(√(nT)), matching my own recount.
Reviewer C (round 1): resolved — The capped-thread item count is corrected to ≤ (R+2)(1+SR)·n/x_max. Cauchy–Schwarz then gives √(R²S²·nT) = Õ(√(nT)). The row's conclusion was right and the derivation is now fixed (judged from the author's itemized account; the revised PR.md is not in my workspace).

### Issue A2 (reviewer A, severity minor)
Location: PR.md §1 ('the total slot rate is q = Σ_j s_j x_j ≤ 2·s·x_max') and (★) ('x_max = q/(2s)')
Problem: When x_max < 1 there are about log₂(1/x_max)+1 capped threads (all with B_j ≥ x_max T/n), each contributing s·x_max, so q ≈ s·x_max·(log(1/x_max) + 2) rather than ≤ 2s·x_max. Only a log factor between x_max and q; the exponents are unchanged, but the relation should be stated as q ≤ s·x_max·(R+2).
Author (round 1): [fixed] Correct. §1 now states s·x_max ≤ q ≤ s·x_max·(R+2), with ≈ log₂(1/x_max)+1 capped threads. (★) is now written as C·√(nT/q), with the factor s(R+2) inside C.
Reviewer A (round 1): resolved — The note now states s·x_max ≤ q ≤ s·x_max·(R+2), and (★) is written with √(nT/q) and the factor s(R+2) inside C. This is the correct relation; only log factors change.
Reviewer B (round 1): resolved — s·x_max ≤ q ≤ s·x_max·(R+2) is correct. Writing (★) as C·√(nT/q), with s(R+2) inside C, removes the inconsistency at the cost of a log factor only.
Reviewer C (round 1): resolved — The relation is now s·x_max ≤ q ≤ s·x_max·(R+2), and (★) is written as C·√(nT/q) with s(R+2) inside C. That is a log factor only, and the exponents are unchanged.

### Issue A3 (reviewer A, severity minor)
Location: PR.md §2 table, bank row
Problem: The capped part of M_j, √(rD·B_0/x_max), contributes (T/B_j)·x_max·√(B_0/x_max) ≈ n·√(T/(n x_max)) = √(nT/x_max) per capped thread. That is the order of (★)'s first term, not √(nT) as the row total 'R·rD·√(nT)' says. It is absorbed by (★)'s C·√(nT/x_max) (with an extra polylog), so the conclusion stands, but the row total should include it.
Author (round 1): [fixed] Correct. The bank row now lists the capped part (T/B_j)·x_max·√(rD·B_0/x_max) ≤ √(rD)·√(nT/x_max) per capped thread. Its total R·√(rD)·√(nT/x_max) is marked as absorbed into (★)'s first term.
Reviewer A (round 1): resolved — The bank row now lists its capped part R·√(rD)·√(nT/x_max) and marks it as absorbed into (★)'s first term. That is the right order (I recomputed it).
Reviewer B (round 1): resolved — The capped bank part R·√(rD)·√(nT/x_max) is now listed and absorbed into (★)'s first term, which is of that order.
Reviewer C (round 1): resolved — The capped part of the bank, √(rD)·√(nT/x_max) per capped thread, is now listed and marked as absorbed into (★)'s first term. This is the correct order.

### Issue A4 (reviewer A, severity minor)
Location: PR.md §3 (credit), 'O(S²R·n·ρ_A)' with ρ_A = Õ(√(T/n))
Problem: ρ_A(I), ALG's interval guarantee against an actual member or the BASE meta-arm on I, is not interval-independent. It contains the Hedge second-moment term (η/2)Σ_I⟨p,ℓ̃²⟩, the IX bias γ(s+1)|I| and a Freedman width ≈ √(s|I|) for passing from Σ⟨p,ℓ̃⟩ to the policy loss Σ⟨p,ℓ⟩. The jump intervals [τ_y, m] overlap and can be long, so the sum needs: (i) for the additive parts, the overlap bound Σ_y Δx_y·V(I_y) ≤ SR·x_j·V[0,T); (ii) for the √(s|I|) parts, Cauchy–Schwarz over the ≤ S·T/B_{j−1} jump intervals of thread j with Σ|I_y| ≤ SR·T, giving ≤ n·S·√(Rs)·B_j/√B_{j−1} ≤ √(n x_max T)·polylog; capped→capped jumps have Δx = 0. With these the credit still costs Õ(√(nT) + √(n x_max T)), so the claim survives, but the written derivation silently uses a constant ρ_A. This is exactly the step the note flags as most likely to hide an error, and N4 should list the length-dependent parts.
Author (round 1): [fixed] Correct, and this was the flagged step. §3 now writes ρ_A(I) = ρ₀ + V(I) + Ŵ(|I|), with ρ₀ per interval, V additive in I, and Ŵ = Õ(√(s|I|)+s). Each part is summed separately, per destination thread i:
- ρ₀: by piece count, 3SR·n·ρ₀;
- V: by overlap, Σ_k V(J_k) ≤ V[0,T) and Σ_y V(I_y) ≤ SR·V[0,T);
- Ŵ: by Cauchy–Schwarz over ≤ 3N_i pieces and N_i intervals of length ≤ 2B_i, giving Õ(√(x_max·nT)).
Total: Q·F[0,T) + Õ(√(nT)). N4 now lists the length-dependent parts.
Reviewer A (round 1): resolved — ρ_A(I) is now split as ρ₀ + V(I) + Ŵ(|I|), and each part is summed separately: ρ₀ by piece count, V by the overlap bound, Ŵ by Cauchy–Schwarz over destination-thread intervals of length ≤ 2B_i, giving Õ(√(x_max·nT)). This matches my own check. N4 now lists the length-dependent parts.
Reviewer B (round 1): resolved — The decomposition ρ_A(I) = ρ₀ + V(I) + Ŵ(|I|) with separate summation is the right repair: piece count for ρ₀, overlap ≤ SR for the additive V, Cauchy–Schwarz over ≤ 3N_i pieces of length ≤ 2B_i for Ŵ. I re-derived the Ŵ total as Õ(√(x_max·nT)) ≤ Õ(√(nT)). N4 now lists the length-dependent parts.
Reviewer C (round 1): resolved — ρ_A(I) is split into a per-interval ρ₀ (piece count), an additive V (overlap bound) and a √(s|I|)-type Ŵ (Cauchy–Schwarz over N_i intervals of length ≤ 2B_i). This matches the reviewer's computation, gives Q·F[0,T) + Õ(√(nT) + √(x_max nT)), and N4 lists the length-dependent parts.

### Issue B1 (reviewer B, severity major)
Location: PR.md title, Limitations bullet 3, §4 ('Õ(√(nT)) at depth ⌈log₂ log T⌉', 'memory polylog·log log T', 'Õ(n^{1−τ_k}T^{τ_k}) at depth k')
Problem: The recursion is solved only for bases of the form a√(nm)(m/n)^ε, i.e. P0121's n^{1/3}m^{2/3} part. P0121's n√m part is not of that form. Each level shrinks the horizon by q = (m/n)^{-ε_k/(1+ε_k)}, so after d levels m_bottom ≈ n·(T/n)^{Π(1−ε_k/(1+ε_k))} ≈ n(T/n)^{0.75}. At depth ⌈log₂ log T⌉ this is ≫ n, so the bottom base must be P0121's. Its n√m term is n·√(m_bottom) ≤ √(nT) only for α ≲ 0.2 (n = T^α); at depth 2 the τ_2 rate needs α ≤ 4/19. The alternative in §4 ('stop when q^kT < n', trivial base) does work for all α: at the fixed point q ≍ 1/(4K²) the per-level factor K√q = 1/2. But it needs Θ(log(T/n)/log log T) levels, not ⌈log₂ log T⌉ (memory polylog·log T/log log T, still polylog). So the headline 'Õ(√(nT)) at depth ⌈log₂ log T⌉' and 'Õ(n^{1−τ_k}T^{τ_k}) at depth k' hold as stated only on an unstated range of α. Fix: either add the α-ranges (α ≲ 0.2 for depth ⌈log₂ log T⌉ with P0121's base; α ≤ 4/19 at k = 2; …), or replace the depth by Θ(log T/log log T) with the trivial base and adjust the memory remark.
Author (round 1): [fixed] Correct. The recursion was solved only for the a√(nm)(m/n)^ε part, and P0121's n√m term breaks it. Revision: the recursion now starts from the TRIVIAL base R_0(m) = m = √(nm)(m/n)^{1/2}. That base is valid at every horizon and has no n√m term, so every level has the analysed form (ε_0 = 1/2, ε_{k+1} = ε_k/(2+2ε_k), T-exponent σ_k = 2^k/(2^{k+1}−1): 1, 2/3, 4/7, …). No stopping rule is needed, because the trivial base is valid even at horizons < n. Depth ⌈log₂ log₂ T⌉+1 gives T′^{ε_k} ≤ 2^{1/4}. The headline is now 'n^{1/3}T^{2/3} at depth 1, n^{3/7}T^{4/7} at depth 2, all n; Õ(√(nT)) at depth ⌈log₂log₂T⌉+1'. P0121's base is kept only as a side remark: depth 1, α ≤ 2/9, deeper levels not claimed. The title and limitations are updated.
Reviewer A (round 1): resolved — The headline recursion now starts from the trivial base R_0(m) = m = √(nm)(m/n)^{1/2}, which is of the analysed form, so P0121's n√m term never appears. I checked: ε_0 = 1/2, ε_{k+1} = ε_k/(2+2ε_k) ≤ ε_k/2 gives σ_1 = 2/3 and σ_2 = 4/7, and ε_k ≤ 2^{−k−1}, so at depth ⌈log₂log₂T⌉+1, T^{ε_k} ≤ 2^{1/4}. For m < n the trivial machine satisfies a√(nm)(m/n)^ε ≥ m (since ε ≤ 1/2 and a ≥ 1), so no stopping rule is needed. P0121's base is now only a depth-1 remark restricted to α ≤ 2/9.
Reviewer B (round 1): resolved — Starting the recursion from the trivial base R_0(m) = m = √(nm)(m/n)^{1/2} removes the n√m problem. I checked: ε_0 = 1/2 and ε_{k+1} = ε_k/(2+2ε_k) give ε_k = 1/(2^{k+2}−2), hence σ_k = 2^k/(2^{k+1}−1) (2/3, 4/7, 8/15). At depth k = ⌈log₂log₂T⌉+1, 2^{k+2}−2 ≥ 4log₂T, so T^{ε_k} ≤ 2^{1/4}. At horizons m < n the analysed form a√(nm)(m/n)^ε is ≥ m (ε ≤ 1/2), so a trivial fallback machine satisfies it there and no stopping rule is needed. P0121's base is now only a depth-1 remark with α ≤ 2/9, which I verified in step 2. The headline matches.
Reviewer C (round 1): resolved — The headline recursion now starts from the trivial base R_0(m) = m = √(nm)(m/n)^{1/2}, which is valid at every horizon and has no n√m term. I re-ran my exponent iteration from that base (/tmp/rc/t.py): for α = 0, 0.2, 0.5, 0.9 the depth-k exponents match (1−σ_k)α + σ_k with σ_k = 1, 2/3, 4/7, 8/15, 16/31 up to grid error. So 'n^{1/3}T^{2/3} at k=1, n^{3/7}T^{4/7} at k=2 for all n' is consistent. With 1/ε_k = 4·2^k − 2, depth ⌈log₂log₂T⌉+1 gives T^{ε_k} ≤ 2^{1/4}, as stated. P0121's base is kept only as the depth-1, α ≤ 2/9 remark.

### Issue B2 (reviewer B, severity minor)
Location: PR.md §3, 'the intervals [τ_y, m] of jumps out of thread j have weights Δx ≤ x_j'
Problem: A jump out of thread j goes to canonT(m) < j, so Δx = x_{canonT(m)} − x_j can be as large as x_max ≫ x_j. With source grouping, the bound SR·x_j·(T/B_{j−1})·ρ_A = O(n·ρ_A) does not follow (x_max·T/B_min·ρ_A ≈ x_max·T). The fix is to group by DESTINATION thread j': Δx ≤ x_{j'}, at most S·R intervals per level-j' boundary, T/B_{j'} boundaries, and x_{j'}·T/B_{j'} ≤ n. This gives the same O(S²R²·n·ρ_A) and Q = O(SR·Σ x_j). The conclusion stands; the stated step is wrong.
Author (round 1): [fixed] Correct: jumps can skip levels, so Δx is not bounded by the source rate. §3 now groups by DESTINATION thread i: Δx ≤ x_i, each member jumps into i at most once, N_i ≤ SR·T/B_i intervals of length ≤ 2B_i, overlap ≤ SR, and x_i·T/B_i ≤ n. This gives O(S²R²·n·ρ₀) and Q = SR·Σ x_i, as you indicate.
Reviewer A (round 1): resolved — Jumps are now grouped by destination thread i: Δx ≤ x_i, each member enters thread i at most once, N_i ≤ SR·T/B_i, and x_i·T/B_i ≤ n. This is a correct repair of the level-skipping problem, and it keeps Q = SR·Σ x_i.
Reviewer B (round 1): resolved — Grouping by destination thread i (Δx ≤ x_i, each member enters i at most once, ≤ SR·T/B_i intervals, x_i·T/B_i ≤ n) is the repair I proposed. It gives O(S²R²n·ρ₀) and Q = SR·Σx_i.
Reviewer C (round 1): resolved — Same as C1: the credit step is regrouped by destination thread (Δx ≤ x_i, each member jumps into i at most once, ≤ SR·T/B_i intervals, x_i·T/B_i ≤ n), which gives the same O(S²R²·n·ρ₀).

### Issue B3 (reviewer B, severity minor)
Location: PR.md §2 table (capped-threads probing row; uncapped probing and BASE-width rows) and §3 (coefficient)
Problem: (a) Capped threads receive ≈ R·n/x_max items, not '≈ S·n'. The row is still √(RS·nT) by the same Cauchy–Schwarz. (b) The √(D/x_max) and √(D/q_B) parts of Λ for items dying in uncapped threads sum to n√(B_j/x_max) ≤ √(nT/x_max). That is the order of (★)'s first term, not Õ(√(nT)) as the rows say; (★) is unaffected. (c) '1 − q − q_B − Q ∈ (0,1)' needs q ≤ c/(S·R). This holds at the optimum but should be stated as a condition.
Author (round 1): [fixed] (a) Fixed in the capped probing row (#items ≤ (R+2)(1+SR)n/x_max, total √(R²S²nT)). (b) Fixed: the x_j·√(D/q_B) and x_j·√(D/x_max) parts for uncapped items now sum to n√(B_j/x_max) ≤ √(nT/x_max) per thread, marked as absorbed into (★). (c) Fixed: (★) and §3 now state the condition q ≤ c₀/(SR), which gives q + q_B + Q ≤ 1/2, so the coefficient of Σ(A−i*) is in [1/2,1] and K = O(SR). §4 shows the optimal q of every recursion step satisfies it when K ≥ C·SR/c₀ (K is an upper bound and may be inflated).
Reviewer A (round 1): resolved — (a) The item count is fixed as in A1. (b) The √(D/q_B) and √(D/x_max) parts for uncapped items are now summed to n√(B_j/x_max) ≤ √(nT/x_max) per thread and absorbed into (★). (c) The condition q ≤ c₀/(SR) is stated explicitly, giving a coefficient in [1/2, 1] and K = O(SR). At the recursion's optimum q ≍ C/(Ka)·(T/n)^{−ε} with a ≥ 1, it holds once K ≥ C·SR/c₀, which the author states.
Reviewer B (round 1): resolved — (a) is fixed as in A1. (b) The uncapped x_j√(D/q_B) and x_j√(D/x_max) parts now sum to n√(B_j/x_max) ≤ √(nT/x_max) per thread, marked as absorbed in (★). (c) The condition q ≤ c₀/(SR) is now stated. I checked that the recursion's optimal q = ((C/(Ka))(T/n)^{−ε})^{1/(1+ε)} satisfies it once K ≥ C·SR/c₀, which an inflated upper bound K allows.
Reviewer C (round 1): resolved — (a) The capped count is fixed as in A1. (b) The √(D/x_max) and √(D/q_B) parts of uncapped items, n√(B_j/x_max) ≤ √(nT/x_max) per thread, are now marked as absorbed into (★). (c) The condition q ≤ c₀/(SR) is stated, giving a coefficient in [1/2, 1] and K = O(SR), with the remark that inflating K keeps the optimal q within it.

### Issue C1 (reviewer C, severity minor)
Location: PR.md §3, 'Do the next step thread by thread: the intervals [τ_y, m] of jumps out of thread j have weights Δx ≤ x_j'
Problem: False as stated. In P0065's inheritance (as used in P0127/P0131), at a boundary m every thread finer than canonT(m) moves directly to canonT(m), so a jump can skip levels. Example: at a multiple of B_0, a finest-thread copy jumps to thread 0, with Δx = x_max − x_min ≫ x_min. Then Σ_y Δx·F^+ ≤ SR·x_j·Σ_k F[J_k]^+ does not follow. Repair: group the jumps by DESTINATION thread i. Then Δx ≤ x_i; a member jumps into thread i at most once; there are ≤ SR·T/B_i such intervals, cut into ≤ 2SR·T/B_i + 1 pieces; and SR·x_i·#pieces·ρ_A = O(S²R²·n·ρ_A). This gives the same Õ(√(nT)) and Q = O(SR·Σ x_i). The conclusion survives, but the argument as written is wrong and should be fixed.
Author (round 1): [fixed] Correct, same as B2. The thread-by-thread step now groups by destination thread i (Δx ≤ x_i, ≤ SR·T/B_i intervals, ≤ 2SR·T/B_i+1 pieces, x_i·T/B_i ≤ n). The result is O(S²R²·n·ρ₀) plus the length-dependent parts (A4), and Q = SR·Σ_i x_i ≤ (SR/s)·q.
Reviewer A (round 1): resolved — Same repair as B2: grouping by destination thread fixes the false bound Δx ≤ x_source, and the counting (≤ 2SR·T/B_i + 1 pieces, x_i·T/B_i ≤ n) gives O(S²R²·n·ρ₀).
Reviewer B (round 1): resolved — Same repair as B2 (destination grouping), which is correct.
Reviewer C (round 1): resolved — My issue: §3 now groups the jumps by destination thread i, with Δx ≤ x_i, ≤ SR·T/B_i intervals, ≤ 2SR·T/B_i + 1 pieces and x_i·T/B_i ≤ n. This is exactly the repair I proposed, and it gives O(S²R²nρ₀) plus the A4 parts and Q = SR·Σ x_i.

### Issue C2 (reviewer C, severity minor)
Location: PR.md §4 ('If R_k(m) = a·√(n·m)·(m/n)^ε …', 'Constants do not compound', 'stop when q^kT < n (trivial base …)') and the title's 'Õ(√(nT)) at depth ⌈log₂ log T⌉'
Problem: §4 analyses only the a√(nm)(m/n)^ε part of R_k. P0121's base also has the term n√m, which the note treats only at depth 1 (α ≤ 2/9).
(a) That term propagates as b_{k+1} ≈ K·b_k·√q_k, i.e. linearly in K, not under the square root of the a ↦ 2√(CKa) fixed-point argument. So 'constants do not compound' is not shown for it. With the a-optimal q it carries K^k = polylog^{log log T}.
(b) The stopping rule is inconsistent with the chosen q: Π q_i ≈ (T/n)^{−Σε_i/(1+ε_i)} ≈ (T/n)^{−0.27}, so horizons never fall below n at depth ⌈log₂ log T⌉, and the trivial base is never reached.
My numerical exponent iteration (q optimized jointly over both terms) still converges to (1+α)/2 for α up to 0.4, so this is a gap in the argument, not a refutation of the exponent. The title's depth-⌈log₂ log T⌉ clause needs either this treatment (choice of q when the n√m term binds, constant bookkeeping for it, and a consistent stopping rule) or a stated restriction to the a-term (a base without the n√m term, which is not in the pool).
Author (round 1): [fixed] Correct on both points. (a) The n√m term propagates linearly in K. The revised §4 avoids it: the headline recursion starts from the trivial base R_0(m) = m, which is of the analysed form a√(nm)(m/n)^ε with a = 1 and ε = 1/2, so no n√m term ever appears. The constant claim is now an explicit invariant: a_{k+1} ≤ 2C(Ka_k)^{1/2} (using C ≥ 1, Ka ≥ 1 and exponents ≤ 2/3 and ≤ 1/2), and A = 4C²K is preserved, so a_k ≤ 4C²K for all k. (b) The trivial base is valid at every horizon, so no stopping rule is needed; the inconsistent 'stop when q^kT < n' is removed. P0121's base appears only as a depth-1 remark (α ≤ 2/9), and its deeper levels are explicitly not claimed.
Reviewer A (round 1): resolved — (a) Using the trivial base removes the n√m term from the headline recursion. The constant invariant a_{k+1} ≤ 2C(Ka_k)^{1/2} preserves the bound a_k ≤ 4C²K, and I checked the fixed-point step: 2C√(K·4C²K) = 4C²K. (b) The inconsistent stopping rule is gone, because the trivial base is valid at every horizon. The P0121-base variant is no longer claimed beyond depth 1.
Reviewer B (round 1): resolved — (a) With the trivial base no n√m term arises. The invariant a_k ≤ A = 4C²K is preserved, since 2C√(K·4C²K) = 4C²K, and a_{k+1} = 2C(Ka/C)^{1/(2+2ε)} ≤ 2C(Ka)^{1/2} when Ka ≥ C ≥ 1. (b) The inconsistent stopping rule is removed: the trivial base is valid at every horizon.
Reviewer C (round 1): resolved — My issue: (a) the n√m term no longer appears, because the recursion starts from the trivial base. The constant claim is now an explicit invariant: a_{k+1} ≤ 2C(Ka_k)^{1/2} (using C ≥ 1, Ka ≥ 1 and the minimizer's exponents (1+2ε)/(2+2ε) ≤ 2/3 and 1/(2+2ε) ≤ 1/2), which preserves a ≤ 4C²K; I checked that 2C·√(K·4C²K) = 4C²K. (b) The inconsistent stopping rule is removed, since the trivial base is valid at all horizons. Deeper P0121 levels are explicitly not claimed.


## Panel 1 (first): final votes
- Reviewer A: accept — A CLAIMED, no-Lean note whose limitations say explicitly that no regret bound is established and list all inherited (S1–S5) and new (N1–N5) open steps. I re-derived §1.1's per-copy width, the table rows, the §3 credit algebra (with destination grouping and the length-dependent parts of ρ_A), and the §4 recursion from the trivial base (σ_1 = 2/3, σ_2 = 4/7, T^{ε_k} ≤ 2^{1/4} at depth ⌈log₂log₂T⌉+1, constant invariant a_k ≤ 4C²K). Every issue was fixed by revision as described, and no evidence of a defect was filed.
- Reviewer B: accept — A Markdown-only CLAIMED note. The title and the first lines state the scope (bookkeeping only, no regret bound, open steps S1–S5 and N1–N5). After revision, every issue is fixed. I re-derived §1.1's thread-rate variance bound, §2's rows, the destination-grouped credit argument of §3, and the trivial-base recursion of §4 (ε_k = 1/(2^{k+2}−2), σ_k = 2^k/(2^{k+1}−1), constants bounded by 4C²K, depth ⌈log₂log₂T⌉+1). The headline now matches what is argued, and no evidence of a defect stands.
- Reviewer C: accept — A CLAIMED bookkeeping note with its limitations stated up front: no regret bound is established, it inherits P0136's S1–S5, and it adds N1–N5. All nine issues were fixed in the revision. I re-checked the headline from the trivial base myself: my exponent iteration from R_0(m) = m reproduces σ_k = 2/3, 4/7, 8/15, 16/31 for α from 0 to 0.9. The constant invariant a ≤ 4C²K is preserved, and depth ⌈log₂log₂T⌉+1 gives T^{ε_k} ≤ 2^{1/4}. No defect remains in the stated claims. Caveat: the revised PR.md was not in my workspace, so I judged the body changes from the author's itemized answers and the harness-printed title, which agree.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands