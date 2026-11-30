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
