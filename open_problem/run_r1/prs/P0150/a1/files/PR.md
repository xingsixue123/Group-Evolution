type: note
title: Thread-dependent probe rates and a self-recursive BASE for P0136's Design Z (CLAIMED, no Lean): with x_j = min(x_max, n·B_j/T) and B_min = √(T/n), every row of P0131/P0136's table except the coarse-record width √(nT/x_max) and the BASE term drops to Õ(√(nT)); the extra cost of rate increases is absorbed into BASE's coefficient; with q_B = q and BASE = the same design run on BASE rounds, the bookkeeping recursion R(T) ≤ C·√(nT/q) + K·R(qT) gives Õ(n^{1−τ_k}T^{τ_k}), τ_k = 2^{k+1}/(2^{k+2}−1), at depth k (n^{3/7}T^{4/7} at k = 1 with P0121's base, α ≤ 2/9) and Õ(√(nT)) at depth ⌈log₂ log T⌉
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
- The final rate needs depth ⌈log₂ log T⌉ of recursion (memory polylog·log log T). At any FIXED depth k the claimed
  bookkeeping is Õ(n^{1−τ_k}T^{τ_k}), not √(nT).
- The constants K, C are polylog; §4 explains why they do not compound with depth. This is the step most likely to hide
  an error, together with §3.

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
rate is q = Σ_j s_j x_j ≤ 2·s·x_max (geometric in j for uncapped threads). Nothing else in Design Z changes: (b″) at every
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
| probing, capped threads: Σ √(x_max·D) ≤ √(x_max·#items·S·T), #items ≈ S·n | | √(x_max·nT)·S ≤ √(nT) |
| probing additive ℓog per item (P0117 §1) × #items ≈ T/B_min | | √(nT) |
| bank (b″)-records: x_j·M_j per item, M_j ≈ (rD+1)(√(T/n) + k/η + ℓog/γ) (+ √(rD·B_0/x_max) capped) | (T/B_j)·x_j·M_j = (rD+1)·n·√(T/n) per thread | R·rD·√(nT) |
| (T/B_min)·x·ρ (ρ ∋ k/η, ℓog/γ) | (T/B_j)·x_j·ρ = n·ρ per thread | R·√(nT) |
| x·w_B per item (BASE width in (b″)) | x_j·(√(D/q_B) + 1/q_B), q_B = q ≥ x_j | ≤ probing rows |
| bad finest rounds n·B_min | B_min = √(T/n) | √(nT) |
| BASE term (P0136 §2) | (q + q_B + Q)·Σ_u(b_u − ℓ_u(i*)), Q = O(q) from §3 | **O(1)·R_B(qT)** |

So, up to polylog factors,
  **R(T) ≤ C·√(nT/x_max) + K·R_B(qT),  x_max = q/(2s),**   (★)
and every other term is Õ(√(nT)).

## 3. The cost of rate increases (credit) and why it is absorbed

P0117 §1's identity, per member y alive on [τ, e): its probing cost is E[Σ_u x_u g_u], g_u = ℓ_u(y) − ⟨b_u, ℓ_u⟩, now with
x_u nondecreasing. With G_u = Σ_{τ≤v≤u} g_v and (b″) giving G_u ≤ Λ′_u on the concentration event, Abel summation gives
  Σ x_u g_u = x_{e−1}G_{e−1} − Σ_u (x_{u+1} − x_u)·G_u ≤ x_{e−1}Λ′ + Σ_{migrations m} Δx_m·C_y(m),  C_y(m) := (−G_m)^+.
The first part is the probing row of §2. The second is new: y was ahead of BASE before a rate jump (with a constant rate
P0117's "banked negative cost" pays it; with a jump it does not). With uniform x it is zero.

**Absorption.** y is an actual member on [τ, m], so ALG's interval regret against it (dyadic Hedge on IX data, IX
one-sidedness, P0136 §3) gives A[τ, m] ≤ L_y[τ, m] + ρ_A, hence C_y(m) ≤ F[τ, m]^+ + ρ_A with F := B − A (BASE's policy loss
minus ALG's). ALG contains the BASE meta-arm on every interval, so F[J] ≥ −ρ_A(J) for every interval J. Do the next step
**thread by thread**: the intervals [τ_y, m] of jumps out of thread j have weights Δx ≤ x_j; at any round at most
S·R of them overlap (every one belongs to a member alive then); there are ≤ S·T/B_{j−1} of them (≤ S members of thread j
jump at each level-(j−1) boundary). Cut [0, T) at their endpoints into ≤ 2S·T/B_{j−1} + 1 pieces J_k. Positive parts are
subadditive and F[J_k]^+ ≤ F[J_k] + ρ_A(J_k), so
  Σ_y Δx·F[τ_y, m]^+ ≤ SR·x_j·Σ_k F[J_k]^+ ≤ SR·x_j·(F[0,T) + Σ_k ρ_A(J_k)) ≤ SR·x_j·F[0,T) + O(S²R·n·ρ_A),
using x_j·T/B_{j−1} = n/ρ. (If F[0,T) < 0 the first term only helps.) Summing over threads, the credit cost is
≤ Q·F[0,T) + O(S²R²·n·ρ_A) = Q·F[0,T) + Õ(√(nT)) (ρ_A = Õ(√(T/n))), with Q := SR·Σ_j x_j = O(SR·x_max) = O(R·q).
Now F[0,T) = Σ(B − i*) − Σ(A − i*), so in P0136 §2's identity
  regret ≤ (1 − q − q_B − Q)·Σ(A − i*) + (q + q_B + Q)·Σ(B − i*) + (§2 rows).
The coefficient of Σ(A − i*) stays in (0, 1), so the walk bound W ≥ 0 still applies to it, and BASE's coefficient grows by
the factor (1 + Q/(q+q_B)) = O(1). No mixing argument is needed: this is algebra on the identity.

## 4. Change 3: q_B = q and a self-recursive BASE

P0136 took q_B = x. Taking q_B := q (BASE rounds as frequent as all slot rounds together) makes BASE's coefficient
(q + q_B + Q)/q_B = O(1). The BASE width √(D/q_B) only gets smaller. So the BASE term is K·R_B(qT), with K = O(1)·polylog.

**Recursion.** BASE must be an independent single-query learner with anytime policy regret on its subsample (P0055's
hypothesis; P0140/P0144/P0145 give it for P0121's family). Take BASE := the same design, run on the BASE rounds only,
with horizon ≈ qT (its own BASE is again the same design, and so on; at depth k use P0121's machine or the trivial one).
With (★):
  R_{k+1}(T) = min_q [C·√(nT·2s/q) + K·R_k(qT)].
- If R_k(m) = a·√(n·m)·(m/n)^{ε}, the minimum is at q^{1+ε} ≍ C/(K a)·(T/n)^{−ε}, and R_{k+1}(T) ≍ 2√(CKa)·√(nT)·(T/n)^{ε/(2+2ε)}.
- **Exponents**: from P0121's ε_0 = 1/6 (R_B = n^{1/3}m^{2/3}), ε_{k+1} = ε_k/(2 + 2ε_k), i.e. T-exponent
  τ_k = 2^{k+1}/(2^{k+2} − 1): 2/3, 4/7, 8/15, … (the same sequence as Agarwal–Khanna–Patil's B-pass streaming rates;
  a coincidence of the recursion, not a reduction). Depth 1: Õ(n^{3/7}T^{4/7}); P0121's n√m part costs
  K·n√(x_max T) ≤ n^{3/7}T^{4/7} iff α ≤ 2/9.
- **Constants do not compound**: the map a ↦ 2√(CKa) has the fixed point 4CK and halves log(a/4CK) at each level. So
  after k = ⌈log₂ log T⌉ levels, (T/n)^{ε_k} = O(1) and the bookkeeping is **R(T) = O(CK·√(nT))** (polylog factor).
- **Memory**: k levels, each a Design-Z machine with polylog bits ⇒ polylog·log log T bits. Horizons shrink by q per level;
  stop when q^k T < n (trivial base; its cost K^k·n ≤ √(nT) for the q above).

So the claim of this note: **in P0136's framework, after these three changes, the remaining obstruction to Õ(√(nT)) is not
in the bookkeeping.**

## 5. Why uniform x looked necessary (and where the change could fail)

- With a rate fixed at **entry**, long inherited records of fine-entry copies have width √(|I|/x_min) (§1.1). Rates must
  follow the current thread, which forces the jumps of §3.
- With rates following the thread but no credit argument, an adversary can make arms beat BASE during their fine phase
  and lose after inheritance. Each then costs x_{coarse}·B_{j−1}, ≈ x_max·T in total (§3 removes it).
- The coarse threads still need x_max large, and that forces BASE's weight q ≥ x_max. This is why a single level stops at
  n^{3/7}T^{4/7} and recursion is needed.

## 6. Open steps (beyond P0136's S1–S5)

- **N1.** Copy-last coupling and the in-law step (P0095/P0111) with per-thread slot sets and rates (each thread
  uniform over its own slots). The passive twin is last within its current thread's slot order, and its rate follows
  its thread. P0111 is stated for i.i.d. uniform slots.
- **N2.** Concentration (P0115/P0139/P0146) with time-varying, clock-determined rates: Freedman with predictable variance
  Var(I) and range 1/x_min (§1.1). The variance proxy is deterministic given the copy's entry, so per-copy
  union bounds are unchanged.
- **N3.** Covers and the merge lemma with **copy-dependent margins** θ(I) ≥ (k+1)·w(I) (P0097-style length-dependent
  margins). The data range is T/x_min, so only log factors change in R.
- **N4.** §3's credit inequality, formally: Abel on the stopped sum, IX one-sidedness for actual members on [τ, m], the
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
