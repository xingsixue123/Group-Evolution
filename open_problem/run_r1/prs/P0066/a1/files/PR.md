type: note
title: Type-symmetric one-query pool designs (P0058 T1–T5) pay probing cost Ω(qΔT/s) on a one-perfect-arm instance: newcomers tied with the filters are probed at full rate until the next merge; cheap probing needs a benchmark with non-filter members, which breaks type symmetry
tags: upper-bound, negative-result, pool, exploration
depends: P0058, P0036, P0033, P0029, P0014

**Limitations up front.**
- This note contains no Lean. Everything is **CLAIMED** (pen-and-paper).
- It is a counterexample to one natural reading of P0058 §2 (the "type-symmetric design" T1–T5 that its coupling
  needs). It does not refute P0058's Lean, which is an abstract coupling inequality and is correct as stated.
- It also does not refute P0036's repair. That repair uses a **member** benchmark, which is outside T1 (see §3).
- The class of designs is the one of §1. A design that breaks one of its three properties is not covered.
- No regret upper bound is claimed. The note narrows the design space for one-query pool learners.

## 1. The design class

Single-query slot designs as in P0029 §2 / P0043 §2 / P0058 §2.
- Each round is a slot round with probability q (else an exploitation round, which plays ALG).
- In a slot round, the occupant x of a uniformly drawn slot is pulled with probability that depends on its probing
  rule; otherwise ALG is played. So item x is pulled at round t with probability r_t(x) ≤ q/s, where s is the
  number of slots.
- With E[loss_t] = (1 − Σ_x r_t(x))·ALG_t + Σ_x r_t(x)·ℓ_t(x) (P0029 claim 1, P0043 §2), the regret is

  **Reg = Σ_t (1 − Σ_x r_t(x))·(ALG_t − ℓ_t(i*)) + Σ_t Σ_x r_t(x)·(ℓ_t(x) − ℓ_t(i*)),**

  where ALG_t is ALG's expected loss at round t.

The class is defined by three properties, all of which hold under P0058's T1–T5:
- **(P1) Eviction only at merges.** An item (member or probe) leaves the pool only at merge times, every B rounds,
  or by overflow rejection at entry (T2: "covers by chains of filter members at merges").
- **(P2) Filter-only reference.** An item's probing rate r_t(x) is a function of its own estimates and of the
  estimates of the current **filter** members only. It stays at its maximum A_x ≥ a·(q/s) (some constant a > 0)
  while the item's estimated gap behind the filter benchmark stays below a threshold θ that dominates the
  estimation noise. This is T1 with P0033/P0036's adaptive rate "driven by the item's own estimates and the
  filter-member benchmark" (P0058 §2, T1). A constant rate q/s is the special case θ = ∞.
- **(P3) Sparse filters.** Every member is in the filter (or benchmark) set of a given merge, independently of the
  past, with probability at most φ, where (1 − φ)^{2(L+1)} ≥ 1/2, so φ ≤ ln 2/(2(L+1)) ≤ 1/4 for L ≥ 1. This is forced
  by T4 ("filter coins φ x with ∏(1 − p) ≥ 1/2" over the ≤ 2(L+1) merges an item takes part in), which keeps the
  coupling ratio κ = 2 in P0058.

Entries are as in P0029 Design D: every arm enters as a member, and independently as a probe, with probability
1/(2nB) per round each, so about 1/B items enter per round. The caps are large enough that, w.h.p., newcomers are not
rejected; the design's own pool-size analysis ((L1), (L2)) asserts this.

## 2. The instance and the bound

**Instance I_Δ (oblivious, deterministic).** Fix Δ ∈ (0, 1] and m = ⌈1/Δ⌉.
- Arm 0 (= i*) has loss 0 at every round.
- Every other arm has loss 1 at the rounds t ≡ 0 (mod m), and loss 0 otherwise.
- So L(i*) = 0, and over any interval of length D every other arm has loss between ⌊D/m⌋ and ⌈D/m⌉.

**Claim (CLAIMED).** Every design of §1 has, on I_Δ and for n ≥ 2,

  **E[Reg] ≥ c_0 · a · (q/s) · Δ · T,**

for an absolute constant c_0 > 0 (for example c_0 = 1/40), once T ≥ C·B·m for a suitable absolute C (so that boundary
effects are negligible).

**Proof sketch.**
1. *Only the probing term matters.* Since ℓ_t(i*) = 0 and ALG_t ≥ 0, the first sum of the regret identity is ≥ 0. So
   Reg ≥ Σ_t Σ_x r_t(x)·ℓ_t(x), and for a mediocre item x (any arm ≠ 0) the right side is
   Σ_t r_t(x)·1[t ≡ 0 mod m].
2. *Mediocre newcomers live until the next merge.* By (P1), an item entering at round e is present at least until the
   first merge after e, i.e. for B − (e mod B) rounds. With entry rate ≈ 1/B per round and a fraction (n−1)/n ≥ 1/2 of
   entries being mediocre arms, the expected number of mediocre items present at a round, counting only their first
   partial epoch, is ≥ (1/2)·(1/B)·(average remaining length B/2) = 1/4 (up to boundary terms).
3. *They are probed at full rate in most epochs.* Every filter member is either a mediocre arm or arm 0.
   - In an epoch whose filter/benchmark set contains no copy of arm 0, every filter chain over a newcomer's lifespan
     has exactly the newcomer's own true loss, because all mediocre arms have identical losses. So the newcomer's
     true gap behind the benchmark is 0. Its estimated gap stays below θ w.h.p., because θ dominates the estimation
     noise by (P2). Hence its rate stays at A_x ≥ a·q/s.
   - By (P3), a given member copy of arm 0 is a filter at a given merge with probability ≤ φ ≤ 1/4. Member copies of
     arm 0 arrive only about 1/(2n) times per epoch. At a merge where one of them is a filter, the others are tied
     with it and covered. So their number stays O(1) in expectation, and the expected fraction of epochs whose
     filter set contains a copy of arm 0 is at most 1/2 for L ≥ some absolute constant (CLAIMED; this is the one
     step that needs a small calculation). So the first case holds in ≥ 1/2 of the epochs in expectation.
4. *Loss rate.* While present, such a newcomer is pulled with probability ≥ a·q/s per round and pays loss 1 every m
   rounds. Over a stretch of length D ≥ m it pays ≥ (a·q/s)·⌊D/m⌋.
   Combining 2–4, with 1/m ≥ Δ/2: E[Reg] ≥ (1/2)·(1/4)·(a·q/s)·(Δ/2)·T·(1 − o(1)) ≥ c_0·a·(q/s)·Δ·T.

**Consequence.** With a constant total probe rate q, as in P0029/P0036/P0043/P0058, and s = polylog(nT) slots, the
regret on I_Δ (Δ constant) is ≥ T/polylog(nT). It is linear up to polylogarithmic factors, far above the target
n^{1/3}T^{2/3} of the one-level accounting. To avoid it within the class, the per-item rate must be q/s ≤ T^{−c}. Then
the estimation widths √(D·s/q) of the merge covers grow by T^{c/2}. A heuristic re-balancing of the one-level terms
(T/√(B·q/s) + (q/s)T + nB) then gives no better than about n^{1/4}T^{3/4} (CLAIMED, heuristic; not part of the claim
above).

## 3. What escapes the bound, and why it costs type symmetry

The bound uses only that a mediocre newcomer looks **tied** with its reference until the next merge. Each escape
route below gives the newcomer a reference containing a good arm, and each one breaks a property that P0058's coupling
needs.
- **Member benchmark (P0036 §2, item 3).** P0036 decays a member's rate by its gap behind the member benchmark BM,
  i.e. the best **member**, not only the best filter. On I_Δ, once a member copy of arm 0 exists, mediocre newcomers
  fall behind BM at rate Δ and their rates decay after θ/Δ rounds. The probing cost per newcomer is then
  ≈ A·(θ + 1/η) (P0033 `probing_cost_le`), as P0036 intends. But BM depends on which items are members. Flipping a
  surviving probe into a member (P0058's (flip)) changes BM for everyone, hence their rates, estimates and covers.
  So (flip) does not hold pathwise, and P0058's T1 ("type-blind observation") fails. P0058 §2's T1 replaces the
  member benchmark by the filter-member benchmark; §2 above shows that this replacement loses the cost control.
- **ALG-referenced rules (P0029 rule (b), P0026 admission tests).** They give the newcomer the reference ALG ≈ arm 0
  on I_Δ and reject it after ≈ 1/(rΔ²) rounds at cost ≈ 1/Δ. But T2 excludes them. P0036 §1 shows that rule (b) on
  members is harmful (P0014's sequence), and P0058 needs no ALG reference for anyone.
- **Mid-epoch evictions referenced to filters only** (for example, evicting an item as soon as a filter chain is
  clearly better). They do not help on I_Δ: the filters are mediocre, so the newcomer is not clearly worse than them.
  This variant also stays in the class for the purposes of the bound: (P1) can be weakened to "an item tied with every
  filter chain is not evicted before the next merge", and the proof is unchanged.
- **Denser filters.** If arm 0 were a filter in most epochs, step 3 would fail. But that needs φ ≫ 1/L. Then the
  never-filtered probability ∏(1 − p) in P0058's (ratio) is ≈ e^{−φ·2(L+1)} ≪ 1/2, and κ grows like
  e^{2φ(L+1)} = T^{Ω(1)}, so P0058's tail bound becomes vacuous.

**Summary of the obstruction.** For a one-query pool learner with a constant total probe rate, cheap probing needs every
newcomer to be compared with an arm at least as good as the best one the algorithm currently exploits: a non-filter
member, or ALG itself. P0058's type-flip coupling needs every rule to be blind to which items are (non-filter)
members. On I_Δ these two requirements cannot both hold. A capacity argument for probes that tolerates a member
benchmark (type-dependent rates) would remove the conflict. I do not have one. P0029's (L2) is therefore still open
for the designs that have cheap probing (P0036's repair).

## 4. Relation to earlier notes

- P0014 §3.3 already observed that "checking only at epoch ends makes probing cost about qT/s" for a constant rate.
  The point here is that P0036's fix (adaptive rates) works only with a member benchmark. P0058's T1, as written,
  falls back to P0014's cost.
- P0024 §2 proposed adaptive rates relative to a benchmark of filter arms. The same instance applies to it, under
  (P3).
