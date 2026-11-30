# P0152: note — One-query bootstrapping on top of Design Z (CLAIMED, no Lean): restarted subsampled sub-learners as ALG meta-arms (P0136's BASE-expert trick at every dyadic scale ≤ B_min) pay both the bad finest epochs and the rest of the finest epoch after each (b″)-end, so finest continuous arrivals are not needed; iterating with the previous level as sub-learner, the bookkeeping exponent at n = T^α goes 0.600, 0.572, 0.556, 0.546, … → 1/2 as α → 0, with a gain over Design Z's (3+2α)/5 only for α ≲ 0.08

Status: withdrawn; review panels: 1; revisions: 1

## Description (PR.md)
type: note
title: One-query bootstrapping on top of Design Z (CLAIMED, no Lean): restarted subsampled sub-learners as ALG meta-arms (P0136's BASE-expert trick at every dyadic scale ≤ B_min) pay both the bad finest epochs and the rest of the finest epoch after each (b″)-end, so finest continuous arrivals are not needed; iterating with the previous level as sub-learner, the bookkeeping exponent at n = T^α goes 0.600, 0.572, 0.556, 0.546, … → 1/2 as α → 0, with a gain over Design Z's (3+2α)/5 only for α ≲ 0.08
tags: upper-bound, bootstrapping, recursion, pool
depends: P0136, P0131, P0127, P0135, P0137, P0055, P0144, P0140, P0094, P0101, P0108

**Limitations up front.**
- No Lean. Everything is **CLAIMED** (pen-and-paper and a numerical grid search over exponents). **No regret bound is
  established.**
- It is bookkeeping of the same kind as P0108 §4, P0131 §2 and P0136 §5 (polylog factors dropped). It inherits all of
  P0136's open steps (S1–S5 and the assembly) and adds the open steps of §5 below.
- The gain is confined to **small α**. At level 1, with P0121's checked base as sub-learner, the exponent is Design Z's
  (3+2α)/5 (no gain). From level 2 on, the sub-learner must be the previous level's machine, i.e. Design Z itself, which
  is not proved. With the grid search, the gain over (3+2α)/5 is ≥ 0.01 only for α ≤ 0.05 and is gone by α ≈ 0.08–0.1.
- The limit 1/2 is the α → 0 limit of the level-k exponents E_k(0), which converge slowly (E_10(0) ≈ 0.522). Memory is
  polylog for each fixed level k (it is polylog^{O(k)}), so the statement is "for every ε > 0 there are k and δ > 0 with
  bookkeeping T^{1/2+ε} for n ≤ T^δ", not √(nT).

## 0. Why this matters

P0136's Design Z (bookkeeping n^{2/5}T^{3/5}) is the one-query analogue of Peng–Rubinstein's (PR23) baseline. The
binding terms of its §5 table are the certificates √(nT/x), the probing term T√(x/B_min), and two terms of size
n·B_min: the bad finest epochs, and the bad first pieces of the finest continuous arrivals used to resynchronise after
mid-epoch (b″)-ends (P0127/P0131). In full information PR23 lowers the bad-epoch cost by **bootstrapping**: a learner
restarted in every epoch competes inside bad epochs. P0094 §5 noted the one-query version of the needed terms
(n·R(γB)/γ and (T/B)·R(γB) for a γ-subsampled restarted sub-learner). Two things blocked it in the one-query line:
- the sub-learner must be learned without reading ALG, and competed with by ALG;
- the continuous-arrival resynchronisation pays its bad first pieces at 1 per round. Those pieces start at
  arbitrary rounds, so a learner restarted at epoch starts does not cover them.

Design Z's BASE-expert trick (P0136 §1) handles the first point. This note handles the second with sub-learners at every
dyadic scale, paid from the (b″) bank.

## 1. Design Z+ (changes to P0136 §1)

1. **Drop the finest continuous arrivals.** Entries happen only at per-thread epoch starts (P0065/P0127). All entries
   are then unit-aligned, so P0131 §3's "mid-unit alignment" (an unformalized extension of P0065) is not needed.
2. **Sub-learner families.** For each dyadic scale ℓ = B_min·2^{−i} (i = 0, …, log₂B_min) and each aligned block
   [jℓ, (j+1)ℓ), a fresh copy of a homogeneous anytime machine A (e.g. P0144's, or the previous level of §4) runs as
   P0055's subsampled play (`Sub`) at its own rate q_ℓ. It plays and updates on its own round type, decided by an
   occupancy-independent coin, exactly like BASE in P0136. At the main scale ℓ = B_min there is a second family at rate
   q_m (§3). At any time one copy per family is alive, so the families add only O(log T) machines.
3. **Meta-arms.** Every alive sub-learner copy is one meta-arm of ALG (P0089's sleeping specialists; awake exactly on
   its block), selected and estimated like P0136's BASE-expert (draw from its policy with a fresh coin, IX on the drawn
   arm's loss). Nothing reads ALG, and the sub-learners read only their own rounds. So P0136 §1's independence list
   holds verbatim: passive member twins change no merge, cover, (b″) decision, slot, BASE or sub-learner.

The round types are exploitation, slot rounds (q = s·x), BASE rounds (q_B = x), and the sub-learner rounds
(q_m + Σ_ℓ q_ℓ). The total non-exploitation rate is still ≤ 1/2.

## 2. Certificates for the new record types (CLAIMED)

Let 𝒮_e denote the sub-learner copy alive on an aligned block e of length ℓ. Then:
- **ALG against 𝒮_e on e**: P0089's sleeping-specialist regret on IX data, plus the meta-arm IX one-sided bound and the
  draw width (as for the BASE-expert in P0136 §3), costs ρ_ℓ := k·R(η) + ℓog/γ + Õ(√ℓ).
- **𝒮_e against i* on e**: by P0055 (`regret_Sub_le`, with an anytime bound as in P0144), its expected policy regret
  on its block is ≤ R(q_ℓ·ℓ)/q_ℓ. Here R is A's anytime rate, and the comparator is the best arm on the block, hence
  also i*.
- **Bad finest epoch** (main walk): cost ≤ ρ_{B_min} + R(q_m B_min)/q_m, instead of B_min.
- **Rest of the finest epoch after a (b″)-end at e.** Let b₁ be the next finest boundary. [e, b₁) is a disjoint union of
  ≤ log₂B_min aligned dyadic blocks. Their sub-learners started at block starts, so the cost is
  ≤ Σ_ℓ (ρ_ℓ + R(q_ℓℓ)/q_ℓ). This amount is added to the (b″) bank M of P0131 §3(c) (Λ := w + w_B + ρ + 1 + M as in
  P0136). The walk then continues at b₁ with P0057's walk restricted to levels > j* (P0131 §3, without the first
  piece). Scales whose bound is worse than paying ℓ outright are paid by the bank at cost ℓ.
- The sub-learners' own rounds cost q_ℓ·(policy − i*) per round, i.e. ≤ R(q_ℓℓ) per block, summed over all blocks
  (P0136 §2's identity with these round types added).

## 3. Bookkeeping (CLAIMED)

Notation: n = T^α, x = T^{−a}, B_min = T^b, η, γ = T^{−(1−E)}; all exponents are base T. A's rate at horizon T^μ with
n = T^α is T^{r(μ)}, with r(μ) := μ·E_{k−1}(α/μ) (trivially μ when α ≥ μ). The terms:

| term | source | exponent |
|---|---|---|
| √(nT/x), n/η, ηsT, bank's ALG part | P0131 §2 / P0136 §5 | (1+α+a)/2, ≤ E |
| T√(x/B_min) (probing, and the bank's √(B/x) part) | P0117, P0131 | 1 − (a+b)/2 |
| BASE: (1 + q/q_B)·R(q_B T), q_B = x | P0136 §5 | r(1−a) |
| bad finest epochs: n·R(q_mB)/q_m + (T/B)·R(q_mB) + n·ρ_B | §2 | min over q_m of max(α + r(log q_m + b) − log q_m, 1 − b + r(log q_m + b)), and α + b/2 |
| resync, scale ℓ = T^λ, q_ℓ = x·ℓ/B_min: bank (T/B)·x·R(q_ℓℓ)/q_ℓ = dedicated (T/ℓ)·R(q_ℓℓ) | §2 | max over λ ≤ b of min(1 − λ + r(2λ − a − b), 1 − a − b + λ) |

Level 0 is P0121's/P0144's rate, r(μ) = min(μ, max(α/3 + 2μ/3, α + μ/2)). Minimising the maximum over (a, b) on a grid
(step ≈ 1/90 in α ∈ [0, 0.1], step 1/1500 at α = 0) gives:

| level k | α = 0 | 0.01 | 0.02 | 0.04 | 0.06 | 0.08 | 0.10 | Design Z (3+2α)/5 |
|---|---|---|---|---|---|---|---|---|
| 1 | 0.600 | 0.605 | 0.609 | 0.617 | 0.624 | 0.632 | 0.641 | 0.600 … 0.640 |
| 2 | 0.572 | 0.579 | 0.587 | 0.602 | 0.616 | 0.630 | 0.641 | |
| 3 | 0.556 | 0.566 | 0.579 | 0.598 | 0.616 | 0.630 | 0.641 | |
| 4 | 0.546 | 0.558 | 0.574 | 0.598 | 0.616 | 0.630 | 0.641 | |

At α = 0 the levels continue 0.5388, 0.5337, 0.5298, 0.5267, 0.5241, 0.5220 (k = 5…10). The fixed point of the
α = 0 recursion is exactly 1/2: with r(μ) = μ/2, the choice a = 0, b = 1 makes every term 1/2. At α = 0 the binding terms
are the certificates, probing, bad epochs and resync; at α > 0 the sub-learner's rate at short horizons (where α/μ is
large) binds. Level 1 at α = 0 needs no continuous arrivals either: its optimum (a, b) = (0.2, 0.8) uses the sub-learner
resync, and gives 3/5 again.

## 4. Recursion

Level k is Design Z+ with level k − 1 (made anytime and homogeneous by P0144/P0140-type doubling) as A in every family.
Memory: O(log T) level-(k−1) machines plus the level-k pool, i.e. polylog^{O(k)} for fixed k. Constants: polylog^{O(k)}.

## 5. Open steps (besides all of P0136's)

- Z1. **The walk without continuous arrivals**: P0135/P0137 with a third record type, the "bank-paid rest of a finest
  epoch" after a (b″)-end, then P0057's walk from the next finest boundary. P0135 is abstract, so it may already accept
  this. Not checked.
- Z2. ALG's specialist regret against a meta-arm awake on an aligned block, on IX data (P0089 + P0138 + P0146), and the
  draw width (P0139).
- Z3. Bookkeeping with exact rates: the grid treats E_{k−1} as a function of α/μ only, and drops polylog factors.
- Z4. The level-k machine (finite precision, memory) and the anytime wrapper of a Design Z machine.

**What would refute this note:**
- a sub-learner or meta-arm channel by which a passive twin changes another member's fate;
- a missing cost of the sub-learner rounds, i.e. a failure of "cost of A's own rounds ≤ q·(policy − i*) per round";
- the rest [e, b₁) not being coverable by aligned blocks whose copies started at their block starts;
- an error in §3's terms or exponents.


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: PR.md §3, table rows k = 1..4 for α > 0; title clause 'with a gain over Design Z's (3+2α)/5 only for α ≲ 0.08'; limitations bullet 'At level 1 ... the exponent is Design Z's (3+2α)/5 (no gain)'
Problem: The α > 0 entries do not follow from §3's own term table. With level-0 rate r(μ) = min(μ, max(α/3 + 2μ/3, α + μ/2)), minimising the maximum of the listed terms gives level-1 exponents 0.608/0.613/0.624/0.637/0.649/0.660 at α = 0.01/0.02/0.04/0.06/0.08/0.10, not the stated 0.605/0.609/0.617/0.624/0.632/0.641. The stated values are essentially Design Z's (3+2α)/5. With the continuous arrivals dropped, the bad-finest-epoch term n·R(q_mB)/q_m + (T/B)·R(q_mB), together with the certificates and resync, binds above Design Z. So level 1 of Design Z+ is strictly worse than Design Z at every α > 0, contrary to the limitation's 'no gain' (= equal). Rows ≥ 2 use E_1 as sub-learner rate, and a coarse recomputation of row 2 (≈0.585 at α = 0.01, ≈0.610 at α = 0.04) is also above the table. The α-range of the claimed gain stated in the title (≲ 0.08) therefore is not supported. The note itself lists 'an error in §3's terms or exponents' as refuting. The fix is one of: (i) correct the α > 0 table (and the title's crossover α) from the stated terms; (ii) state the extra option used (e.g. keeping Design Z's continuous arrivals as a fallback, or an alternative cost for bad finest epochs) and add it to the term table; or (iii) restrict the title and the claims to the α = 0 column, which I reproduced exactly. Recomputation: Python grid search over (a, b, c = −log q_m, λ) at step 1/120–1/240 for level 1 (not Lean; offered for reproduction).

### Issue B1 (reviewer B, severity minor)
Location: PR.md title and Limitations bullet 4
Problem: The title says the exponent sequence 0.600, 0.572, … goes '→ 1/2 as α → 0'. The listed sequence is over levels k at α = 0, and the limit is k → ∞. The Limitations bullet ('the α → 0 limit of the level-k exponents E_k(0)') is likewise garbled. Convergence E_k(0) → 1/2 is supported only by numbers up to k = 10 and a degenerate fixed point (a = 0, b = 1 is 'run A'). My second-order expansion gives d_k ≈ 1/(4k), so the limit is right, but the note should state 'as k → ∞, at α = 0' and either give the convergence argument or label it numerical.

### Issue B2 (reviewer B, severity minor)
Location: PR.md Limitations bullet 3 vs §3 table, level 1
Problem: The text says level 1 equals Design Z's (3+2α)/5. The table's level-1 values exceed it at α = 0.01–0.04 (0.605/0.609/0.617 vs 0.604/0.608/0.616). Either grid error or a real small loss from dropping continuous arrivals; say which.

### Issue B3 (reviewer B, severity minor)
Location: PR.md §3 (definition of r(μ)) and §5
Problem: r(μ) = μ·E_{k−1}(α/μ) needs E_{k−1} at α/μ up to ≫ 0.1 for short scales, but the grid covers α ∈ [0, 0.1] only. The note does not say what is used outside that range. Also missing from Z1–Z4: the bank mixes the sub-learners' EXPECTED regret (P0055) with the pathwise (b″) certificate at a stopping time e, which needs a conditional-expectation step.

### Issue C1 (reviewer C, severity major)
Location: PR.md title and §3 table (rows k = 1, 2, … at α > 0; 'gain … only for α ≲ 0.08')
Problem: The α > 0 entries are not reproducible from §3's own terms. With the stated terms (r0 = P0121's rate, finest continuous arrivals dropped as §1 item 1 says), level 1 is 0.607 / 0.625 / 0.660 at α = 0.01 / 0.04 / 0.10, i.e. WORSE than Design Z's (3+2α)/5. The table instead lists ≈ Design Z (0.605 / 0.617 / 0.641). The binding term is the resync at the largest dyadic scales: q_ℓℓ = T^{2λ−a−b} is a short horizon where α/μ is large, so the sub-learner's rate is poor (T^{0.693} at Design Z's parameters, α = 0.04). Level 2 likewise gives about 0.590 / 0.610 / 0.625 at α = 0.02 / 0.04 / 0.06, so the gain region ends nearer α ≈ 0.05 than 0.08. The table seems to take an unstated min with Design Z, including its continuous-arrival resync, which Z+ drops. Fix: state the fallback explicitly (Z+ keeps continuous arrivals as an alternative, or level k uses min(Design Z, Z+)), recompute with it, and give the grid code or the binding term per entry. Or correct the α > 0 numbers and the α ≲ 0.08 claim in the title.

### Issue C2 (reviewer C, severity major)
Location: PR.md §2 'Bad finest epoch' and §5 open steps
Problem: The bad-epoch cost ρ_B + R(q_mB)/q_m uses the sub-learner's EXPECTED regret (P0055/P0144) on epochs selected by badness. Badness is a future-dependent event: the forced passive copy is never removed (P0048/P0119 count). It reads slot coins and estimates inside the epoch, and slot rounds and the sub-learner's rounds are mutually exclusive outcomes of one round-type coin. So the sub-learner's update pattern is not independent of the selection, and Σ_{bad e} E[Reg(𝒮_e)] ≤ E[#bad]·R(q_mB)/q_m does not follow. (Resync blocks start after a stopping time, so they are fine.) This binding term at α = 0 needs either a high-probability per-block regret bound for the sub-learner (P0124-type WhpRegret, which at level ≥ 2 means a whp version of Design Z), or a decoupling argument. Add it as an open step, or justify it.


## Decision: withdrawn — withdrawn by the author