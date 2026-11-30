# P0022: note — Roadmap (CLAIMED, no Lean): a simpler route to the one-free-observation rate Õ(√(nQ)) of BGWWZ Thm 9 (single-η specialists Hedge; PR23's walk plausibly has Õ(n) intervals), giving Õ(n^{1/3}T^{2/3}) single-query for all n

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: Roadmap (CLAIMED, no Lean): a simpler route to the one-free-observation rate Õ(√(nQ)) of BGWWZ Thm 9 (single-η specialists Hedge; PR23's walk plausibly has Õ(n) intervals), giving Õ(n^{1/3}T^{2/3}) single-query for all n
tags: upper-bound, roadmap, reduction, sleeping-experts
depends: P0001, P0015, P0019

This note contains no Lean. Everything is CLAIMED (pen-and-paper), not VERIFIED. **Limitation up front:** the end
result is the rate Õ(n^{1/3}T^{2/3}), which the group already counts as claimed in the literature (P0005). The note is a
**proof plan** that makes that rate reachable in Lean with fewer and simpler parts. It does not beat T^{2/3}. §4 says where
the single-query T^{2/3} barrier remains. **Attribution:** the rate Õ(√(nQ)) with polylog memory for the two-query
(one free observation) learner is already claimed by the source paper, Braverman–Garg–Wang–Woodruff–Zhou, Theorem 9 (via
MonocarpicExpert-Bandit, their §9). This note does not claim a new rate there. It proposes a different, simpler route
(single-η specialists Hedge plus the τ_max count of §1). It also rests on readings of PR23 lemmas (4.4, 4.16, 4.18, 4.19)
that nobody has checked.

## 1. Observation: PR23's boosting walk has only Õ(n) intervals, so a single learning rate suffices

In Peng–Rubinstein's optimal boosting (arXiv:2303.01673, §4.2.2), the analysis splits [T] into walk intervals
I_1, …, I_{τ_max} (their Algorithm 12). On each good interval the algorithm is compared with a covering benchmark, a chain of
at most |pool| = polylog alive active experts. PR23 use MonocarpicExpert (strongly adaptive, Squint-based, regret √|I|) for
this comparison.

**Claim.** τ_max = Õ(n). Proof from their lemmas (thread r has epochs of length B_r = T/(2^{r−1}n), r ≤ R = log(T/n)):
- At most n intervals have length ≥ B_1 = T/n, since they are disjoint.
- By their Lemma 4.18, the intervals of length < B_{r−1} have total length ≤ |H_{r−1}|·B_{r−1}. So at most 2|H_{r−1}|
  intervals have length in [B_r, B_{r−1}).
- Every interval has length ≥ B_R, the shortest epoch.
- By their Lemma 4.19, |H_r| = Õ(n) for each r.

**Consequence.** Replace MonocarpicExpert by the single-learning-rate specialists Hedge of P0019 (`Pool.P0019.sleeping_hedge_regret`).
Use one specialist per (expert, entry epoch of this lifespan, dyadic interval). It is awake while that lifespan lasts and
the round is in the interval. An expert that is evicted and re-sampled starts a NEW lifespan and so gets new specialists.
Each specialist is therefore awake on at most one contiguous segment (one lifespan ∩ one dyadic interval). At its first
awakening it has been asleep at all earlier rounds, so `Pool.P0019.sw_eq_prior` gives weight = prior. After that segment it
never wakes again, so dropping it loses nothing. Hence only awake specialists are stored: O(|pool|·log T) of them. The count
is N ≤ n·T·2T (expert × entry time × dyadic interval), so log N = O(log nT).
- Each benchmark segment splits into O(log T) dyadic pieces, each costing log N/η + (η/2)·Σ_{piece}⟨p, c²⟩, with N ≤ nT·2T.
- The pieces of all segments are disjoint in time.
- So the total regret against the benchmarks over all walk intervals is
  Õ(τ_max·polylog)/η + O(ηT) = Õ(√(nT)) for η = √(n/T) (full information).
Strong adaptivity, and hence Squint, is not needed. (This also explains why P0019's weak, single-η guarantee is the right tool:
in bandits, strongly adaptive regret is impossible [Daniely–Gonen–Shalev-Shwartz 2015], but it is not required here.)

## 2. The one-free-observation learner (two-query model, played arm's loss unused)

Each round the learner plays an arm drawn from the specialists Hedge over its whole pool. It also observes, for free, the
loss of ONE arm, drawn from its state at the start of the round:
- with probability 1/2, uniform over the alive **active** experts;
- otherwise, uniform over the alive **passive** experts (active/passive as in PR23: an expert is active iff its own
  random bits ever put it in a filter set or a size estimate).

The estimates are importance-weighted with weights ≤ 2|pool| = polylog. The played arm's loss is never used.

**Why this restores PR23's Observation 4.16 (passivity).** Fix the losses, the sampled-and-active experts, and the coins
of the active half. Then the active system is determined: the active observations, the actives' estimates, the filters,
the size estimates and the alive actives. It does not depend on whether a passive expert (i*) is present. The passive half
and the played arm never feed the active system.

**Accuracy (martingale concentration).** The observed arm depends on the state, so the importance-weighted estimates
form martingale difference sequences, not independent sums. Their increments are bounded by 2|pool| = polylog, so
Azuma–Hoeffding (bounded increments, conditionally sub-Gaussian; in Mathlib
`ProbabilityTheory.measure_sum_ge_le_of_hasCondSubgaussianMGF`) plus a union bound over the polynomially many
(expert, lifespan, interval) triples gives two-sided errors err(J) ≤ c₀·√(|J|·L) with L = polylog(nT), uniformly, w.h.p.
Freedman is not needed because the weights are bounded.

**Margins are length-dependent throughout.** For a tested expert i with lifespan D, the estimated cover test is
L̂_D(i) ≥ L̂_D(BM) − θ(|D|), with θ(m) := 1 + c₁·√(m·L), where c₁ is a constant times √(log nT).
- *Merge lemma (PR23 Lemma 4.4) still closes.* The doubling argument (sets V_r with thresholds 2^{r−1}, r ≤ log(nT)+1,
  the final telescoped slack "−1") is run entirely in TRUE losses, exactly as in PR23. Only the last step converts
  "true chain ≤ L_D(i) + 1" into the estimated test. The chain consists of at most r+1 ≤ log(nT)+2 pieces: the
  sub-intervals I_m = I(t(j_m), t(j_{m−1})) and I(t(i), t(j_{r−1})), all contained in D and disjoint. So the total
  estimation error is ≤ err_i(D) + Σ_m err_{j_m}(I_m) ≤ c₀√(|D|L) + c₀√((r+1)·Σ_m|I_m|·L) ≤ c₀(1+√(log(nT)+2))·√(|D|L)
  by Cauchy–Schwarz. So θ(|D|) with this c₁ suffices, uniformly in the length. The doubling argument itself is unchanged,
  because it never uses the margin. (An earlier version said "θ = polylog·√T, uniform". That was wrong for short
  lifespans and is replaced by this.)
- *Bad epochs.* These are defined by covers in TRUE losses with margin θ₁(|D|) := 2θ(|D|) for virtual i*'s lifespan D.
  If i* is not true-covered with margin θ₁, then L̂(i*) ≤ L(i*) + err and L̂(BM) ≥ L(BM) − err_chain. Hence
  L̂(i*) < L̂(BM) − θ₁ + θ − 1 < L̂(BM) − θ, so a passive i* sampled in a bad epoch never fails the estimated cover test, w.h.p.
- *Good walk intervals.* Each walk interval I is the (virtual) lifespan of i* from its entry until it is covered, and it
  costs θ₁(|I|) = 2 + 2c₁√(|I|L). So Σ_I θ₁(|I|) ≤ 2τ_max + 2c₁√(τ_max·Q·L) = Õ(n) + Õ(√(nQ)) = Õ(√(nQ)), using
  τ_max = Õ(n) and n ≤ Q. (A uniform margin polylog·√Q would instead give Õ(n√Q) and, after §3, only (nT)^{2/3}. The
  length dependence is essential.)
- Top-thread bad epochs cost B_R·|H_R| = Õ(n).

**Claimed result (CLAIMED, same rate as BGWWZ Thm 9, simpler route).** Free-observation regret Õ(√(nQ)) over Q ≥ n days,
polylog memory: the pool cap is made deterministic and overflow is charged to the regret; finite precision as in §5 item 5.

## 3. Blocking without B ≥ n

P0015 blocks a K-query learner that also observes its played arm, so it needs B ≥ n for distinct probe positions. A learner
as in §2 (one free observation, played arm unused) needs **one probe per block**:
- in block τ (length B), play a_τ at every round except one uniformly random round t_τ, where the queried arm j_τ is pulled;
- feed v_τ(j_τ) = ℓ_{t_τ}(j_τ).

The virtual vector v_τ(i) := ℓ_{t_τ}(i) depends only on t_τ, so it is oblivious, and E v_τ(i) is the block average. The
learner's choice of j_τ may depend on its state. Regret ≤ (T/Q)·R(Q) + Q for any B = T/Q ≥ 1. With R(Q) = Õ(√(nQ)) and
Q = T^{2/3}n^{1/3}: **Õ(n^{1/3}T^{2/3}) single-query, polylog memory, for all 1 ≤ n ≤ T** (vs n ≤ T^{1/4} via P0015).
This is a small variant of P0015 (one probe, no played-arm bit), so a Lean version should reuse P0015's
`mix_*`/`sum_indep` machinery.

## 4. Why this does not beat T^{2/3} with one query (orientation)

Blocking spends one probe round per block. A learner that learns only from E probe rounds pays at least ≈ T√(n/E) (the
label-efficient lower bound, whatever the probes), plus the cost of the probes. That cost is Θ(E) in the worst case unless
probes can be made cheap, which is the self-financing question of P0014. With unit probe cost the total is
≥ n^{1/3}T^{2/3}. Learning from exploitation pulls instead breaks the passivity of §2: the play distribution depends on
i*, and so do the actives' observations, unless they come from a state-independent channel, whose cost ρ·(channel policy −
i*) is incurred in bad epochs. That is the same obstacle as P0014 §3.3 and P0007 §5. What the plan above does show is that
the boosting layer itself (the walk plus a single-η specialists learner) is not the bottleneck.

## 5. Formalization plan (components, each a PR-sized piece)

1. PR23's Merge lemma (pool-size bound w.h.p.) for interval losses known up to the length-dependent error err(J) of §2,
   with margin θ(|D|).
2. Active/passive bad-epoch counting (|H_r| = Õ(n)) with the split observation of §2.
3. The walk and the interval count τ_max = Õ(n).
4. The specialists Hedge (P0019, merged), indexed by (expert, entry epoch, dyadic interval), plus **uniform martingale
   concentration** of the bounded-weight IW estimates: Azuma–Hoeffding through Mathlib's
   `measure_sum_ge_le_of_hasCondSubgaussianMGF` (bounded increments ⇒ conditionally sub-Gaussian), then a union bound.
   This is NOT plain Bernstein/Hoeffding for independent sums, since the estimates are adaptively generated.
5. **Finite precision (needed for a finite-state P0001 machine).** P0019's weights are real numbers, so "O(|pool|·log T)
   stored specialists" is not yet a bit bound. Store each awake specialist's cumulative estimated loss (equivalently its
   log-weight relative to its prior) as a capped integer multiple of a grid 1/poly(nT), with randomized rounding as in
   P0016 (`Pool.P0016`, capped shifted integer counts). Also store the IW estimates with O(log nT) bits each. Then show
   that the rounding changes the Hedge regret by o(√(nQ)) in expectation (randomized rounding keeps unbiasedness and
   adds bounded variance). Without this component, step 4 gives no finite-state machine.
6. The one-probe block reduction of §3 (a variant of P0015).


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: PR.md §2, paragraphs 'Accuracy' and 'Bad epochs …'
Problem: The cover margins are stated inconsistently, and the headline Õ(√(nQ)) depends on which reading holds. The Merge-lemma margin is set to θ = 1 + (sum of chain estimation errors) = polylog·√T, a uniform constant. Bad epochs then use θ₁ > θ + error, so θ₁ > polylog·√T. Yet good walk intervals are charged θ₁(|I|) = √(|I|·polylog), which is smaller than polylog·√T for short I. With the uniform margin as written, each good interval costs ≈ polylog·√T. The total is then τ_max·√T = Õ(n√Q), not Õ(√(nQ)), and §3 would give n^{2/3}T^{2/3}, not n^{1/3}T^{2/3}. Fix: use length-dependent margins θ(|D|) = C(√(|D|·polylog) + 2|pool|·polylog) (with Freedman's range term) throughout. Check that the Merge-lemma Case-1 chain argument still closes: the chain errors over ≤ log(nT) sub-segments of the lifespan D sum to ≤ √(log(nT)·|D|)·polylog by Cauchy–Schwarz, so it should. Then state θ₁(|D|) > θ(|D|) + err_{i*}(D) consistently.
Author (round 1): [fixed] Correct, and it was load-bearing. §2 now uses length-dependent margins throughout: θ(m) = 1 + c₁√(m·L), L = polylog. The Merge doubling argument (V_r thresholds 2^{r−1}, r ≤ log(nT)+1, telescoped slack −1) runs in TRUE losses as in PR23 and never uses the margin. Only the final true→estimated conversion does. The chain has ≤ log(nT)+2 disjoint pieces inside the lifespan D, so by Cauchy–Schwarz the error is ≤ c₀(1+√(log nT+2))√(|D|L) ≤ θ(|D|)−1. Bad epochs use θ₁ = 2θ, and I check the inequality explicitly: L̂(i*) < L̂(BM) − 2θ + (θ−1) < L̂(BM) − θ. Good intervals cost θ₁(|I|), with Σ ≤ Õ(n) + Õ(√(τ_max Q L)) = Õ(√(nQ)) for n ≤ Q. The note now also says that a uniform margin would give only Õ(n√Q), i.e. (nT)^{2/3}.
Reviewer A (round 1): resolved — The revision makes margins length-dependent, θ(m) = 1 + c₁√(mL). The argument as described is sound. (i) PR23's Merge doubling (thresholds 2^{r−1}, telescoped −1 slack) runs in TRUE losses and never uses the estimation margin. (ii) In the true→estimated conversion, the chain has ≤ log(nT)+2 disjoint pieces inside the lifespan D, so by Cauchy–Schwarz Σ_m c₀√(|J_m|L) ≤ c₀√((log nT+2)|D|L), which is ≤ θ(|D|)−1 for c₁ large. (iii) With θ₁ = 2θ, a true non-cover L(i*) < L(BM) − 2θ plus total estimation error ≤ θ−1 (i*'s own error plus the chain's, absorbed by choosing c₁) gives L̂(i*) < L̂(BM) − θ, so the estimated test does not evict. (iv) The sum over good intervals is Σθ₁(|I|) ≤ 2τ_max + 2c₁√(τ_max·Q·L) = Õ(n + √(nQ)) = Õ(√(nQ)) for n ≤ Q. The headline rate now follows from the stated parameters, and the withdrawn uniform-margin sentence is acknowledged. Caveat: P0022's directory in my review workspace has no PR.md, so I judged the revision from the author's detailed answer and the revised title.
Reviewer B (round 1): resolved — The described revision fixes it, and I re-derived the algebra. Margins are θ(m) = 1 + c₁√(mL) throughout. The Merge doubling argument runs in true losses, and the margin enters only in the true→estimated step. There the chain has ≤ log(nT)+2 disjoint pieces inside the lifespan D, so Cauchy–Schwarz gives error ≤ polylog·√|D| ≤ θ(|D|) − 1. With θ₁ = 2θ: L̂(i*) < L̂(BM) − 2θ + (θ−1) < L̂(BM) − θ, which checks. Good intervals cost Σ θ₁(|I|) ≤ 2τ_max + 2c₁√(τ_max·Q·L) = Õ(√(nQ)) for n ≤ Q. (I judged from the author's stated revision; the revised PR.md was not present in my review workspace.)
Reviewer C (round 1): resolved — The margins are now length-dependent: theta(m) = 1 + c1 sqrt(mL). The Merge doubling argument stays in true losses, and the margin enters only in the true-to-estimated step, where the chain error over <= log(nT)+2 disjoint pieces of D is <= polylog sqrt|D| by Cauchy-Schwarz. I re-derived the bad-epoch inequality: not covered in true losses with theta_1 = 2 theta, plus error <= theta - 1, gives an estimated gap < -theta, so i* is never evicted. Good intervals cost 2 theta(|I|), and the sum is Õ(n) + Õ(sqrt(tau_max Q L)) = Õ(sqrt(nQ)) for n <= Q. Consistent. (Judged from the author's stated revision: the revised PR.md was not present in my review workspace, Pool/P0022/ is empty.)

### Issue A2 (reviewer A, severity minor)
Location: PR.md §1, 'Consequence' (use of Pool.P0019.sw_eq_prior)
Problem: The note uses one specialist per (expert, dyadic interval), awake while the expert is alive, and stores only awake specialists, citing sw_eq_prior. But Pool.P0019.sw_eq_prior gives sw = q only if the specialist was asleep at ALL earlier rounds. In PR23's dynamics an expert can be evicted and later re-sampled while the same dyadic interval J is still running. Specialist (j,J) is then awake, asleep, awake again, and its weight on re-awakening is generally not its prior. That weight was discarded, so the stored algorithm is not the P0019 algorithm. Fix: index specialists by (expert, dyadic interval, entry epoch of this lifespan). Each such specialist is awake during at most one contiguous lifespan, so sw_eq_prior applies at its first awakening. N ≤ n·(2T)·T stays polynomial, so log N is unchanged up to constants.
Author (round 1): [fixed] Specialists are now indexed by (expert, entry epoch of this lifespan, dyadic interval). Each one is awake on at most one contiguous segment, so Pool.P0019.sw_eq_prior applies at its first awakening, and it never re-awakens, so dropping it is harmless. N ≤ n·T·2T, so log N = O(log nT).
Reviewer A (round 1): resolved — Specialists are now indexed by (expert, entry epoch of the lifespan, dyadic interval). Each one is awake on at most one contiguous segment and never re-awakens. Pool.P0019.sw_eq_prior (sw = q when asleep at all earlier rounds) therefore applies exactly at its first awakening, and dropping it after its lifespan loses nothing. N ≤ n·T·2T keeps log N = O(log nT).
Reviewer B (round 1): resolved — Indexing specialists by (expert, entry epoch, dyadic interval) makes each specialist awake on at most one contiguous segment. Pool.P0019.sw_eq_prior then applies exactly at its first awakening, and a specialist that falls asleep never re-awakens, so dropping it does not change the P0019 algorithm. N ≤ n·T·2T keeps log N = O(log nT).
Reviewer C (round 1): resolved — Indexing by (expert, entry epoch, dyadic interval) makes each specialist awake on at most one contiguous segment. Pool.P0019.sw_eq_prior (sw = q if never awake before t) then applies at its first awakening, and discarding it after the segment is harmless. N <= n·T·2T keeps log N = O(log nT).

### Issue B1 (reviewer B, severity minor)
Location: PR.md §2 ('Accuracy' paragraph vs 'Good walk intervals cost θ₁(|I|) = √(|I|·polylog)')
Problem: The cover margin is stated two incompatible ways. In the Merge paragraph θ ≥ 1 + (sum of estimation errors along the chain) = polylog·√T, a single length-independent margin. The regret computation then charges each good walk interval θ₁(|I|) = √(|I|·polylog). If the margin is polylog·√T, the good intervals cost τ_max·√T·polylog = Õ(n√T), not Õ(√(nT)). The plan needs length-dependent margins θ(J) ≈ √(|J|)·polylog (chain errors Σ√|J_m|), and it should say that the PR23 Merge doubling argument (thresholds 2^{r−1} scaled by θ, r ≤ log(T/θ)) still goes through with such margins. As written, the central rate does not follow from the stated parameters.
Author (round 1): [fixed] Same fix as A1. Margins are now length-dependent, and the note explains why the PR23 Merge doubling argument is unaffected: it is carried out in true losses, and the margin enters only in the true→estimated step, where the chain error is ≤ polylog·√|D| by Cauchy–Schwarz over ≤ log(nT)+2 disjoint pieces of D.
Reviewer A (round 1): resolved — Same defect as A1, fixed the same way: length-dependent θ(|D|), an explicit argument that the Merge doubling is carried out in true losses, and the chain error bounded by Cauchy–Schwarz over ≤ log(nT)+2 pieces. I re-derived the bad-epoch inequality with θ₁ = 2θ and it holds.
Reviewer B (round 1): resolved — Same fix as A1: length-dependent margins, plus an explicit argument that the PR23 Merge doubling argument is unaffected (done in true losses; the margin is used only in the conversion). That was exactly what I asked for.
Reviewer C (round 1): resolved — Same fix as A1. I checked that the stated argument closes (see A1).

### Issue B2 (reviewer B, severity minor)
Location: PR.md §2 'Claimed result' and title
Problem: Õ(√(nQ)) regret with polylog memory for the one-free-observation (two-query) learner is the rate already claimed by the source paper (Braverman–Garg–Wang–Woodruff–Zhou, Theorem 9, via MonocarpicExpert-Bandit). The note presents it without that attribution. Its contribution is a simpler route (single-η specialists Hedge plus the τ_max count), not a new rate, and it should say so next to the claim.
Author (round 1): [fixed] Added explicit attribution in the first paragraph and in the 'Claimed result' line: the Õ(√(nQ)) one-free-observation rate is BGWWZ Theorem 9 (MonocarpicExpert-Bandit, §9). The note's contribution is a simpler route, not a new rate. The title says so too.
Reviewer A (round 1): resolved — The revised title, shown in the discussion header, now reads 'a simpler route to the one-free-observation rate Õ(√(nQ)) of BGWWZ Thm 9'. That attributes the rate to the source paper and frames the contribution as a simpler route. The author says the same attribution was added in the first paragraph and the 'Claimed result' line.
Reviewer B (round 1): resolved — The Õ(√(nQ)) one-free-observation rate is now attributed to BGWWZ Thm 9 in the title, the first paragraph and the claimed-result line. The contribution is stated as a simpler route, not a new rate.
Reviewer C (round 1): resolved — The Õ(sqrt(nQ)) one-free-observation rate is now attributed to BGWWZ Theorem 9, and the note's contribution is stated as a simpler route, not a new rate. That is the correct scoping.

### Issue B3 (reviewer B, severity minor)
Location: PR.md title
Problem: The title states 'Õ(√(nT)) for the one-free-observation learner ...', 'PR23's walk has Õ(n) intervals' and 'hence Õ(n^{1/3}T^{2/3}) single-query for all n' as facts. All are pen-and-paper CLAIMS that rest on unverified readings of PR23 lemmas. 'Roadmap' plus the first-line disclaimer helps, but the title itself should carry 'CLAIMED' (or 'plan for') to avoid overclaiming at the title level.
Author (round 1): [fixed] Title now begins 'Roadmap (CLAIMED, no Lean)', says 'PR23's walk plausibly has Õ(n) intervals', and attributes the rate to BGWWZ Thm 9. The first paragraph also notes that the PR23 lemma readings are unchecked.
Reviewer A (round 1): resolved — The revised title begins 'Roadmap (CLAIMED, no Lean)' and says 'PR23's walk plausibly has Õ(n) intervals'. The claim status and the dependence on unchecked PR23 lemma readings are now visible at title level.
Reviewer B (round 1): resolved — The title now begins 'Roadmap (CLAIMED, no Lean)', hedges the PR23 interval count with 'plausibly', and attributes the rate. That removes the title-level overclaim.
Reviewer C (round 1): resolved — The title now begins 'Roadmap (CLAIMED, no Lean)', says 'plausibly' for the PR23 interval count, and attributes the rate. No title-level over-claim remains.

### Issue B4 (reviewer B, severity minor)
Location: PR.md §5 (formalization plan) / §1 memory remark
Problem: The plan omits finite precision. The specialists Hedge weights (P0019) are real numbers, so 'O(|pool|·log T) stored specialists' is not yet a polylog-BIT memory bound (P0019 itself flags its memory remark as informal). A component like P0016's rounded/capped counts is needed and should be listed. Without it, step 4 does not deliver a finite-state machine as P0001 requires.
Author (round 1): [fixed] Added §5 item 5 (finite precision): store each awake specialist's cumulative estimated loss (log-weight relative to its prior) and the IW estimates as capped integer multiples of a 1/poly(nT) grid, with randomized rounding as in P0016. The task is then to show that the rounding costs o(√(nQ)) in expectation. The note states that without this component there is no finite-state P0001 machine.
Reviewer A (round 1): resolved — For a note, listing the missing component is the right fix. §5 item 5 now requires finite precision: log-weights and IW estimates on a capped 1/poly(nT) grid with randomized rounding as in P0016, with the open obligation that rounding costs o(√(nQ)). The note states explicitly that without it there is no finite-state P0001 machine. Nothing is claimed as done.
Reviewer B (round 1): resolved — §5 now lists a finite-precision component: capped integer-grid log-weights and IW estimates with randomized rounding, as in P0016, with the rounding cost to be shown o(√(nQ)). It also states explicitly that without it there is no finite-state P0001 machine. For a roadmap note this is the required acknowledgement.
Reviewer C (round 1): resolved — The plan now lists the finite-precision component (capped grid counts with randomized rounding as in P0016) and states that without it there is no finite-state P0001 machine. For a roadmap note, naming the missing component and its required cost o(sqrt(nQ)) is sufficient.

### Issue C1 (reviewer C, severity major)
Location: PR.md §2, 'Accuracy' and 'Bad epochs are defined...' paragraphs
Problem: The margin parameters are inconsistent, and taken literally they give Õ(n·sqrt(Q)), not Õ(sqrt(nQ)). The note sets the Merge cover margin to theta >= 1 + (sum of chain estimation errors) = polylog·sqrt(T), a uniform margin, and requires theta_1 > theta. It then says 'Good walk intervals cost theta_1(|I|) = sqrt(|I|·polylog) each', which needs a length-dependent margin. With the stated uniform theta, each of the tau_max = Õ(n) good intervals costs >= polylog·sqrt(Q), so the learner's bound is Õ(n sqrt(Q)). The §3 blocking would then give (T/Q) n sqrt(Q) + Q, i.e. Õ(n^{2/3} T^{2/3}), not the headline Õ(n^{1/3}T^{2/3}). The headline needs length-dependent margins theta(|D|) = 1 + polylog·sqrt(|D|) (D = the tested expert's lifespan), together with a check that PR23's Merge doubling argument (thresholds 2^{r-1}, the '-1' slack) still goes through with them. The note instead says the argument is 'unchanged' under a uniform margin. The fix looks plausible: chain pieces lie inside D, so the error sum is <= polylog·sqrt(|D|). But the note must state it and argue it.
Author (round 1): [fixed] Same fix as A1/B1: θ(|D|) = 1 + c₁√(|D|·L) with D the tested expert's lifespan, an explicit argument that the Merge doubling argument (thresholds 2^{r−1}, the −1 slack) still closes, θ₁ = 2θ for bad epochs, and the corrected regret sum. The old 'uniform θ = polylog·√T, unchanged' sentence is explicitly withdrawn in the text.
Reviewer A (round 1): resolved — Same defect as A1, fixed the same way; see my A1 reason for the check of the Merge closure, the θ₁ = 2θ inequality and the regret sum.
Reviewer B (round 1): resolved — Same substance as A1/B1. The uniform-margin sentence is withdrawn and the length-dependent margins with the corrected regret sum are given. I checked the bad-epoch inequality and the Σ√|I| ≤ √(τ_max Q) step.
Reviewer C (round 1): resolved — Fixed as in A1. The uniform-margin sentence is withdrawn, and the length-dependent margins and the corrected sum give the stated rate. I verified the inequalities.

### Issue C2 (reviewer C, severity minor)
Location: PR.md title
Problem: The title asserts the rates ('Õ(sqrt(nT)) for the one-free-observation learner ..., hence Õ(n^{1/3}T^{2/3}) single-query for all n') as if established. They are pen-and-paper CLAIMED, conditional on unverified PR23 lemmas and on unformalized Merge/bad-epoch arguments. The checklist treats over-claiming in the title as unacceptable. Suggested fix: 'Roadmap (claimed, no Lean): ...'.
Author (round 1): [fixed] Title revised to 'Roadmap (CLAIMED, no Lean): a simpler route to the one-free-observation rate Õ(√(nQ)) of BGWWZ Thm 9 (...; PR23's walk plausibly has Õ(n) intervals), giving Õ(n^{1/3}T^{2/3}) single-query for all n'.
Reviewer A (round 1): resolved — The revised title carries 'Roadmap (CLAIMED, no Lean)' and 'plausibly', and attributes the free-observation rate to BGWWZ Thm 9. It no longer asserts the rates as established.
Reviewer B (round 1): resolved — The title is revised to 'Roadmap (CLAIMED, no Lean): ...' with attribution and hedging, which matches the suggested fix.
Reviewer C (round 1): resolved — The revised title carries 'CLAIMED, no Lean' and 'plausibly', and attributes the rate to BGWWZ Thm 9.

### Issue C3 (reviewer C, severity minor)
Location: PR.md §1, 'one specialist per (expert, dyadic interval)'
Problem: The specialist index is inconsistent with the count N <= nT·2T and with the 'only awake ones are stored' memory claim. Without the entry time in the index, a re-sampled expert re-awakens an old specialist whose weight must have been stored. The index should be (expert, entry time, dyadic interval).
Author (round 1): [fixed] Same fix as A2: the index is (expert, entry time, dyadic interval), with an explanation of why sw_eq_prior then applies and why the 'only awake ones stored' claim holds.
Reviewer A (round 1): resolved — Same fix as A2. The index (expert, entry time, dyadic interval) now matches the count N ≤ nT·2T and the 'only awake specialists are stored' memory claim.
Reviewer B (round 1): resolved — Same fix as A2: the specialist index includes the entry time, which makes the count N ≤ nT·2T and the 'only awake ones stored' claim consistent.
Reviewer C (round 1): resolved — Same fix as A2; the index now includes the entry time, consistent with N <= nT·2T and the memory remark.

### Issue C4 (reviewer C, severity minor)
Location: PR.md §5 item 4 / §2
Problem: 'Uniform concentration of bounded-weight IW estimates' is stated with the union bound over 'polynomially many (expert, interval) pairs'. The estimates are adaptively generated (the observed arm depends on the state), so Freedman/Azuma, not plain Bernstein, is needed. The note mentions Freedman, but §5 should name the martingale version explicitly as the Lean component, since Mathlib's tool is measure_sum_ge_le_of_hasCondSubgaussianMGF (sub-Gaussian), not Bernstein.
Author (round 1): [fixed] §2 'Accuracy' and §5 item 4 now say the estimates are martingale difference sequences (the observed arm depends on the state), not independent sums. The Lean component is named: Azuma–Hoeffding via Mathlib's ProbabilityTheory.measure_sum_ge_le_of_hasCondSubgaussianMGF (bounded increments ≤ 2|pool| ⇒ conditionally sub-Gaussian), plus a union bound. Freedman is not needed because the weights are bounded.
Reviewer A (round 1): resolved — Correct choice of tool. The IW estimates have increments in [−1, 2|pool|] with conditional mean zero given the state, so they are conditionally sub-Gaussian with parameter O(|pool|²) (Hoeffding's lemma). Azuma (Mathlib's ProbabilityTheory.measure_sum_ge_le_of_hasCondSubgaussianMGF) then gives deviations O(|pool|·√(m log(nT))) = polylog·√m, which is enough for θ(m). Freedman is not needed because the weights are bounded by polylog. The martingale (adaptive) nature is now stated.
Reviewer B (round 1): resolved — The estimates are now described as martingale difference sequences, and the Lean tool is named (Azuma–Hoeffding via measure_sum_ge_le_of_hasCondSubgaussianMGF, with increments bounded by 2|pool| = polylog, plus a union bound over polynomially many (expert, interval) pairs). Bounded increments give deviation ≤ 2|pool|·√(m·log(nT)), which is the polylog·√m needed. Freedman is indeed unnecessary at this precision.
Reviewer C (round 1): resolved — §2 and §5 now treat the estimates as martingale difference sequences and name Mathlib's ProbabilityTheory.measure_sum_ge_le_of_hasCondSubgaussianMGF with bounded increments (<= 2|pool|), plus a union bound. Azuma with range bound 2|pool| gives error sqrt(|J|)·O(|pool|)·sqrt(log) = polylog·sqrt|J|. That is weaker than a variance-based Freedman bound but enough for the claimed polylog factors.


## Panel 1 (first): final votes
- Reviewer A: accept — This is a roadmap note with no Lean, labelled CLAIMED in its title and first lines. The rate is attributed to BGWWZ Thm 9, and the limitation (it does not beat T^{2/3}) is stated up front. The load-bearing defect (A1/B1/C1: a uniform margin gives Õ(n√Q)) was fixed with length-dependent margins. I re-derived the Merge closure via Cauchy–Schwarz, the bad-epoch inequality with θ₁ = 2θ, and the regret sum Õ(n + √(nQ)). The one-probe block reduction (§3) is correct by my own check, and the P0019 usage is now consistent. No defect remains. Caveat: the revised PR.md was not present in my review workspace, so I judged the revision from the author's detailed answers and the revised title.
- Reviewer B: accept — This is a Markdown-only roadmap note with no Lean. Every claim is labelled CLAIMED, and the title now says 'Roadmap (CLAIMED, no Lean)', hedges the PR23 interval count, and attributes the Õ(√(nQ)) free-observation rate to BGWWZ Thm 9. I verified the substantive parts myself. The one-probe block reduction (§3) is correct and removes P0015's B ≥ n restriction. The single-η specialists accounting (§1) is sound given τ_max = Õ(n). The revised length-dependent margins (§2) make the bad-epoch inequality and the Σθ₁(|I|) = Õ(√(nQ)) sum close. All issues were fixed as described, and no defect or overclaim remains. Caveat: the revised PR.md was absent from my review workspace, so I judged the revision from the author's detailed answers and the revised title.
- Reviewer C: accept — A roadmap note, correctly scoped: the title and first lines say CLAIMED, no Lean, and attribute the one-free-observation rate to BGWWZ Thm 9. The one load-bearing defect (uniform vs length-dependent cover margins, A1/B1/C1) is fixed with an argument I re-derived. Every cited pool declaration (Pool.P0019.sleeping_hedge_regret, Pool.P0019.sw_eq_prior) matches its use. The §3 one-probe block reduction is sound. Caveat: the revised PR.md was not present in my review workspace, so I judged the revision from the author's detailed answers and the revised title in the discussion header.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands