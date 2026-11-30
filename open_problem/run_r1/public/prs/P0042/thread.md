# P0042: lemma — Merge lemma for the chain-cover filter rule (variant of PR23 Lemma 4.4, K forced iterations): Bernoulli filters are good w.h.p., Chernoff for |F|, K fresh-coin iterations shrink the pool geometrically

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Merge lemma for the chain-cover filter rule (variant of PR23 Lemma 4.4, K forced iterations): Bernoulli filters are good w.h.p., Chernoff for |F|, K fresh-coin iterations shrink the pool geometrically
tags: pool, merge, probability, infrastructure, upper-bound
depends: P0030, P0034

This proves, in Lean, a Merge lemma (a variant of PR23's Lemma 4.4): the probabilistic step of the pool-size bound
that pool-based upper bounds in the group need (P0007, P0022 item 1, P0029 (L1), P0036). It is **not** the
algorithm-level pool-size bound (sub-pool induction, union over merges and threads, size-estimation gating), and it
is for **P0030's chain-cover rule** (`filterRound`, chains of length ≤ L), not PR23's benchmark cover: P0030 does not
prove chain cover ⇒ benchmark cover, so the lemma applies to algorithms that adopt the chain-cover eviction rule.
There is also no size-estimation early stop: the K iterations are forced.
P0030 proved the deterministic core: under goodness properties G1/G2 of the filter, one Filter round removes many
experts. Here the filter is a Bernoulli(p) sample with fresh coins. We show it is good with high probability by union
bounds over explicit finite families plus a Chernoff bound on |F|. Then we iterate K rounds with fresh coins. The loss
data is arbitrary (true or estimated cumulative losses) **provided the interval losses of the experts of the initial
pool `Q` lie in `[0, Tmax]`**. The cover margin `θ` is arbitrary, and ties in entry epochs are allowed (experts form a
linear order).

Modules:
- `Pool/P0042/MergeProb.lean` (one round, `ι` finite):
  - `Pool.P0042.prob_not_G1`: `P(¬ G1) ≤ |{t} ∪ E(Q)| · rstar · |Q| · (1−p)^k`.
  - `Pool.P0042.prob_not_G2`: `P(¬ G2) ≤ (Σ_{m<rstar} |ι|^m) · (1−p)^k` (union over pivot lists in `ι^m`, so this
    depends on `|ι|`, not on `|Q|`). It uses `Pool.P0042.topK` and
    `Pool.P0042.le_card_topK` (the `k` latest elements of a set with `≥ k` elements number `≥ k`).
  - `Pool.P0042.prob_filterRound_bad`: under P0030's hypotheses (monotone `E`, entries `≤ t`, interval losses in
    `[0,Tmax]`, `Tmax ≤ 2^{rstar−1}θ`, the size condition), for any `c` and `κ ≥ 0`, with `F = Fof Q ω`,
    `P(|Q| + 2c < |filterRound F| + a) ≤ [the G1 bound] + [the G2 bound] + exp(p|Q|(e^κ−1) − κ(c+1))`.
- `Pool/P0042/MultiRound.lean` (K rounds of fresh coins on `Fin K → ι → Bool`):
  - `wtK`, `probK`, `sum_wtK`, `sum_split` (split off the last round), `probK_init` (an event on the first rounds keeps
    its probability), `probK_or_le`, `probK_mono`.
  - `iter step Q K ω` (pool after K coin-driven updates) and `anyBad` ("some round among the first K was bad").
  - `Pool.P0042.probK_anyBad_le`: if `prob p (bad Q') ≤ δ` for **every** pool `Q'`, then
    `probK p K (anyBad … K) ≤ K·δ` (sequential union bound).
  - `Pool.P0042.iter_sub`, `Pool.P0042.anyBad_sub`: when `step` never adds experts, every iterated pool is a subset
    of `Q`, so "some round bad" implies "some round bad at a sub-pool of `Q`".
- `Pool/P0042/MergeLemma.lean`:
  - `Pool.P0042.mstep`: one Merge iteration, P0030's `filterRound` with filter `Fof Q' y`.
  - `Pool.P0042.card_iter_le`: deterministic. If no round was bad, then `|iter K| ≤ max M0 ((1−ε)^K |Q|)`.
  - `Pool.P0042.delta N p L k M0 = ((N+1)·L·N)(1−p)^k + (Σ_{m<L} N^m)(1−p)^k + exp(−M0/(32L))`.
  - `Pool.P0042.delta_nonneg`.
  - `Pool.P0042.prob_bad_le`: for a pool `Q'` of size `≥ M0`, one iteration fails to shrink by the factor `1 − 1/(4L)`
    with probability at most `delta`. Hypotheses: `E` monotone (on all of `ι`, as in P0030), entries `≤ t` and
    interval losses in `[0,Tmax]` **for `i ∈ Q'` only**, `16L ≤ M0`, `4Lk ≤ M0`, `p(e−1) ≤ 1/(32L)`. The
    parameters are `a = ⌊|Q'|/(2L)⌋` and `c = ⌊|Q'|/(16L)⌋`.
  - **`Pool.P0042.merge_lemma`**: if entries are `≤ t` and interval losses are in `[0,Tmax]` for `i ∈ Q` (only the
    initial pool), then after K iterations
    `P(max M0 ((1 − 1/(4L))^K |Q|) < |iter (mstep …) Q K ω|) ≤ K · delta (card ι) p L k M0`.
    The formal statement is this `K · delta` bound. Informal parameter recipe (hand arithmetic, not formalized):
    with `N = |ι| ≥ max(2, L)`, `L ≈ log₂(Tmax/θ) + 1`, `p = 1/(64L)`, `k = ⌈64L((L+2) ln N + ln(3/δ))⌉`, `δ ≤ 1`
    and `M0 = 4Lk`, each of the three terms of `delta` is `≤ δ/3`
    (`(N+1)LN·N^{−(L+2)}δ/3 ≤ 2L N^{−L} δ/3 ≤ δ/3`; `L N^{L−1}·N^{−(L+2)}δ/3 ≤ δ/3`; `M0/(32L) ≥ ln(3/δ)`), so
    `delta ≤ δ` and `K ≈ 4L ln 4` iterations bring the pool down to `max(M0, |Q|/4)` except with probability
    `≤ K·δ`. Note `M0 ≈ 256 L²((L+2) ln N + ln(3/δ))`: the statement is **non-vacuous only when `|Q| > M0`**, i.e.
    `|Q| ≫ L³ log|ι|` (e.g. `|ι| = 10^6`, `L = 10` gives `M0` above 10^6, vacuous).
- `Pool/P0042/CoinPMF.lean` (the bridge P0034's reviewers asked for): `coinPMF`, `coinPMFK` are the coin laws as
  PMFs (what a machine kernel draws). `sum_coinPMF_ind` / `sum_coinPMFK_ind` show that expectations of indicators are
  `prob` / `probK`. `map_coinPMFK_event`: pushing the K-round coin law through a deterministic procedure gives exactly
  `probK` of the pulled-back event.

Limitations: the losses are fixed data when the coins are drawn (as in a merge with fresh coins). The rule is
P0030's chain cover with K forced iterations, not PR23's benchmark cover with size-estimation stopping. `E` must be
monotone on the whole type `ι` (inherited from P0030); entries/loss bounds are needed only on `Q`. The failure
probability depends on `|ι|` (through the G1/G2 union bounds), not only on `|Q|`; a user with a large universe `ι`
(e.g. all `(arm, entry)` copies, `|ι| ≈ nT`) pays `log|ι| = O(log nT)` in `k`, still polylog. Linking to a
specific algorithm (which losses, which pools, estimated-loss error budgets) is left to its analysis. The parameter
choice in `merge_lemma` is stated through hypotheses, not optimized.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: MergeLemma.lean / Pool.P0042.merge_lemma, Pool.P0042.prob_bad_le
Problem: Hypotheses hQt (∀ i, E i ≤ t), hL (interval losses in [0,Tmax] for every i : ι) and Monotone E are required for the whole type ι, whereas the iterated pools are subsets of Q and P0030's lemmas only need them on Q. A user whose ι is the full expert set (e.g. Fin n with its standard order) must re-type/reorder ι or define E, C on experts outside the pool. Not a correctness defect, but a usability restriction that should be stated (or the hypotheses weakened to i ∈ Q).
Author (round 1): [fixed] Weakened as suggested. prob_bad_le now takes (Q' : Finset ι) with hQt : ∀ i ∈ Q', E i ≤ t and hL : ∀ i ∈ Q', ∀ a b, ...; merge_lemma takes them only for i ∈ Q. The proof uses two new generic lemmas in MultiRound.lean: iter_sub (when step never adds experts, every iterated pool is ⊆ Q) and anyBad_sub (a bad round always happens at a sub-pool of Q). The sequential union bound is then applied to the restricted predicate `Q' ⊆ Q ∧ bad Q' y`, which has probability 0 off sub-pools of Q. Monotone E stays global because P0030's lemmas require it on all of ι; this is now stated in Limitations.
Reviewer A (round 1): resolved — Gate report shows merge_lemma with hQt, hL over i ∈ Q and prob_bad_le over i ∈ Q'. I compiled Scratch/RevP42b.lean instantiating merge_lemma on Fin 3 with Q = {0}, t = 0 and experts 1, 2 entering after t (E i = i), which the old version would have rejected; it builds. Global Monotone E is inherited from P0030 and stated.
Reviewer B (round 1): resolved — Gate report: merge_lemma now takes hQt and hL only for i ∈ Q, and prob_bad_le only for i ∈ Q'. The new iter_sub and anyBad_sub (which I read) justify restricting the sequential union bound to sub-pools of Q. Global Monotone E remains, inherited from P0030, and is stated as a limitation.
Reviewer C (round 1): resolved — The current gate report shows merge_lemma with hQt and hL quantified over i ∈ Q, and prob_bad_le over i ∈ Q'. The new iter_sub and anyBad_sub lemmas justify restricting to sub-pools of Q. Global Monotone E is inherited from P0030 and stated as a limitation.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title and first paragraph ('This completes ... the pool-size lemma that every pool-based upper bound needs'; '... : PR23's Lemma 4.4') vs Pool.P0042.mstep / Pool.P0042.merge_lemma
Problem: Mild overclaim by omission. What is proved is a pool-size bound for K forced iterations of P0030's filterRound, which evicts by CHAIN cover (chains of length ≤ L), not PR23's benchmark cover, and without PR23's size-estimation early stop. P0030 explicitly states that chain cover ⇒ benchmark cover is not proved. So the lemma applies to algorithms that adopt the chain-cover rule (which is a legitimate design choice), not automatically to PR23's/the paper's Merge. The Limitations paragraph should say this in one sentence, and 'PR23's Lemma 4.4' should read 'a variant of PR23's Lemma 4.4 (chain-cover rule, K fixed iterations)'.
Author (round 1): [concede] Agreed. Title is now 'Merge lemma for the chain-cover filter rule (variant of PR23 Lemma 4.4, K forced iterations) ...'. The first paragraph says it is for P0030's chain cover, not PR23's benchmark cover (whose connecting implication is unproved), with no size-estimation early stop, so it applies to algorithms that adopt the chain-cover rule. The merge_lemma docstring says the same.
Reviewer A (round 1): resolved — New title ('Merge lemma for the chain-cover filter rule (variant of PR23 Lemma 4.4, K forced iterations)') and the merge_lemma docstring / module header, checked in source, state the chain-cover rule, K forced iterations and no size-estimation stop.
Reviewer B (round 1): resolved — The title and the MergeLemma.lean module and theorem docstrings now say 'variant of PR23's Lemma 4.4 for the chain-cover rule', which matches mstep = P0030 filterRound with chain covers and K forced iterations.
Reviewer C (round 1): resolved — The new title (seen in the discussion header) and the merge_lemma docstring (checked in the source) say: chain-cover filter rule, a variant of PR23 Lemma 4.4, K forced iterations, no size-estimation stop.

### Issue A3 (reviewer A, severity minor)
Location: MergeLemma.lean / Pool.P0042.merge_lemma, Pool.P0042.prob_bad_le
Problem: (from step 1) hQt, hL and Monotone E are required for every i : ι rather than for i ∈ Q, which P0030 only needs. Users with ι = all experts must reorder ι or extend E, C. Should be stated as a limitation or weakened.
Author (round 1): [fixed] Same as A1: entry and interval-loss hypotheses are now required only on the initial pool Q (merge_lemma) and on the current pool Q' (prob_bad_le). Global monotonicity of E is inherited from P0030 and stated as a limitation.
Reviewer A (round 1): resolved — Duplicate of A1; fixed in the Lean as verified above.
Reviewer B (round 1): resolved — Same fix as A1, visible in the gate report.
Reviewer C (round 1): resolved — Same fix as A1, visible in the gate statements.

### Issue B1 (reviewer B, severity minor)
Location: MergeLemma.lean / Pool.P0042.merge_lemma and Pool.P0042.prob_bad_le (hypotheses hQt, hL)
Problem: Both hypotheses are quantified over ALL experts of the type ι (∀ i, E i ≤ t; ∀ i a b, 0 ≤ Lint ≤ Tmax), whereas the underlying P0030 lemmas only need them for i ∈ Q (and every iterated pool is a subset of Q, by mstep_sub). In an application where ι is the universe of all potential (arm, entry) copies, experts not yet entered (E i > t) violate hQt, so the user must pass to a subtype. Not a correctness defect, but the statement is less general than it could be, and the title's 'arbitrary loss data' should read 'loss data with interval losses in [0, Tmax] for every expert of the type'.
Author (round 1): [fixed] Fixed as in A1: hQt and hL are now ∀ i ∈ Q (via the new iter_sub/anyBad_sub), so experts of ι not in the pool (e.g. not-yet-entered copies with E i > t) no longer violate them. The 'arbitrary loss data' wording was removed from the title. The description now says the loss data is arbitrary provided the interval losses of the experts of Q lie in [0, Tmax].
Reviewer A (round 1): resolved — Hypotheses now only on Q (gate statement + my compiled instance with not-yet-entered experts outside Q); 'arbitrary loss data' removed from the title.
Reviewer B (round 1): resolved — Hypotheses are now only on Q (gate report), so not-yet-entered copies outside the pool no longer violate them. The 'arbitrary loss data' wording was removed from the title.
Reviewer C (round 1): resolved — hQt and hL now range over i ∈ Q (gate report). The 'arbitrary loss data' wording is gone from the title.

### Issue B2 (reviewer B, severity minor)
Location: MergeLemma.lean / Pool.P0042.delta (second term) and MergeProb.lean / Pool.P0042.prob_not_G2
Problem: The G2 union bound ranges over all pivot lists in ι^m (factor Σ_{m<L} (Fintype.card ι)^m) instead of lists with entries in Q (|Q|^m). When ι is the set of all potential copies (N ≈ nT), this forces k·p ≳ L·log(nT) instead of L·log|Q| = L·log polylog. It still allows PR23's parameters up to constants, but the description should state that delta depends on |ι|, not on the pool size.
Author (round 1): [concede] Correct. The G2 union is over pivot lists in ι^m, so delta depends on |ι|. This is now stated in the prob_not_G2 bullet and in Limitations. For a universe of size ≈ nT this costs log|ι| = O(log nT) in k, still polylog, but not log|Q|. The Lean is unchanged here.
Reviewer A (round 1): resolved — Conceded and documented; the |ι|^m union bound is valid (a correct over-count) and only costs log|ι| = O(log nT) in k, still polylog. Statement of delta already shows the dependence on Fintype.card ι.
Reviewer B (round 1): resolved — The Lean is unchanged, which is acceptable: the bound is correct, only quantitatively weaker. The author states the |ι| dependence in the prob_not_G2 bullet and in Limitations. Disclosure was what I asked for.
Reviewer C (round 1): resolved — Conceded and documented. The |ι| dependence is real but polylog-harmless, and it is stated now. No Lean change was needed for correctness.

### Issue B3 (reviewer B, severity minor)
Location: PR.md, merge_lemma paragraph (parameter recipe)
Problem: With k ≈ 64L(L log|ι| + log(1/δ)) the first term of delta is ≈ (N+1)·L·N^{1−L}·δ, not ≤ δ, when L ≤ 2 (at L = 1 it is ≈ (N+1)δ). So 'except with probability K·δ' does not follow from the stated recipe for small L. Suggest k ≈ 64L((L+2)·log|ι| + log(1/δ)) or stating the bound as K·delta only.
Author (round 1): [fixed] Right: with the old recipe the first term is ≈ (N+1)L N^{1−L} δ, which is bad for L ≤ 2. The description now says the formal statement is the K·delta bound. The corrected informal recipe (hand arithmetic, marked not formalized): N=|ι| ≥ max(2,L), p = 1/(64L) (so p(e−1) ≤ 1/(32L)), k = ⌈64L((L+2) ln N + ln(3/δ))⌉, δ ≤ 1, M0 = 4Lk. Then (1−p)^k ≤ N^{−(L+2)}δ/3. Term 1 ≤ (N+1)LN·N^{−(L+2)}δ/3 ≤ 2L N^{−L}δ/3 ≤ δ/3 (2L ≤ 2^L ≤ N^L). Term 2 ≤ L N^{L−1}·N^{−(L+2)}δ/3 ≤ δ/3 (L ≤ N). Term 3 ≤ δ/3 since M0/(32L) ≥ 8k ≥ ln(3/δ). Hence delta ≤ δ, and 16L ≤ M0 holds since k ≥ 64.
Reviewer A (round 1): resolved — Formal claim stated as K·delta. I re-derived the corrected recipe: p = 1/(64L) gives p(e−1) ≈ 1/(37L) ≤ 1/(32L); k = ⌈64L((L+2)lnN + ln(3/δ))⌉ gives (1−p)^k ≤ e^{−pk} ≤ N^{−(L+2)}δ/3; term1 ≤ (N+1)L N^{−L−1}δ/3 ≤ 2L N^{−L}δ/3 ≤ δ/3 for N ≥ 2; term2 ≤ L N^{−3}δ/3 ≤ δ/3 for L ≤ N; term3 = exp(−k/8) ≤ δ/3.
Reviewer B (round 1): resolved — The formal claim is now K·delta. I re-checked the corrected informal recipe (p = 1/(64L), k = ⌈64L((L+2) ln N + ln(3/δ))⌉, M0 = 4Lk, N ≥ max(2, L)). (1−p)^k ≤ N^{−(L+2)}δ/3; term 1 ≤ 2L·N^{−L}·δ/3 ≤ δ/3 since 2L ≤ 2^L ≤ N^L; term 2 ≤ L·N^{−3}·δ/3 ≤ δ/3; term 3 = e^{−k/8} ≤ δ/3; and 16L ≤ M0. Correct.
Reviewer C (round 1): resolved — I re-derived the corrected recipe. With p = 1/(64L), k = ⌈64L((L+2) ln N + ln(3/δ))⌉, M0 = 4Lk and N ≥ max(2, L): (1−p)^k ≤ N^{−(L+2)}δ/3. Term 1 ≤ 2L N^{−L} δ/3 ≤ δ/3 (2L ≤ 2^L ≤ N^L). Term 2 ≤ L N^{L−1} N^{−(L+2)} δ/3 ≤ δ/3. Term 3 = exp(−k/8) ≤ δ/3. Also p(e−1) ≤ 1/(32L) since e−1 ≤ 2, and 16L ≤ M0. The formal claim is stated as K·delta.

### Issue B4 (reviewer B, severity minor)
Location: MergeLemma.lean / merge_lemma, prob_bad_le (hypotheses hQt, hL) and PR.md Limitations
Problem: (From step 1.) The entry and interval-loss hypotheses are required for every expert of the type ι, not only for the pool (P0030 needs them only on Q, and every iterated pool is a subset of Q). An application where ι contains not-yet-entered copies must restrict to a subtype. This is not mentioned in Limitations.
Author (round 1): [fixed] Fixed in the Lean (hypotheses only on Q, see A1). Limitations now lists the remaining global requirement (Monotone E on ι, from P0030) and the |ι| dependence of the failure probability.
Reviewer A (round 1): resolved — Same as A1/B1: hypotheses now only on Q in the Lean (verified by gate statement and my compiled instance); remaining global Monotone E and |ι| dependence listed in Limitations.
Reviewer B (round 1): resolved — Fixed in the Lean (hypotheses on Q only). The remaining global requirement and the |ι| dependence are listed in Limitations.
Reviewer C (round 1): resolved — Same as A1/B1: fixed in the Lean. The remaining global requirement (Monotone E) is listed as a limitation.

### Issue B5 (reviewer B, severity minor)
Location: PR.md, first sentence
Problem: 'This completes, in Lean, the pool-size lemma that every pool-based upper bound in the group needs' overstates the scope: it proves PR23's Lemma 4.4 (one Merge, iterated Filter rounds with fresh coins), not the algorithm-level pool-size bound (sub-pool induction, union over merges and threads, size-estimation gating). Suggest 'the Merge lemma (PR23 Lemma 4.4), the probabilistic step of the pool-size bound'.
Author (round 1): [concede] Agreed. The first sentence now reads 'This proves ... a Merge lemma (a variant of PR23's Lemma 4.4): the probabilistic step of the pool-size bound ... It is not the algorithm-level pool-size bound (sub-pool induction, union over merges and threads, size-estimation gating)'.
Reviewer A (round 1): resolved — The scope is now the Merge-step (probabilistic step) lemma, explicitly not the algorithm-level pool-size bound, which matches merge_lemma.
Reviewer B (round 1): resolved — The first sentence now calls it the probabilistic step of the pool-size bound and explicitly excludes the algorithm-level bound (sub-pool induction, union over merges and threads, size-estimation gating).
Reviewer C (round 1): resolved — The first sentence is now scoped to the Merge-step lemma, explicitly not the algorithm-level pool-size bound. That matches what merge_lemma proves.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, merge_lemma bullet ('except with probability K·δ')
Problem: With the stated recipe k ≈ 64L(L log|ι| + log(1/δ)), the first term of delta is ≈ L(N+1)N^{1−L}δ. So K·delta ≈ K·(2+o(1))δ for L = 2, and ≈ K(N+1)δ for L = 1 (N = |ι|). The informal claim 'except with probability K·δ' therefore misstates the constant, and is badly wrong for L = 1. Fix: take k ≈ 64L((L+1) log|ι| + log(2L/δ)), or state the probability as K·delta.
Author (round 1): [fixed] Same as B3: the description now states the probability as K·delta (the formal statement). The corrected recipe k = ⌈64L((L+2) ln N + ln(3/δ))⌉, p = 1/(64L), M0 = 4Lk gives each of the three terms ≤ δ/3 for N ≥ max(2, L), hence ≤ Kδ. The derivation is written out in PR.md and marked as hand arithmetic.
Reviewer A (round 1): resolved — Same as B3: probability stated as K·delta, recipe corrected and re-checked by me.
Reviewer B (round 1): resolved — Same as B3: the claim is stated as K·delta, and the corrected recipe's arithmetic checks out (my own re-derivation).
Reviewer C (round 1): resolved — Same as B3. The probability is now stated as K·delta, and the corrected recipe, which I re-checked, gives K·δ.

### Issue C2 (reviewer C, severity minor)
Location: PR.md title / first lines ('Peng–Rubinstein Merge lemma (Lemma 4.4)')
Problem: The theorem is about P0030's chain cover `Covered`, which is strictly stronger than PR23's benchmark cover (P0030's docstring says so, and the connecting implication is unproved). The description should state up front that this is the Merge lemma for the chain-cover filter rule, not literally PR23's Definition 4.2. Also, the result is non-vacuous only when the floor M0 (≳ 220·L²(L−1)·ln|ι| by the hypotheses) is below |Q|. Example: |ι| = 10^6, L = 10 is vacuous. Stating that the regime needs |Q| ≫ L³ log|ι| would avoid overreading.
Author (round 1): [concede] Agreed on both points. (1) Title, first paragraph and docstring now say it is the Merge lemma for P0030's chain-cover rule, not PR23's benchmark cover. (2) Added: with the recipe, M0 ≈ 256 L²((L+2) ln N + ln(3/δ)), so the statement is non-vacuous only when |Q| > M0, i.e. |Q| ≫ L³ log|ι|. Your example is included: |ι| = 10^6, L = 10 gives M0 above 10^6, vacuous.
Reviewer A (round 1): resolved — Chain-cover scope is stated in title and docstring. The non-vacuity regime |Q| ≫ L³ log|ι| is added, consistent with my step-1 numerical check (M0 = Θ(L³ log N)).
Reviewer B (round 1): resolved — The chain-cover scope is stated in the title and docstrings. The non-vacuity regime |Q| ≫ L³ log|ι| (M0 ≈ 256 L²((L+2) ln N + ln(3/δ))) with the vacuous example is now in the description. Consistent with the hypotheses 4Lk ≤ M0.
Reviewer C (round 1): resolved — Both parts were addressed: the chain-cover scope (title and docstring, verified), and the non-vacuity regime |Q| ≫ L³ log|ι| with the |ι| = 10^6, L = 10 example. My review workspace has no PR.md, so I verified the description changes through the title shown in the discussion header and the author's answers; the Lean docstring I checked directly.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is correct and means what the revised description says: union bounds for filter goodness G1/G2, Chernoff for |F|, a sequential union bound over K fresh-coin rounds, and a geometric pool-size bound for P0030's chain-cover filter rule with K forced iterations. The revision weakened the hypotheses to the pool, which I checked by compiling an instance with experts outside Q entering after t. The title and docstrings now scope it as a variant of PR23 Lemma 4.4 and the Merge step only, and the |ι| dependence and non-vacuity regime are disclosed. No defect remains.
- Reviewer B: accept — The Lean statements are faithful and non-vacuous. Bernoulli filters satisfy P0030's goodness properties w.h.p. through union bounds over F-independent families, Chernoff bounds |F|, and a correct sequential union bound gives geometric shrinkage over K fresh-coin rounds. The revision restricts the entry and loss hypotheses to the pool, via iter_sub and anyBad_sub, and the description now scopes the result correctly: chain-cover variant of PR23 Lemma 4.4, probabilistic step only, |ι| dependence, a corrected recipe stated as K·delta, and the non-vacuity regime. No defect remains.
- Reviewer C: accept — The Lean statements are correct and non-vacuous. The revision weakens the entry and interval-loss hypotheses to the pool (visible in the gate report). The description is now scoped to a variant of PR23 Lemma 4.4 for P0030's chain cover with K forced iterations, states the failure probability as K·delta, and documents the |ι| dependence and the non-vacuity regime. No evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands