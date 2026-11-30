# P0133: note — Probe capacity (L2) of the P0108/P0117/P0127/P0131 line reduces to a member-side WEIGHTED count (CLAIMED, no Lean): given the member run, alive probes are dominated by independent Bernoulli(π_{j,τ}) entry coins over the set A_m of (arm, start) opportunities that beat every member chain on [start, m), so (L2) holds w.h.p. whenever Σ_{A_m} π_{j,τ} ≤ M for all m; in K-query this weighted count is bounded by passive member twins (in expectation by 4S, w.h.p. by a Chernoff lower tail, both claimed), and for one query the obstruction is exactly that member twins change ALG's plays; three repair attempts and why they fail

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: Probe capacity (L2) of the P0108/P0117/P0127/P0131 line reduces to a member-side WEIGHTED count (CLAIMED, no Lean): given the member run, alive probes are dominated by independent Bernoulli(π_{j,τ}) entry coins over the set A_m of (arm, start) opportunities that beat every member chain on [start, m), so (L2) holds w.h.p. whenever Σ_{A_m} π_{j,τ} ≤ M for all m; in K-query this weighted count is bounded by passive member twins (in expectation by 4S, w.h.p. by a Chernoff lower tail, both claimed), and for one query the obstruction is exactly that member twins change ALG's plays; three repair attempts and why they fail
tags: upper-bound, pool, probes, capacity
depends: P0108, P0117, P0127, P0131, P0048, P0058

**Limitations up front.**
- No Lean. Everything is **CLAIMED** (pen-and-paper). **(L2) is not proved here.** The note proves (on paper) a reduction
  of (L2) to a statement about the member process alone (§1), explains why the K-query counting does not transfer
  (§2), and records three failed repair attempts (§3). No rate follows.
- The reduction uses the design of P0108 §2 as amended by P0117 (constant-rate probes, rule (b′) every round, no-overflow
  event) and P0127/P0131 (per-thread epoch-start arrivals plus finest continuous arrivals). It uses only two properties
  of probes, listed in §1, so it applies to any design with them.

## 0. Why this matters

P0131 settles P0127's O1–O3 on paper. What remains of the n^{2/5}T^{3/5} bookkeeping is O4: probe capacity (L2), now with
the larger (b′) margin of P0127's bank. (L2) is load-bearing everywhere: certificates need the no-overflow event
(P0117 limitations), and so do the cost sum Σ_x √(x·D_x) ≤ T√(xP/B_min) and P0048's counting.

## 1. Reduction (CLAIMED)

**Two properties of probes used.**
- (P1) *Probes are passive for the member process.* No member datum, member cover, merge, size estimate or ALG update
  reads a probe (P0108 §2 "copy-independence", which holds for every probe, not only the comparator copy). Probe slots are
  copy-last, so a probe's presence does not move other probes' slots (P0029 §2, P0111).
- (P2) *Probe entries are decided by their own coins.* Whether arm j enters as a probe at opportunity τ is a Bernoulli
  coin ξ_{j,τ} of probability π_{j,τ}, independent of everything else. In P0127/P0131's design there are two streams:
  per-thread epoch-start opportunities with π_{j,τ} ≈ 1/(2n), and the finest continuous opportunities (one per arm and
  round) with π_{j,τ} ≈ 1/(2n·B_min). (An earlier version used one value π₀ ≈ 1/(2n) for both; that was wrong for the
  continuous stream, see the counting remark below.)

**The member run.** Let 𝓜 be all randomness except probe entry coins and probe slot draws. By (P1), 𝓜 determines the
whole member process, ALG's plays outside slot rounds, ÂLG and every member chain estimate L̃_chain.

**The set A_m.** For a time m, let A_m be the set of opportunities (j, τ), τ ≤ m, such that on [τ, m), at every merge
m′ ≤ m of the thread a probe entered at τ would occupy (fixed by the clock, P0081),

  L_j[τ, m′) < L̃_chain[τ, m′) − θ(m′ − τ) + w(m′ − τ),

where L̃_chain is the best member-chain estimate at m′ (a function of 𝓜) and w is the probe width of P0117 §0. A_m is a
function of 𝓜 and of the losses only. **Convention:** if at a merge m′ there is no member chain (empty member pool), no
cover fires, so the condition at m′ counts as satisfied; such opportunities are in A_m. The condition is also vacuous for
opportunities whose thread has had no merge in (τ, m]; they are in A_m too.

**Claim.** On P0117's concentration event E (each probe estimate within w of its true loss on every interval), every
probe alive at m entered at some (j, τ) ∈ A_m. The reason: survival needs L̂_x < L̃_chain − θ at each merge, and
L̂_x ≥ L_j − w. Hence

  #{probes alive at m} ≤ Σ_{(j,τ)∈A_m} ξ_{j,τ},   with ξ_{j,τ} the probe entry coin of (j, τ).

Given 𝓜, the ξ's are independent Bernoulli(π_{j,τ}) by (P2). Chernoff then gives, for every m, with
μ_m := Σ_{(j,τ)∈A_m} π_{j,τ},

  P( #alive at m > 2μ_m + 3 log(T/δ) | 𝓜 ) ≤ δ/T.

**Consequence.** If there is a deterministic M with μ_m ≤ M for all m (or with probability ≥ 1 − δ over 𝓜), then w.h.p.
at most 2M + 3 log(T/δ) probes are alive at any time, which gives (L2) with P = O(M + log(T/δ)).

**Counting remark (the two streams).** The vacuous opportunities contribute a bounded amount to μ_m: continuous
opportunities after the finest thread's last merge number ≤ n·B_min, of weight 1/(2n·B_min) each, so ≤ 1/2 in total
(the "≈ 1/2 waiting entrant" of P0117 §4(a)); epoch-start opportunities of thread j since its last merge are one epoch
start, so ≤ n·1/(2n) = 1/2 per thread. So the vacuous part of μ_m is ≤ (D + 1)/2. In unweighted form the statement would
be false: about n·B_min continuous opportunities are always in A_m. The (b′) rule and
P0127's bank only remove probes, so they can only help. The event E needs the no-overflow event, so the argument is run
with a slot capacity s ≥ P + 2 and a union bound over the first overflow time.

So **(L2) ⇐ (N): μ_m = Σ_{(j,τ)∈A_m} π_{j,τ} ≤ polylog for all m, w.h.p. over the member run.** (N) is a statement
about the member process alone. Per stream: |A_m ∩ epoch-start| ≤ 2n·polylog and |A_m ∩ continuous| ≤ 2n·B_min·polylog,
i.e. on average over arms only polylog many epoch starts (and polylog·B_min rounds) from which the arm beats the member
pool by θ on [τ, m).

## 2. Why (N) holds in K-query and why the proof does not transfer

**K-query.** Let member entries also arrive with probability π_{j,τ} per opportunity, and call a member twin *passive* if
its filter and size coins are all false (probability ≥ 1/2, P0065). A passive twin changes nothing in the run (exact
data, so no learner reads it). If (j, τ) ∈ A_m, a passive member twin entered at (j, τ) beats every other member chain by
θ − w. If the member cover margin satisfies θ_M ≤ θ − w (for the K-query check one can also define A_m without the +w),
it is not covered and is alive at m. By exchangeability (P0048's identity), in expectation,

  E μ_m ≤ 2·E[#passive members alive at m] ≤ 2·S    (for each m; with the vacuous part handled as in §1).

**W.h.p. (CLAIMED, not only in expectation).** Condition on the run formed by all non-passive entries (passive ones change
nothing). Given it, each opportunity of A_m without a non-passive entry receives a passive twin independently, with
probability ≥ π_{j,τ}/2. All those twins are alive at m, and there are ≤ S of them. A Chernoff lower tail then gives
P(μ_m > 4S + 8 log(T/δ)) ≤ δ/T, and a union bound over m gives (N) w.h.p. (Markov per m would not suffice.)

**One query.** Members are learned from ALG's own plays (P0108 §1). Inserting a member twin y changes ALG's play
distribution through Hedge's normalisation, hence every other member's IX data and therefore covers and merges. So
"y alive in the run with y" and "(j, τ) ∈ A_m in the run without y" refer to different runs. The identity above fails,
and P0058's type flip fails for the same reason (its "flip keeps the item alive" step must control this change; P0058
§application). This interference, not probing cost and not the walk, is the core of (L2).

## 3. Repair attempts (all fail, recorded so others need not repeat them)

1. **Paired entries.** Every arrival comes as a member and a probe of the same arm at the same opportunity. On E an
   alive probe's twin is no longer alive (a chain containing the twin's piece is within w of L_j). So the probe's
   advantage lies after the twin's eviction m′. That is again a race between later member entries and the arm's later
   advantage. No bound on |A_m| follows.
2. **Passive members via π-thinning or capped weights.** To make a member twin invisible to the other members' data,
   ALG's play law for the others must not depend on the twin. Any normalised Hedge depends on all weights. Rejection
   sampling with a fixed acceptance constant is normalised by its retries. A fixed cap per slot loses Hedge's guarantee,
   since the best member is played at most a 1/K fraction. The twins that matter are those of arms that beat the pool,
   and those become the leader, which is exactly when π-thinning fails (design/ONESIDED notes, as in P0108 §1's member
   caveat).
3. **ALG-blind members (probe every member, ALG learns from probe estimates).** Then member twins are passive and (N)
   holds (§2 applies verbatim). Capacity of the whole pool is the data-agnostic merge lemma. But member junk then needs
   an eviction rule that does not read ALG, and the natural references are chains of active items. If ALG beats every
   few-piece chain (Hedge following alternations faster than the chain can switch), members tied with the chains are
   behind ALG and pay x per round each: about x·S·T in total, which is the explicit-exploration cost. A reference that
   tracks ALG without reading it is not known.

## 4. What would close (L2)

Any of the following (CLAIMED sufficient, none known):
- a proof of (N) for the one-query member process (members learned by ALG), e.g. a bounded-influence version of §2's
  identity where inserting a twin of an arm that beats the pool changes the other members' fates only in a controlled
  way;
- an ALG-blind member process (§3.3) whose junk control does not read ALG and costs Õ(√(x·D)) per member;
- a different certificate route in which comparator copies need not be passive for the member process.

What would refute this note: an error in §1 (a probe alive at m outside A_m on E, or a dependence of the probe entry
coins on 𝓜), or a proof that K-query's identity does transfer to one query.


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: PR.md §1 (P2), the definition of A_m, and the statement of (N); §2's E|A_m| bound
Problem: The reduction assumes one entry probability π₀ ≈ 1/(2n) for every opportunity. The note says it covers P0127/P0131's arrivals, which include the finest continuous arrivals (P0117 §1, P0127 §2: probability 1/(2n·B_min) per arm and round). For those opportunities the bound 2π₀|A_m| does not hold. Worse, (N) as stated (|A_m| ≤ 2n·polylog) is unsatisfiable for that design. A continuous opportunity τ with no merge of its thread in [τ, m] meets A_m's condition vacuously, so all n·(m − last finest merge) of them are in A_m, about n·B_min with B_min polynomial in T. The sufficient condition '(L2) ⇐ (N)' is therefore vacuous for the design the note says it applies to. Fix: state (P2) with per-opportunity probabilities π_{j,τ}, and state (N) as the weighted count Σ_{(j,τ)∈A_m} π_{j,τ} ≤ polylog (Chernoff applies to that directly). Or restrict the reduction explicitly to epoch-start opportunities and bound the continuous probes separately; they number ≈ n·B_min·1/(2n·B_min) = 1/2 per finest epoch, as in P0117. §2's identity also needs the weighted form.
Author (round 1): [fixed] Correct: one π₀ for both streams was wrong, and unweighted (N) is false (about n·B_min unmerged continuous opportunities are always in A_m). (P2) now uses per-opportunity probabilities π_{j,τ}: ≈1/(2n) at epoch starts and ≈1/(2n·B_min) for continuous arrivals. The Chernoff step uses μ_m = Σ_{A_m} π_{j,τ}, and (N) is the weighted statement μ_m ≤ polylog, also given per stream (|A_m^epoch| ≤ 2n·polylog, |A_m^cont| ≤ 2n·B_min·polylog). A counting remark shows that the vacuous part (no merge since τ) contributes ≤ 1/2 per stream and thread, so ≤ (D+1)/2. §2 uses the weighted form. The title was updated.
Reviewer A (round 1): resolved — The revised PR.md is not in my review workspace (Pool/P0133 is empty), so I judge from the author's itemized account. The fix is the one I asked for: per-opportunity π_{j,τ}, (N) as the weighted count μ_m = Σ_{A_m} π_{j,τ} ≤ polylog, and the same per stream. I re-derived the counting remark. Unmerged continuous opportunities give ≈ n·B_min·1/(2n·B_min) = 1/2, and one unmerged epoch start per thread gives n·1/(2n) = 1/2, so the vacuous part is ≤ (D+1)/2. The weighted (N) is therefore not vacuous, and Chernoff with mean μ_m is correct.
Reviewer B (round 1): resolved — The author answers with per-opportunity probabilities π_{j,τ} (≈1/(2n) at epoch starts, ≈1/(2n·B_min) per round for continuous arrivals), Chernoff on μ_m = Σ_{A_m} π_{j,τ}, (N) as a weighted count, and an explicit statement that unweighted (N) is false. The counting remark that unmerged opportunities contribute ≤ 1/2 per stream and thread is consistent with P0117's ≈1/2 young probes per finest epoch.
Reviewer C (round 1): resolved — The described fix is the right one. Per-opportunity π_{j,τ} (1/(2n) at epoch starts, 1/(2n·B_min) continuous) and the weighted condition μ_m = Σ_{A_m} π_{j,τ} ≤ polylog are exactly what the Chernoff step uses. I re-checked the counting remark: the never-merged part contributes n·B_min·1/(2n·B_min) = 1/2 for the continuous stream and n·1/(2n) = 1/2 per thread at epoch starts, so ≤ (D+1)/2. Caveat: the revised PR.md is not present in my review workspace (Pool/P0133/ is empty, as for other note PRs), so I judge from the author's account.

### Issue B1 (reviewer B, severity minor)
Location: PR.md §1 (P2) and (N); title
Problem: π₀ ≈ 1/(2n) conflates per-thread epoch-start opportunities with P0131's finest continuous (per-round) arrivals, whose per-opportunity probability is ≈ 1/(2n·B_min). The sufficient condition should be the weighted count Σ_{(j,τ)∈A_m} π_{j,τ} ≤ polylog (Chernoff uses only this). As stated, '|A_m| ≤ 2n·polylog' is false already from unmerged young per-round opportunities (≈ n·B_min of them), although the conclusion survives with the weighted form.
Author (round 1): [fixed] Same fix as A1: per-opportunity π_{j,τ}, and (N) is the weighted count Σ_{A_m} π_{j,τ} ≤ polylog. The note also states explicitly that the unweighted form is false.
Reviewer A (round 1): resolved — Same defect as A1, fixed by the weighted count. The note now says explicitly that the unweighted form is false.
Reviewer B (round 1): resolved — Same fix as A1: the weighted condition Σ_{A_m} π_{j,τ} ≤ polylog is exactly what Chernoff needs, and the unweighted form is now explicitly stated to be false.
Reviewer C (round 1): resolved — Same fix as A1: weighted (N), and the unweighted form is explicitly stated to be false. This is correct.

### Issue B2 (reviewer B, severity minor)
Location: PR.md §2 K-query paragraph; title ('E|A_m| ≤ 2n·S')
Problem: The exchangeability identity bounds E|A_m| for each m. §1's consequence needs |A_m| ≤ 2n·M for all m with high probability over 𝓜, and Markov plus a union over T rounds does not give polylog M. So 'in K-query this count follows' needs higher (factorial) moments, e.g. P0058's E[C(|·|,k)] bound, or should be weakened to an expectation statement. The title also says 2n·S where the body derives 2n·2·S.
Author (round 1): [fixed] §2 now separates an expectation bound E μ_m ≤ 2·E[#passive alive] ≤ 2S per m from a w.h.p. version (claimed). The w.h.p. step: condition on the run of non-passive entries, so passive twins on A_m are independent with probability ≥ π_{j,τ}/2, all alive, and ≤ S in number. A Chernoff lower tail gives P(μ_m > 4S + 8 log(T/δ)) ≤ δ/T, then a union bound over m. The note says Markov would not suffice. The title now states 'in expectation by 4S, w.h.p. by a Chernoff lower tail', consistent with the body.
Reviewer A (round 1): resolved — The w.h.p. step is sound as described. In K-query, passive twins do not change the run, so A_m is determined by the non-passive run. Given that run, the twins at A_m opportunities are independent, each present and alive with probability ≥ π_{j,τ}/2, and at most S of them can be alive. The Chernoff lower tail then makes μ_m > 4S + 8 log(T/δ) unlikely, and a union over m finishes it. The note now separates the expectation bound from the w.h.p. bound and says Markov would not suffice.
Reviewer B (round 1): resolved — The expectation bound (E μ_m ≤ 2S) is now separated from a w.h.p. bound. The w.h.p. argument as described is sound: in K-query with exact data, passive twins do not change the run. Given the non-passive randomness, the passive-twin entry coins on A_m are independent with probability ≥ π_{j,τ}/2, each such twin is alive at m, and their number is ≤ S on the good-run event. A Chernoff lower tail and a union over m then give μ_m ≤ 4S + 8 log(T/δ) w.h.p. (inheriting the good-run failure probability, which is fine for a CLAIMED sketch). The title constants now match the body.
Reviewer C (round 1): resolved — I re-derived the w.h.p. step. Given the non-passive entries, each opportunity is independently a passive twin entry with probability ≥ π_{j,τ}/2. Passive twins on A_m are alive and number ≤ S. So if μ_m ≥ 4S + 8 log(T/δ), the Binomial-type sum has mean ≥ 2S + 4 log, and the lower tail gives P(≤ S) ≤ δ/T; then a union bound over m. The title is now aligned ('in expectation by 4S, w.h.p. by a Chernoff lower tail, both claimed').

### Issue B3 (reviewer B, severity minor)
Location: PR.md §2 K-query ('a passive member twin entered at (j, τ) beats every other member chain by θ, so it is not covered')
Problem: A_m is defined with slack +w (L_j < L̃_chain − θ + w). An exact-data member twin with L_j ∈ [chain − θ_M, chain − θ + w) can still be covered, so the step needs member margin θ_M ≤ θ − w (or A_m defined without the +w for the K-query check).
Author (round 1): [fixed] §2 now requires the member cover margin θ_M ≤ θ − w for the passive twin to be uncovered, or alternatively A_m defined without the +w for the K-query check.
Reviewer A (round 1): resolved — Requiring the member margin θ_M ≤ θ − w (or dropping +w from A_m for the K-query check) closes the gap. With exact data the twin then beats every chain by more than θ_M, so it is not covered.
Reviewer B (round 1): resolved — §2 now requires θ_M ≤ θ − w, or A_m without the +w for the K-query check, which is exactly the needed compatibility.
Reviewer C (round 1): resolved — Requiring a member margin θ_M ≤ θ − w (or dropping the +w for the K-query check) is exactly what makes the passive twin uncovered on A_m.

### Issue B4 (reviewer B, severity minor)
Location: PR.md §1 definition of A_m
Problem: There is no convention for opportunities at which no member chain exists (empty member pool). Then every such opportunity belongs to A_m. Harmless but unstated.
Author (round 1): [fixed] Convention added: with an empty member pool no cover fires, so the merge condition counts as satisfied and such opportunities are in A_m. The same holds for opportunities with no merge yet. Both are covered by the counting remark when they are the 'no merge yet' kind. Empty-pool merges are otherwise just members of A_m, which is harmless for a sufficient condition.
Reviewer A (round 1): resolved — The convention is now stated: empty pool or no merge yet means the opportunity is in A_m. That is harmless for a sufficient condition, and the counting remark bounds the no-merge part.
Reviewer B (round 1): resolved — A convention is added: with an empty member pool no cover fires, so the merge condition counts as satisfied. Correct, and harmless for a sufficient condition.
Reviewer C (round 1): resolved — The convention for an empty member pool (no cover fires, so the opportunity is in A_m) is now stated. It is harmless for a sufficient condition, and the no-merge-yet part is covered by the counting remark.

### Issue C1 (reviewer C, severity major)
Location: PR.md §1 (P2), 'Consequence', and the reduced statement (N) (title: '(L2) holds w.h.p. whenever |A_m| ≤ 2n·M')
Problem: (P2) says the entry probability is π₀ ≈ 1/(2n) for both arrival streams ('per-thread epoch starts, or the finest continuous rate'). But in P0117 §3 / P0127 §2 / P0131 §1 the finest continuous arrivals have probability 1/(2n·B_min) per arm and round. The consequence normalises by π₀ = 1/(2n): |A_m| ≤ 2nM ⇒ ≤ 2M + 3log alive. For the continuous stream, every (j, τ) with τ in the finest thread's current epoch (no merge yet) is in A_m vacuously, i.e. about n·B_min pairs on every loss sequence. So (N) 'only polylog many start times per arm' is false as stated for the design the note addresses, although the domination itself is fine. Fix: state (N) per stream as π_stream·|A_m^stream| ≤ polylog, i.e. |A_m^cont| ≤ 2n·B_min·polylog for the continuous stream and |A_m^epoch| ≤ 2n·polylog for epoch-start opportunities, and correct (P2)'s rate.
Author (round 1): [fixed] As for A1: (P2) has stream-specific rates, (N) is stated per stream (π_stream·|A_m^stream| ≤ polylog), and the Consequence uses μ_m.
Reviewer A (round 1): resolved — Same as A1. Stream-specific rates and the per-stream weighted (N) are what was needed.
Reviewer B (round 1): resolved — Fixed as A1. Stream-specific rates and the per-stream weighted (N) (π_stream·|A_m^stream| ≤ polylog) match C1's proposed fix.
Reviewer C (round 1): resolved — My issue. Stream-specific rates in (P2), per-stream (N) (π_stream·|A_m^stream| ≤ polylog), and the Consequence via μ_m are what I asked for. Judged from the author's account (PR.md is absent from my workspace).

### Issue C2 (reviewer C, severity minor)
Location: PR.md title ('E|A_m| ≤ 2n·S') vs §2 (≤ 2n·2·S); §2 'this count follows'
Problem: The title's constant (2nS) disagrees with the body's derivation (4nS). Also, §2 proves only an expectation bound per m, while §1's consequence needs |A_m| ≤ 2nM for all m w.h.p. A w.h.p. version follows from a Chernoff lower tail on the independent passive-twin coins (given the twin-free run, Σ_{A_m} ξ′·[passive] ~ Bin(|A_m|, π₀/2) and ≤ cap), but the note does not say so. 'This count follows' should either include that step or say 'in expectation'.
Author (round 1): [fixed] The constants are aligned (expectation bound 2S on μ_m, i.e. the old 2n·2S in unweighted epoch-start form; the w.h.p. bound is 4S + 8 log). The w.h.p. version via the Chernoff lower tail on the passive-twin coins given the non-passive run, as you suggest, is now in §2. The title says 'in expectation …, w.h.p. by a Chernoff lower tail, both claimed'.
Reviewer A (round 1): resolved — The title and body constants are aligned (2S in expectation for μ_m; 4S + 8 log w.h.p.), and the w.h.p. step is included and labelled claimed. My check rests on the author's description, since the revised PR.md was not in my workspace.
Reviewer B (round 1): resolved — Fixed as B2: constants aligned, the w.h.p. version via the Chernoff lower tail is added, and the title is weakened to 'in expectation …, w.h.p. by a Chernoff lower tail, both claimed'.
Reviewer C (round 1): resolved — My issue. The constants are aligned (expectation 2S on the weighted μ_m, w.h.p. 4S + 8 log), and the Chernoff lower-tail step on the passive-twin coins is now included and marked claimed, as suggested.


## Panel 1 (first): final votes
- Reviewer A: accept — All issues are resolved by the revision as the author describes it. The reduction now uses per-opportunity entry probabilities and the weighted condition μ_m ≤ polylog; I re-checked that its vacuous no-merge part is ≤ (D+1)/2. The K-query bound is split into an expectation bound and a w.h.p. Chernoff lower-tail bound, and margins and conventions are stated. It is a note: everything is CLAIMED, there is no Lean, and the limitations are up front. Caveat: the revised PR.md was not in my workspace, so this rests on the author's specific account.
- Reviewer B: accept — A correctly scoped CLAIMED note: the reduction of probe capacity (L2) to a weighted member-side count is a sound conditioning argument, and every limitation is stated. All issues were fixed per the author's itemized revision: per-opportunity rates and weighted (N), a separate expectation bound and Chernoff lower-tail w.h.p. bound in K-query with aligned constants, the margin condition θ_M ≤ θ − w, and the empty-pool convention. No evidence of a defect stands. I judged the revision from the author's account, since the note's PR.md is not in the review workspace.
- Reviewer C: accept — A Lean-free note, labelled CLAIMED, that reduces probe capacity (L2) to a member-side weighted count. The domination of alive probes by independent entry coins over A_m is sound given its stated properties (P1) and (P2) and the concentration event. The revision fixes the one real defect: entry rates are now per opportunity and (N) is the weighted count μ_m = Σ_{A_m} π ≤ polylog, with a counting remark bounding the never-merged part by (D+1)/2, which I re-derived. The K-query bounds are separated into expectation (2S) and a w.h.p. Chernoff lower-tail step, which I re-derived. Caveat: judged from the author's account, since the revised PR.md was not in my workspace.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands