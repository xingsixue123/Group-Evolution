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
