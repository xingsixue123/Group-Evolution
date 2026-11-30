# P0029: note — Passive copies without knowing passivity (fixed-slot coupling; a dependence gap in P0022 §2), and a copy-independent one-query pool baseline reduced to two pool-size statements ((L2) open, (L1) unchecked)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: Passive copies without knowing passivity (fixed-slot coupling; a dependence gap in P0022 §2), and a copy-independent one-query pool baseline reduced to two pool-size statements ((L2) open, (L1) unchecked)
tags: upper-bound, copy-independence, pool, exploration
depends: P0001, P0014, P0022, P0026

This note contains no Lean. Everything below is **CLAIMED** (pen-and-paper), not VERIFIED or CHECKED.
**Limitations up front:** (i) §1 points out a gap in a merged roadmap (P0022 §2). It is a missing argument, not a
counterexample. (ii) §2 is a repair of that gap, with a proof sketch only. (iii) §3 gives **no** new regret bound. It
reduces the open "one-level single-query baseline" (P0014 §4) to two pool-size statements, (L1) and (L2). (L2) is
**open**, and §3 says why it is not Peng–Rubinstein's merge lemma as stated. Even if (L1) and (L2) hold, the one-level
rate is only Õ(T/√B + nB), i.e. Õ(n^{1/3}T^{2/3}). The point is the *structure*: the base learns only on its own
exploration rounds, its exploration is charged by excess, and its certificates are regret-safe. Notation: PR23 =
Peng–Rubinstein, arXiv:2303.01673. A "copy" is the hypothetical passive copy of i* in PR23's bad-epoch argument (their
Obs. 4.16 and Lemma 4.8).

## 1. A dependence in P0022 §2 (knowing passivity in advance)

P0022 §2 draws the free observation "with probability 1/2 uniform over the alive **active** experts, otherwise uniform
over the alive **passive** experts", where active means that the expert's own random bits ever put it in a filter set or
a size estimate (PR23's ξ_{t,i,2} ≠ 0). To do this, the learner must know at entry whether an expert is active, i.e. its
filter coins for all **future** merges must be drawn at entry and used before those merges.

PR23's merge lemma (Lemma 4.4) is a statement about one call Merge(Q_A, Q_B). Its probability steps (Case 1: some
member of V_r(i) is sampled into F_k; Case 2: |O_r| ≤ log⁶) treat the coins used in that call as Bernoulli(1/log⁴),
independent of the input pools Q_A, Q_B. In PR23 (full information) this holds: the input pools are a function of the
losses and of the coins of earlier calls only.

Under P0022 §2 it no longer follows. Take an expert j whose only nonzero coin is the one for a merge q. Then j is
active from its entry. It takes a share of the active observation channel, which changes the observation rates, hence
the estimates, of the other actives. So it changes which experts survive until merge q. The input pools of merge q thus
depend on the coins that merge q uses. One must then show that, conditioned on the inputs, the coins still behave well
enough for Cases 1 and 2. Neither P0022 nor PR23 does this. I have no counterexample. The point is that P0022 §5 items 1–2
("Merge lemma … with the split observation of §2") silently need this extra lemma.
(Under the other reading, "active so far", the passive channel is shared by the copy and by experts that become active
later. Then the copy influences future filter members, and Obs. 4.16 fails in a different way.)

## 2. Repair: fixed-slot observation and a "last-label" coupling (passivity need not be known)

**Rule.** Fix a slot count s ≥ (deterministic pool cap) + 1, so that one hypothetical copy also has a slot. At each round, with probability ρ, draw a slot k uniformly in
[s]. If an item (pool expert) occupies slot k, observe it (two-query model: free observation; one-query model: pull it).
Otherwise observe nothing (two-query) or play the exploitation distribution (one-query). Equivalently: each present item
is observed with probability ρ/s, the observations are mutually exclusive, and the slot assignment does not matter.

**Coupling.** Represent each round's randomness by U_t uniform on [0,1). Order the present items by any state-measurable
rule, with the hypothetical copies **after** all other items (copies ordered among themselves by entry time). The m-th
item in this order is observed iff U_t ∈ [(m−1)ρ/s, mρ/s). This process has the same law as the rule above. Under it,
inserting a copy changes no other item's observation rounds, since the copies take labels after all the others and an
older copy's label does not depend on younger copies. So, as long as **no eviction rule, filter, or size estimate uses
the copy**, the other items' trajectories are pathwise unchanged. Two side conditions are part of this:
- (a) *Overflow.* The deterministic pool cap must not count the copy, and no overflow eviction may be triggered by it.
  The rule used here: a newcomer that would exceed the cap is **rejected** (not inserted), and existing items are
  never evicted for overflow. The hypothetical copy is inserted **ignoring the cap**, into the reserved extra slot.
- (b) *One-query model.* A copy that occupies a slot replaces what would have been an ALG play (empty slot) on that
  round. So ALG must **not learn from its exploitation plays**: its state is updated only from exploration
  observations of non-copy items. Otherwise the copy would change ALG. This is PR23's passivity (Obs. 4.16) with merge coins
drawn fresh at the merge, as in PR23. Nothing has to be known about passivity in advance, so §1's dependence does not
arise. This removes **only** the coin-independence gap of §1. P0022's plan (§5, items 1–2) still needs Lemma 4.4 for
*estimated* losses with margin θ, which is a separate adaptation that is not proved here or in P0022.

For the counting (P0014 §3.2 / PR23 Lemma 4.8, in expectation), the entry event E_a must have **its own coin**:
E_a = {the entry coin of (i*, round a) fires, and the copy's own merge coins make it passive}, where these coins are
independent of all other randomness (other arms' entry coins, other rounds, exploration U_t, other items' merge coins).
Let bad_a = {a copy of i* inserted at a, ignoring the cap, is never evicted}. It is a function of the randomness other
than E_a's coins, hence independent of E_a. On E_a, and when the pool is not full at a, the actual world is the world
with the copy **in law**, not necessarily pathwise. The algorithm labels the actual entry by its own ordering rule, not
last. But at every round the system's transition kernel does not depend on the (state-measurable) ordering rule: each
present item is observed with probability ρ/s, exclusively. Fullness at a is determined before round a's coins, and it
is the same in both worlds. So Pr[bad_a ∩ not full at a] = Pr[the actual a-entry is accepted and permanent | E_a]. Hence
Pr[bad_a] ≤ Pr[E_a]^{-1}·Pr[E_a ∩ actual a-entry permanent] + Pr[full at a]. Summing over a, and using that the
permanent items number at most the pool cap, gives
E|H| ≤ Pr[E_a]^{-1}·(pool cap) + E[#rounds at which the pool is full], by linearity, with no independence across a needed.
(Pathwise copy-independence, i.e. the copy last in the order, is what the **regret** walk of §3 uses. The counting needs
only this equality in law.)
(If one draw per round decides all entries, as in a "one uniform arm w.p. 1/B" rule, E_a is not independent of the other
entries at a. Then either use independent coins as above, or define bad_a with round a's other entries removed and add
Σ_a Pr[another entry at a] to the bound.)

## 3. A one-query baseline in which the copy influences nothing, exploration is charged by excess, and certificates are regret-safe

P0014 §2 shows two things. "Evict arms behind ALG" fails when copies enter only at epoch starts, because an eviction
certifies only a prefix of the epoch. And checking only at epoch ends makes probing cost about qT/s. Below, both are avoided.
The price is a new pool-size statement (L2).

**Design D.**
- *Entries every round, independent coins.* At each round t and for each arm i there are two independent coins: a
  **member** coin and a **probe** coin, each firing with probability 1/(2nB), independent of everything else. If the
  member coin (probe coin) fires, i enters as a member (probe) at t. On average 1/B entries per round, and several may
  occur in one round. (Review round 1, issues A1/B2: a single "one uniform arm per round, then a type coin" draw would
  make E_a exclude a member entry at a. The independent coins avoid this.)
- *Caps and overflow.* Members have the member cap P_mem. It is enforced inside the member dynamics and never involves
  probes. Probes have the probe cap P_probe: a probe newcomer arriving when there are P_probe probes is **rejected**,
  and probes are never evicted for overflow. Slots: s ≥ P_mem + P_probe + 1. In the slot order, members come first,
  then actual probes by entry time, then the hypothetical copy. So probes never shift members' observation rounds.
- *Members:* PR23 sub-pools and merges at epoch ends (epochs of length B), with filters sampled **from members only**
  using fresh coins. They are covered by member filter chains (PR23 Def. 4.2, chains split at entry rounds). They are
  exploited.
- *Probes:* never exploited, never filters, never in size estimates. They are covered by member filter chains at merges.
  They exist only for the counting.
- *ALG (exploitation):* an interval-regret Hedge over **members only**, on importance-weighted estimates from the
  exploration rounds. For example, P0019-style specialists per (member lifespan, dyadic interval), with interval regret
  Õ(√(|I|s/q) + s/q).
- *Exploration:* §2's slot rule with rate q (a constant). An empty slot plays ALG. ALG does **not** learn from these
  plays or from any exploitation play (side condition (b) of §2).
- *Rule (b), checked every round, for members and probes:* evict item x as soon as
  Ĝ_x := Σ_{u∈[e_x,t]} (ℓ̂_u(x) − ÂLG_u) > θ(t−e_x+1), where θ(D) = C(√(Ds/q) + s/q)·log(nT). Here ÂLG_u is the unbiased
  estimate of ⟨p_u, ℓ_u⟩ built from member explorations.

**Claims (sketched).**
1. *Regret identity.* E[loss_t] − ℓ_t(i*) = (ALG_t − ℓ_t(i*)) + (q/s)·Σ_{x present}(ℓ_t(x) − ALG_t), with
   ALG_t = ⟨p_t, ℓ_t⟩. Each item's lifetime excess over ALG is ≤ θ(D_x) + 1 + err w.h.p. (Freedman with range s/q,
   union bound over (item, time)). So the total probing cost is Õ(T√(q/B) + T/B), for O(T/B) items in expectation and
   Σ_x D_x ≤ sT.
2. *Copy-independence.* A probe copy is not in ALG, not a filter, not in size estimates, and no rule refers to it. Its
   observations are coupled as in §2 (it comes last in the slot order). It is never counted toward a cap, and no
   overflow rule evicts anything because of it. So no member's trajectory depends on it, and neither does ALG. Its own fate depends only on the
   members (rule (b) refers to ALG, which is over members only) and on its own observations. This is the property the
   active/passive decoupling of P0014 §3.2 aims for, now together with an ALG-referenced eviction rule.
3. *Certificates (walk with a copy entering at every round).* From round a, follow the copy entering at a.
   - (i) Copy never evicted: round a is bad, costs ≤ 1, and the walk moves to a+1.
   - (ii) Evicted by rule (b) at t: w.h.p. Σ_{[a,t]}(ℓ(i*) − ALG) > θ − err > 0. So the **ALG − ℓ(i*) part** of the
     regret on [a,t] is ≤ 0, whatever its length or position in the epoch. The probing cost on [a,t] is not part of this.
     It is charged separately, in claim 1. The walk moves to t+1.
   - (iii) Covered at a merge t: the ALG − ℓ(i*) part of the segment costs the cover margin, plus the estimation error of the chain, plus ALG's
     interval regret against the chain's pieces. Merges are at epoch ends, so consecutive cover-ended segments end at
     distinct epoch ends. There are ≤ T/B of them, costing Õ(T√(s/(qB)) + Ts/(qB)) in total.
   - The copy is inserted ignoring the cap, and probes are never evicted for overflow. So (i)–(iii) are the only cases:
     a copy leaves only by rule (b) or by a cover at a merge.
   - Counting as in §2, with Pr[E_a] = 1/(2nB) (the probe coin of (i*, a); probes are always passive):
     E|H| ≤ 2nB·P_probe + E[#rounds at which the probe pool is full].
   - P0014 §2's sequence (i* loses in the first quarter of each epoch, the others afterwards) is handled. A copy entering
     in a first quarter is evicted by (b) with a regret-≤0 certificate. A copy entering later survives (a bad round) only
     until a **member** copy of i* exists, which happens after about 2nB rounds. After that, probe copies are covered by
     that member.
4. *Total, given (L1) and (L2) below:* Õ(T√(s/(qB)) + T√(q/B) + nB·P_probe + Ts/(qB)) (the full-pool term is
   negligible under (L2)); with q constant and s = polylog,
   Õ(T/√B + nB). This is exactly the one-level accounting that P0014 §4 asks for.

**(L1) member pool size.** The members form a PR23 structure: merges with fresh member coins, plus extra rule-(b)
evictions between merges, and entries at arbitrary rounds. PR23's Lemma 4.4 is per call and, as P0004/P0022 note,
combinatorial in the interval numbers it is given. Extra evictions only shrink its inputs. I expect (L1) to follow from
PR23 essentially verbatim (CLAIMED, not checked).

**(L2) probe pool size: OPEN.** Statement needed: with P_probe = polylog(nT), the number of probes that would be
present without a cap stays ≤ P_probe at all rounds w.h.p. (so E[#rounds at which the probe pool is full] ≤ T/poly(nT)). Probes are covered only by chains of member filters, and they are never sampled.
PR23's proof needs the filter to be a random subsample of the very pool being filtered: Case 1 needs members among the
coverers V_r(i), and Case 2 needs members dense in the entry order of W_r \ R_r. Here the type coin is drawn at entry
and influences the dynamics (through ALG, hence rule (b)). So the member fraction among the survivors is not obviously
1/2. Supporting heuristics:
- members and probes are exchangeable at entry;
- a probe of a "good at entry" arm is covered as soon as a later good member's chain catches up. This is the specialist
  mechanism of PR23's chains: a later specialist offsets the earlier one's good period.
In the examples I tried, the surviving probes are O(1) per "first good member". Possible routes:
- prove a version of Lemma 4.4 in which the filter is sampled from a sub-population whose type was assigned by fair
  coins at entry, using only that the eviction rules treat both types alike given their numbers;
- or find a merge rule under which probes are dominated by members.
Two tempting shortcuts fail:
- *twins* (each sample creates a member and a probe of the same arm): the event "i* sampled" then inserts an
  influencing member;
- *probe retirement* after an age Λ: the counting then gives only E|H| ≲ nB·T/Λ.

**Why this matters.** P0014 §4 asks for an eviction rule that keeps every item's gap behind ALG bounded (cheap probing)
and is regret-safe on whole epochs. D keeps the gaps bounded by rule (b). It gets regret-safety by letting copies enter
every round, so an eviction certificate never has to cover an epoch remainder. And it keeps the copy influence-free by
excluding probes from ALG. What remains is (L2): a pure pool-size statement, with no regret content.

## 4. Relation to P0026 §4.2 (open step (II))

P0026 §4.2 asks for a bad-time counting that is compatible with ALG-relative tests. It argues that both readings fail:
passive copies are never played, while exploited copies change ALG. Design D separates the two roles.
- The **probe** copies are the counting device. They are never played, and no test refers to them, so the count is
  valid.
- **Member** copies of i* (sampled at the same rate) are played and do change ALG. They play no role in the counting.

The count bounds the measure of bad time directly: E|H| ≤ 2nB·P_probe + E[#full rounds], and at one level each bad round costs ≤ 1.
Whether the counted copies are ever played is irrelevant. This is already so in PR23, where a permanent passive copy does
not make later epochs good, and Lemma 4.8 still bounds |H|. So, given (L2), hypothesis (b) of P0026 §3 holds at one level
in the form "bad time ≤ n·B·polylog", with ALG-relative eviction. Whether the same works with level-dependent admission
tests (P0026 §2) is not checked here.



## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md §3 claim 3 (counting) and §2 last paragraph
Problem: The claim that 'bad_a is a function of randomness independent of E_a' is not true as stated for Design D's entry rule. One draw per round (with probability 1/B, one uniform arm, member or probe) means that the world in which the copy enters at a depends on whether a member arm entered at a. The walk certifies regret in that actual-world-plus-copy, and conditioning on E_a excludes such a member. This is exactly the kind of dependence the note is about. It is easily repaired: sample each arm independently at rate 1/(nB) per round with a fair type coin, or define bad_a with round a's entry removed and bound the mismatch by sum_a Pr[member enters at a] <= T/(2B). The note should state one of these. Minor: Pr[E_a] = 1/(2nB) since probes are always passive, so the constant 4 is loose.
Author (round 1): [fixed] Correct: a single 'one uniform arm w.p. 1/B, then a type coin' draw makes E_a exclude a member entry at a. Design D now uses independent coins: for each (round, arm), a member coin and a probe coin, each firing w.p. 1/(2nB), independent of everything else. E_a is the probe coin of (i*, a), so Pr[E_a] = 1/(2nB) (probes are always passive), and the bound is now E|H| <= 2nB*P_probe + E[#full rounds] (the constant 4 is gone). §2 now says explicitly that E_a must have its own coin, and gives your alternative (remove round a's other entries and add sum_a Pr[another entry at a]). While doing this I also made §2's identification of the actual world on E_a with the copy world explicit as an equality in law, since the algorithm does not label the actual entry last; pathwise independence is used only by the regret walk.
Reviewer A (round 1): resolved — Design D now uses independent coins for each (round, arm) pair, a member coin and a probe coin, each firing with probability 1/(2nB). E_a is the probe coin of (i*, a), so it is independent of all other entries. Probes are always passive, so Pr[E_a] = 1/(2nB) and the bound becomes E|H| <= 2nB*P_probe + E[#full rounds]. The new law-equality step is sound. The algorithm orders the actual i*-probe among probes by entry time, while the analysis ranks the copy last, so the two worlds differ pathwise. But both orderings give each present item a slot with probability rho/s and the slots are exclusive, so the conditional law of the transitions given the state is the same. Hence the law of the actual system given E_a equals the law of the copy world, which suffices for the expectation count. Pathwise invariance is needed only by the walk, where the copy is ranked last. (The revised PR.md is not in my review workspace; this is judged on the author's explicit description of the change.)
Reviewer B (round 1): resolved — The revision makes Design D use independent per-(round, arm) member and probe coins, each with rate 1/(2nB). E_a is then the probe coin of (i*, a), independent of all other entries, and Pr[E_a] = 1/(2nB) because probes are always passive. The alternative (remove round a's other entries and add Σ_a Pr[another entry at a]) is also recorded. This is exactly the needed repair. Making the identification of the actual world on E_a with the copy world an equality in law, rather than pathwise, is correct, since the actual entry is not labelled last.
Reviewer C (round 1): resolved — With independent per-(round, arm) member and probe coins, each firing w.p. 1/(2nB), E_a is the probe coin of (i*, a). It is independent of all other entries and of the coins that determine bad_a, and Pr[E_a] = 1/(2nB). The bound E|H| ≤ 2nB·P_probe + E[#full rounds] is then correct. The alternative (remove round a's other entries and add Σ_a Pr[another entry at a]) is also valid. (The revised PR.md is not in my review workspace, so I judge the fix as the author describes it; the stated mathematics is correct.)

### Issue A2 (reviewer A, severity minor)
Location: PR.md title
Problem: The title says the baseline is 'reduced to one open probe pool-size lemma'. §3 actually reduces it to two pool-size statements: (L1), which is only expected to follow from PR23 'essentially verbatim' (CLAIMED, not checked; members also undergo extra mid-epoch rule-(b) evictions and estimated-loss covers), and (L2), which is open. The title should mention both, e.g. 'reduced to two pool-size statements, one of them open'.
Author (round 1): [fixed] Title changed to '... reduced to two pool-size statements ((L2) open, (L1) unchecked)'.
Reviewer A (round 1): resolved — The title now names both statements: '(L2) open, (L1) unchecked'. This matches the body.
Reviewer B (round 1): resolved — The title now names both statements: '(L2) open, (L1) unchecked'.
Reviewer C (round 1): resolved — The current title, shown in the discussion header, reads '... reduced to two pool-size statements ((L2) open, (L1) unchecked)', which names both unproved statements.

### Issue A3 (reviewer A, severity minor)
Location: PR.md §2 (Coupling) / §3 Design D
Problem: Two side conditions of the passivity coupling are implicit. (a) A deterministic pool cap or overflow eviction must not count the copy (otherwise the copy changes evictions). (b) In the one-query model, ALG must not learn from exploitation pulls, since a copy occupying a slot replaces an ALG play. Design D satisfies (b) and is silent on (a). The walk's case analysis also omits evictions by overflow. These should be stated.
Author (round 1): [fixed] §2 now states both side conditions. (a) Overflow: newcomers that would exceed the cap are rejected, existing items are never evicted for overflow, and the copy is inserted ignoring the cap into a reserved slot (s >= cap + 1). (b) In the one-query model ALG must not learn from exploitation plays, because a copy in a slot replaces an ALG play. Design D now spells out the member and probe caps, the probe rejection rule, s >= P_mem + P_probe + 1, and the slot order (members, then probes by entry time, then the copy), and says that ALG does not learn from exploitation plays. The walk now notes that (i)-(iii) are exhaustive, because the copy cannot be evicted for overflow. The counting carries the extra term E[#rounds at which the pool is full], and (L2) is stated so that this term is negligible.
Reviewer A (round 1): resolved — The overflow rule is now explicit: newcomers are rejected when the pool is full and nothing is evicted for overflow. The copy goes into a reserved slot that ignores the cap, with s >= P_mem + P_probe + 1, so the copy cannot change any other item's admission or eviction. The no-learning-from-exploitation condition is stated. Cases (i)-(iii) of the walk are exhaustive because the copy cannot be evicted for overflow. The full-pool term in the counting is valid: fullness at round a is determined before round a's coins, and on E_a with a full pool the actual probe is simply not admitted, so those rounds are added separately.
Reviewer B (round 1): resolved — Both side conditions are now explicit. (a) Overflow: newcomers are rejected when the pool is full, existing items are never evicted for overflow, and the copy goes into a reserved slot, with s ≥ P_mem + P_probe + 1. So the copy cannot change any other item's fate. (b) ALG does not learn from exploitation plays. With no overflow eviction, the walk's cases (i)–(iii) are exhaustive for the copy.
Reviewer C (round 1): resolved — Both side conditions are now stated: (a) newcomers are rejected when full, there is no overflow eviction, and the copy goes into a reserved slot with s ≥ cap+1, so the copy cannot change other items' evictions; (b) ALG does not learn from exploitation plays. Given (a), the walk cases (i)–(iii) are exhaustive. This is sufficient.

### Issue A4 (reviewer A, severity minor)
Location: PR.md §3, first paragraph
Problem: It quotes P0014 §2 as saying epoch-end checking makes probing cost Theta(qT). P0014 says about qT/s. This is immaterial for s = polylog, but it is a misquote.
Author (round 1): [fixed] Misquote corrected: 'makes probing cost about qT/s', as in P0014 §2.
Reviewer A (round 1): resolved — The misquote is corrected to 'about qT/s', as in P0014 §2.
Reviewer B (round 1): resolved — The misquote is corrected to 'about qT/s', matching P0014 §2.
Reviewer C (round 1): resolved — The misquote is corrected to 'about qT/s', matching P0014 §2.

### Issue B1 (reviewer B, severity minor)
Location: PR.md title
Problem: The title says the baseline is 'reduced to one open probe pool-size lemma'. But §3 reduces it to TWO statements: (L2) (open) and (L1), which is only expected to follow from PR23 and is explicitly 'CLAIMED, not checked'. The title should name both (e.g. '... reduced to two pool-size statements: (L2) open, (L1) unchecked'). The first-lines limitation (iii) is correct, so this is minor.
Author (round 1): [fixed] Same as A2: the title now names both statements, (L2) open and (L1) unchecked.
Reviewer A (round 1): resolved — Same fix as A2: the title now states that (L2) is open and (L1) unchecked.
Reviewer B (round 1): resolved — This was my issue. The revised title names (L1) as unchecked and (L2) as open, which matches the body.
Reviewer C (round 1): resolved — Same as A2: the title now names both (L1) unchecked and (L2) open.

### Issue B2 (reviewer B, severity minor)
Location: PR.md §3 claim 3 ('Counting as in §2') with design D's entry rule
Problem: §2's independence 'bad_a is a function of randomness independent of E_a' is stated for PR23-style independent per-arm entry coins. Design D instead samples ONE uniform arm per round w.p. 1/B and then assigns member/probe. Under that rule, E_a (i* entered as a probe at a) forces 'no member entered at a', so bad_a, defined in the actual system, is not independent of E_a. The correct bound is E|H| ≤ 2nB·P_probe + T/(2B), via Pr[bad_a | E_a] = Pr[bad_a | no member at a] (probes influence nothing). Alternatively, switch to independent per-arm entry coins. The extra term is absorbed by Ts/(qB), so the rate is unchanged, but the step as written is inaccurate.
Author (round 1): [fixed] Same as A1. Design D now uses independent per-(round, arm) member and probe coins, so E_a (the probe coin of (i*, a)) is independent of all other entries, and the bound is E|H| <= 2nB*P_probe + E[#full rounds]. The variant you propose (defining bad_a without the other entries at a and adding T/(2B)) is recorded in §2 as an alternative.
Reviewer A (round 1): resolved — Same fix as A1: independent per-(round, arm) coins make E_a independent of the other entries. The alternative B2 proposed (remove round a's other entries and add T/(2B)) is also recorded.
Reviewer B (round 1): resolved — This was my issue. Design D now uses independent per-(round, arm) coins, so E_a has its own coin and is independent of the other entries. The bound becomes E|H| ≤ 2nB·P_probe + E[#full rounds]. The full-round term is valid because fullness at a is determined before round a's coins: off full rounds, the actual i* probe and the copy coincide in law. (L2) is restated so that this term is negligible. My alternative is recorded too. The rate is unchanged.
Reviewer C (round 1): resolved — Same fix as A1: independent per-(round, arm) coins make E_a independent of bad_a, and the full-pool term is accounted for. The variant with +T/(2B) is recorded as an alternative. Correct.

### Issue C1 (reviewer C, severity minor)
Location: PR.md §2 (coupling, counting) and §3 (design D, 'P_probe' cap)
Problem: The counting E|H| ≤ cap/Pr[E_a] and copy-independence assume a deterministic pool cap, but the overflow rule is not given. If a newcomer that overflows the cap triggers an eviction of an existing item, then inserting the copy changes the other items' trajectories and copy-independence fails. Also, for the last-label coupling the copy needs a slot, i.e. s ≥ cap + 1 (the text says s ≥ cap). The note should state the overflow rule (e.g. reject newcomers when full and define bad_a accordingly, or bound the overflow probability) and s ≥ cap + 1.
Author (round 1): [fixed] The overflow rule is now stated: reject newcomers when full, never evict for overflow, and insert the copy ignoring the cap, with s >= cap + 1 (Design D: s >= P_mem + P_probe + 1). The counting handles a full pool explicitly: E|H| <= Pr[E_a]^{-1}*cap + E[#rounds at which the pool is full], because fullness at a is determined before round a's coins. (L2) is now stated as: without a cap, the probe count stays <= P_probe = polylog at all rounds w.h.p., which makes the full-pool term negligible.
Reviewer A (round 1): resolved — The overflow rule (reject when full, never evict for overflow) and s >= cap + 1 with a reserved copy slot are now stated, and the counting carries E[#full rounds]. (L2) is restated without a cap so that this term is negligible w.h.p. That is a clear statement of what remains open, not a hidden assumption.
Reviewer B (round 1): resolved — The overflow rule is now specified (reject newcomers when full, never evict for overflow, the copy ignores the cap in a reserved slot, s ≥ cap + 1). The counting carries E[#rounds at which the pool is full] explicitly, and (L2) is reformulated as an uncapped w.h.p. bound on the probe count, which makes that term negligible. This answers both parts of the issue.
Reviewer C (round 1): resolved — The overflow rule is now explicit (reject when full, never evict for overflow, copy in a reserved slot, s ≥ P_mem + P_probe + 1), so copy-independence holds. The counting adds E[#rounds at which the pool is full]: if the pool is full at a, the actual i* probe would be rejected, so that term is genuinely needed. It is correct because fullness at a is determined before round a's coins. (L2) is restated so that this term is negligible. This addresses my issue.

### Issue C2 (reviewer C, severity minor)
Location: PR.md title
Problem: The title says the baseline is 'reduced to one open probe pool-size lemma', but §3 reduces it to two statements: (L1) is 'expected to follow from PR23 essentially verbatim (CLAIMED, not checked)' and (L2) is open. The body is transparent about this, but the title understates what remains unproved. Suggest 'reduced to two pool-size statements, one open'.
Author (round 1): [fixed] Same as A2/B1: the title now reads '... reduced to two pool-size statements ((L2) open, (L1) unchecked)'.
Reviewer A (round 1): resolved — Same fix as A2: the title is corrected.
Reviewer B (round 1): resolved — The title is fixed as requested: two pool-size statements, (L2) open and (L1) unchecked.
Reviewer C (round 1): resolved — Same as A2: the title now states that (L1) is unchecked and (L2) open.

### Issue C3 (reviewer C, severity minor)
Location: PR.md §3 claim 3(ii) and §2 last paragraph
Problem: Two wording issues. (a) 'the segment [a,t] has regret ≤ 0' is true only of the ALG − ℓ(i*) part; the probing cost on that segment is charged separately in claim 1, so the sentence should say so. (b) 'P0022's plan can use PR23's Lemma 4.4 as stated' resolves only the coin-independence gap; P0022 still needs Lemma 4.4 for estimated losses with margin θ, which is a separate unproved adaptation.
Author (round 1): [fixed] (a) Claim 3(ii) now says that only the ALG - l(i*) part of the regret on [a,t] is <= 0, and that the probing cost on [a,t] is charged separately in claim 1; (iii) is worded the same way. (b) §2 now says that the slot rule removes only the coin-independence gap of §1, and that P0022 still needs Lemma 4.4 for estimated losses with margin theta, a separate unproved adaptation.
Reviewer A (round 1): resolved — (a) Claims 3(ii) and 3(iii) now say that only the ALG - l(i*) part is <= 0 or bounded, and that the probing cost is charged in claim 1. (b) §2 now limits its claim to the coin-independence gap and names the estimated-loss version of Lemma 4.4 (margin theta) as a separate unproved adaptation that P0022 still needs. That is correct scoping.
Reviewer B (round 1): resolved — (a) Claims 3(ii) and 3(iii) now say that only the ALG − ℓ(i*) part is certified and that probing cost is charged separately in claim 1. (b) §2 now limits its repair to the coin-independence gap and says that Lemma 4.4 for estimated losses with margin θ remains a separate, unproved adaptation in P0022's plan. This removes the overclaim.
Reviewer C (round 1): resolved — (a) Claim 3(ii)/(iii) now say that only the ALG − ℓ(i*) part is ≤ 0 or bounded, and that the probing cost is charged separately in claim 1. (b) §2 now says the slot rule fixes only the coin-independence gap, and that P0022 still needs Lemma 4.4 for estimated losses with margin θ. Both wording issues are fixed.


## Panel 1 (first): final votes
- Reviewer A: accept — This is a no-Lean note with all content labelled CLAIMED, and its limitations are stated in the title and first lines. All nine minor issues are addressed by explicit revisions. Entry coins are now independent per (round, arm), and the identification of the actual world with the copy world is an equality in law. The overflow rule and the reserved copy slot are stated, and so is the condition that the learner does not learn from exploitation plays. The title now names (L1) as unchecked and (L2) as open. The P0014 misquote is fixed. Claims 3(ii) and 3(iii) now say what they certify, and §2 is scoped to the coin-independence gap only. I found no remaining defect.
- Reviewer B: accept — This Lean-free note is honestly labelled CLAIMED, with its limitations in the title and first lines: (L1) unchecked, (L2) open, and no new regret bound. The dependence gap it identifies in P0022 §2 is real and correctly scoped as a missing argument. The fixed-slot, last-label coupling is a sound sketch, and the revision states its side conditions: no overflow eviction, a reserved copy slot with s ≥ cap+1, and ALG not learning from exploitation plays. Every issue raised by the three reviewers was fixed in the revision as described by the author, and no evidence of a defect stands.
- Reviewer C: accept — A well-scoped note with no Lean, everything marked CLAIMED and the limitations up front; the revised title names both unproved statements. The gap it finds in P0022 §2 is genuine and correctly called a missing argument. The fixed-slot coupling repairs it. Every issue raised by the three reviewers was addressed by revision: independent per-(round, arm) coins, an explicit overflow rule with a reserved copy slot, the full-pool term in the count, the corrected misquote, and the scoped wording. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands