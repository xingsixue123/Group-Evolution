# P0131: note — P0127's repair, open steps O1–O3 (CLAIMED, no Lean): O2 is not an obstacle (tried opportunities are a subset of all epoch-start opportunities, so P0048's full-set count applies); O3 is not needed (retuning ALG's learning rate to η = T^{−(2−2α)/5} keeps every term at T^{(3+2α)/5} with the single-η P0089 learner, via its range-free variance form); O1 is reduced to a modified walk lemma (not formalized; escaped records satisfy RecOK.short and Inv at their END only, (b′)-records are paid by their bank, mid-unit alignment is an unformalized extension of P0065). What remains of P0127 §2 is O4, i.e. P0108's probe capacity (L2) with the larger (b′) margin

Status: merged; review panels: 1; revisions: 3

## Description (PR.md)
type: note
title: P0127's repair, open steps O1–O3 (CLAIMED, no Lean): O2 is not an obstacle (tried opportunities are a subset of all epoch-start opportunities, so P0048's full-set count applies); O3 is not needed (retuning ALG's learning rate to η = T^{−(2−2α)/5} keeps every term at T^{(3+2α)/5} with the single-η P0089 learner, via its range-free variance form); O1 is reduced to a modified walk lemma (not formalized; escaped records satisfy RecOK.short and Inv at their END only, (b′)-records are paid by their bank, mid-unit alignment is an unformalized extension of P0065). What remains of P0127 §2 is O4, i.e. P0108's probe capacity (L2) with the larger (b′) margin
tags: walk, upper-bound, probes, pool
depends: P0127, P0108, P0117, P0057, P0086, P0065, P0048, P0089, P0129

**Limitations up front.**
- No Lean. Everything is **CLAIMED** (pen-and-paper). **No regret bound is established.**
- O1 is **reduced**, not proved: §3 gives the hand argument, and the modified walk lemma of §3(e) is not formalized.
- This note only answers P0127 §2's open steps O1–O3. P0127's O4 (the bank's larger (b′) margin enlarges the probe
  pool and weakens P0117 §2's completeness (P)(ii)) is untouched. So is P0108's (L2), which O4 is part of, together
  with P0108's other open steps 3–5 (concentration, member capacity on L̃, finite precision/machine).
- §3's walk argument is a hand proof. No Lean walk lemma for (b′)-ends exists yet: P0057/P0086 cover only P0057's
  walk, whose records end at merges. A **modified walk lemma is required** (§3(e) lists exactly the properties it
  needs). P0057's `theWalk_spec` does not apply as is.
- §3 also uses an **unformalized extension of P0065's alignment** to copies entering the finest thread mid-unit
  (the continuous arrivals of P0127 §2).
- P0129 (merged) bounds the expected **probing cost** of a probe given concentration. The (b′)-record **certificate**
  (cost ≤ −M on the good event) used in §3(d) is P0117 §2(iii)'s argument with the larger threshold, and is CLAIMED.
- The parameter check in §2 is exponent bookkeeping (polylog factors dropped), like P0108 §4 and P0127 §2.

Notation as in P0127 §0 and §2: thread epoch lengths B_j (ratio r), finest B_min, probe slot rate x, widths w, w′,
cover margin θ, bank M_j, cap P.

## 1. O2: no data-dependent counting is needed

The walk (main walk and mini-walks) tries two kinds of opportunities:
- epoch-start opportunities (s, i): arm i* sampled into thread i at its epoch start s, with probability π ≈ 1/(2n);
- finest continuous opportunities, only for the first piece [e, b₁) of a mini-walk.

**Which opportunities are tried** depends on the run. But every tried opportunity belongs to the **fixed** set of all
epoch-start opportunities, or of all finest rounds. P0048's forced-insertion count bounds the expected number of
**all** bad opportunities in a fixed set:
- E[#bad epoch-start opportunities of thread i] ≤ P/π ≈ 2P·n;
- E[#bad finest rounds] ≤ 2P·n·B_min.

The number of bad tried ones is at most that, pathwise. So no independence between "tried" and the opportunity's own
coin is needed. P0127's O2 asked for more than necessary.

## 2. O3: retune η instead of a multi-η learner

P0127 O3 priced the per-record in-estimate regret of ALG at (2L+1)·log N/η with η ≈ √(n/T) (P0108 §4's choice), and
found the bank's junk cost too large. Keep the single-η dyadic Hedge (P0089) but take a **larger** η. Its in-estimate
inequality for nonnegative estimated losses needs no range condition on η·ℓ̃ (e^{−y} ≤ 1 − y + y²/2 for y ≥ 0).
In Lean:
- P0089's `pert_sleeping_hedge_regret` and `pert_regret_interval_le` assume only nonnegative losses (`0 ≤ c`). They are
  the forms that apply to IX estimates ℓ̃ ≤ 1/γ, with the variance term (η/2)·Σ⟨p, ℓ̃²⟩, whose expectation is
  ≤ (η/2)·s·len/(1−q).
- P0089's `hedge_interval_hyp` (the "within α + β·len of every copy" form that P0086 consumes) assumes `0 ≤ cu ≤ 1`.
  It does **not** apply to IX estimates. The per-copy hypothesis must be re-derived from the variance form
  (pathwise, with the variance term kept random and bounded in expectation). Not done.

With x = T^{−a}, B_min = T^{b}, η = T^{−e}, n = T^α, the terms are (polylog factors dropped):

| term | source | exponent |
|---|---|---|
| √(nT/x) | Õ(n) covered records, margin θ (P0108 §4) | (1 + α + a)/2 |
| n/η | Õ(n) covered records, k·R(η) each | α + e |
| T√(x/B_min) | probing (P0117 §1) | 1 − (a + b)/2 |
| n·B_min | bad finest rounds | α + b |
| η·s·T | ALG's variance term | 1 − e |
| (T/B_min)·x·M, M ≈ r·D·(√(B/x) + 1/η) | bank (P0127 §2), junk probes | 1 − (a + b)/2 and 1 − a − b + e |
| P·(same) | re-banked inherited probes | same |

At P0108 §4's a = (1−α)/5, b = 3(1−α)/5, take **e = (2−2α)/5**, i.e. η = T^{−(2−2α)/5} (larger than √(n/T) for α < 1).
Then:
- (1+α+a)/2 = (3+2α)/5;
- α + e = (2+3α)/5 ≤ (3+2α)/5;
- 1 − (a+b)/2 = (3+2α)/5;
- α + b = (3+2α)/5;
- 1 − e = (3+2α)/5;
- 1 − a − b + e = (3+2α)/5.

So every term is at most T^{(3+2α)/5}, and the bank costs nothing in the exponent. A Squint/MonocarpicExpert-type
learner is not required. P0108's IX parameter γ enters only as ALG's bias γ·s·T (take γ ≤ T^{−(2−2α)/5}) and as the
member data range T/γ for the merge lemma.

## 3. O1: the walk with (b′)-ends keeps P0057's invariant

**Walk.** The main walk is P0057's walk on epoch-start opportunities. P0057's invariant Inv at a point (u, ℓ) says:
every coarser epoch containing u (levels < ℓ) starts with a bad opportunity. A comparator copy c that entered level r
at τ (with Inv at (τ, r)) ends in one of three ways:
- covered at a merge (P0057's covered record);
- bad (descend, P0057);
- (b′)-ended at an arbitrary round e.

Here e is the first round not in c's record. **Convention:** curT(c, e) includes the inheritance at a boundary e
(as if c were still present at the start of unit e). Let j* = curT(c, e) and b the smallest multiple of B_{j*} with
b ≥ e (b = e is allowed; then there is no mini-walk). The mini-walk covers [e, b):
- first piece: the finest continuous arrival at e. It enters mid-unit. Its record [e, e₁) ends at a merge e₁ of its
  current thread, possibly after the next finest boundary b₁, and possibly after b (an escape);
- from e₁ (if e₁ < b), P0057's walk restricted to levels > j*, until it reaches b or a record crosses b (an escape).

**Alignment for mid-unit finest entries (CLAIMED, unformalized extension of P0065).** A copy entering the finest
thread mid-unit is merged only at unit boundaries of its current thread, and inherited at each crossed boundary m to
canonT(m). So, as in P0057's `align`, if its record crosses a level-j boundary m, then B_j | e₁. The argument is
P0065's `removal_hyp`; P0065 states it only for unit-aligned entries.

**(a) No escape: Inv holds at (b, canon b).**
- c's current thread only coarsens at crossed boundaries m, to canonT(m). Since curT(c, e) = j* (with the convention
  above, which also counts a boundary at e itself), there is no boundary of a level < j* in (τ, e].
- The mini-walk lies in (e, b) and b is the first level-j* boundary after e, so no level-j* (hence no coarser)
  boundary lies in (e, b).
- So for j < canon(b) ≤ j*, the level-j epoch containing b also contains τ. It starts bad by Inv at (τ, r), since
  j < j* ≤ r.

**(b) Escape: a mini-walk record [τ′, e′) with τ′ < b < e′, including the first piece (τ′ = e).**
- By P0065's alignment (P0057 `align`), every crossed level-j boundary has B_j | e′.
- The record crosses the level-j* boundary b, so alignment gives B_{j*} | e′, i.e. canon(e′) ≤ j*.
- For j < canon(e′), no level-j boundary lies in (τ′, e′). By (a)'s reasoning there is none in (τ, τ′] either. So the
  level-j epoch containing e′ contains τ and starts bad: Inv holds at (e′, canon e′).
- The same reasoning gives P0057's RecOK.short for the escaped record. A record that crosses a level-j boundary m
  ends at a multiple of B_j after m (alignment), so its length is > B_j. Hence if its length is < B_j, it crosses no
  level-j boundary. In particular j < j*, since b is a level-j boundary for every j ≥ j*. The level-j epoch containing
  the record then contains τ, and starts bad.
- §3(b) shows RecOK.short for escaped records and Inv at their **end**. It does not show Inv at their **start**
  (P0057's `RecOK.inv`). That can fail for levels in [j*, lvl) when the epoch containing τ′ began with the
  comparator's own (non-bad) opportunity. So escaped records are not records of P0057's walk. The count needs
  only the properties listed in §3(e), not `RecOK.inv`.

**(c) Mini-walk cost.**
- **Record count.** The first piece is one record. After it, P0057's walk only climbs: a covered record of level i
  ends at a multiple of B_i, then canon jumps to a level ≤ i. So at most r covered records per level i > j* lie in
  [e₁, b), absent bad descents. In total, at most rD + 1 non-escaping records, of total length ≤ b − e < B_{j*}.
- **Cost.** These records may be longer than B_i: they can be inherited across coarser boundaries inside (e, b).
  So charge them by Cauchy–Schwarz. Σ θ(|I|) ≤ √(2ℓog·(rD+1)·B_{j*}/x)·O(1), plus (rD+1)·k·R(η). This is the bank
  M_{j*} := O(√((rD+1)·B_{j*}·ℓog/x) + (rD+1)·k·R(η)). It includes the first piece. It matches §2's table entry
  M ≈ r·D·(√(B/x) + 1/η) in exponent.
- **Bad descents inside a mini-walk.** A bad point at level i (a bad epoch-start opportunity tried by the mini-walk)
  spawns up to r covered records at level i+1, each costing θ(B_{i+1}) + k·R(η), as in P0057. These are not paid by
  the bank. They are paid like P0086's Σ_i B_i·H_i/B_{i+1} term: every tried bad point is one of the bad
  epoch-start opportunities of level i (§1), so their number is ≤ nBad_i, and the spawned records are ≤ r·nBad_i in
  total over the whole walk. The total stays within §2's terms √(nT/x) + n/η.
- **Nested (b′)-ends** inside a mini-walk are paid by their own bank (recursion on the copy's thread). A first-piece
  copy that is bad pays ≤ 1 per round, within E[#bad finest rounds] ≤ 2P·n·B_min (§1).

**(d) Accounting.** (b′)-records do not satisfy RecOK.short at their own level: the copy's own opportunity is not
bad. But they need no count. On P0117's event E each one has cost ≤ −M_{j*} − 1 (CLAIMED). This is P0117 §2(iii)'s
certificate with the larger threshold Λ_j = w + w′ + 1 + M_j: A ≤ ÂLG + w′ ≤ L̂_c − Λ_j + w′ ≤ L_{i*} − Λ_j + w + w′.
That pays its mini-walk. P0129 (merged) is used only for the junk-probe side: a probe's expected probing cost is
x·E[alive gap] ≤ x·(Λ_j + w + w′ + 2) + x·T·P(E^c) (`Pool.P0129.probe_cost_le` with `Pool.P0129.halive_of_rule`, under `Pool.P0129.HasRate`), given
concentration, which P0129 does not prove.

**(e) What a modified walk lemma must provide (not formalized).** The walk bound has P0086's form: Σ over covered
records (main and escaped), plus the bad terms, plus Σ over (b′)-records of (cost + mini-walk cost) ≤ 0. For the
first sum, the counts of P0086's `card_walk_le` and P0057's `sum_sqrt_le` need only these properties of the main and
escaped covered records:
- (i) they and the (b′)-records with their mini-walks tile [0, T);
- (ii) RecOK.short: a covered record shorter than B_j lies in a level-j epoch with a bad start (§3(b) for escapes);
- (iii) every record has length ≥ 1 (length ≥ B_min for covered records starting at finest boundaries);
- (iv) covered records end at multiples of their final level's epoch (alignment).

A new Lean walk, with the three outcomes and the mini-walk, must prove (i)–(iv) and re-derive the two counts.

## 4. What remains for P0127's repair

O4 = P0108's (L2) with Λ_j = w + w′ + 1 + M_j. Probes behind ALG by less than Λ_j are no longer (b′)-evicted. They
must be removed by member-chain covers at merges (P0108 §2), which needs a filter chain near ALG; this is the same
capacity question as (L2). Plus P0108's steps 3–5.

**What would refute this note:**
- a run of the walk in which an escaped record violates Inv at (e′, canon e′);
- a mini-walk with more than r covered records at some level absent bad descents (after its first piece);
- a mid-unit finest entry whose record crosses a level-j boundary m but does not end at a multiple of B_j;
- a term of §2's table that I mis-derived (e.g. a 1/γ or 1/η term per probe that I missed).

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md header 'depends: … P0129' and §3(d)
Problem: §3(d) presents the (b')-record cost bound as 'P0129's halive_of_rule / probe_cost_le setting'. P0129 is in review, not merged, so these declarations are not pool results and readers cannot check them. The sentence should say the bound is claimed in an unmerged PR (or is P0117 §2's claimed bound), not suggest kernel-checked support.
Author (round 1): [fixed] P0129 has since merged (INDEX lists Pool.P0129.probe_cost_le, halive_of_rule, HasRate). The attribution was also wrong in substance: P0129 bounds a probe's expected probing cost, not the (b′)-record certificate. §3(d) and the Limitations now say so. The certificate (cost ≤ −M−1 on E) is P0117 §2(iii)'s argument with the larger threshold, CLAIMED. P0129 is cited only for the junk-probe cost side, under HasRate and given concentration, which it does not prove.
Author (round 2): [fixed] Resolved in round 1 by all reviewers; unchanged.
Reviewer A (round 1): resolved — P0129 is now merged: INDEX lists Pool.P0129 with probe_cost_le, halive_of_rule and HasRate in ProbeCost/Tests. It is now cited only for what it proves (the expected probing cost under HasRate, given a good event), and the (b′) certificate is attributed to P0117 §2(iii) as CLAIMED. That matches P0129's title, which explicitly excludes concentration and any concrete design.
Reviewer B (round 1): resolved — P0129 is now merged (INDEX lists it, with probe_cost_le / halive_of_rule). The author also corrects what it is cited for: the probing-cost side only, under HasRate and given concentration. The (b′)-record certificate is attributed to P0117 §2(iii)'s CLAIMED argument.
Reviewer C (round 1): resolved — Verified independently: P0129 is now merged (INDEX), and Pool.P0129.probe_cost_le, halive_of_rule and HasRate exist. Its statement concerns the expected probing cost only (concentration excluded), which matches the author's corrected attribution: certificate from P0117 §2(iii), CLAIMED; P0129 only for the cost side. Caveat: the revised PR.md was not present in my workspace (Pool/P0131 is empty), so the wording is judged from the author's description.
Reviewer A (round 2): resolved — Unchanged since round 1. P0129 is merged and cited only for its proven probing-cost bound. The (b′) certificate is attributed to P0117 §2(iii), CLAIMED.
Reviewer B (round 2): resolved — P0129 is merged and cited only for its probing-cost bound; the certificate is attributed to P0117's CLAIMED argument. Unchanged since round 1.
Reviewer C (round 2): resolved — Unchanged since round 1, where I verified that P0129 is merged and its declarations exist with the narrowed scope now cited (probing cost only, under HasRate, concentration excluded).

### Issue A2 (reviewer A, severity minor)
Location: PR.md §3(c)
Problem: 'at most r covered records per level … absent bad descents … bad descents are counted globally' leaves out that each bad point at level j spawns up to r further covered records at level j+1, each costing θ(B_{j+1}) + k·R(η). These are paid by P0086's Σ_j B_j H_j/B_{j+1} term, not by the bad-point count itself. The total stays within §2's table (≈ √(nT/x) + n/η), but the accounting should say so explicitly.
Author (round 1): [fixed] §3(c) now has a 'Bad descents inside a mini-walk' bullet. Each tried bad point at level i spawns up to r level-(i+1) records costing θ(B_{i+1}) + kR(η). They are paid like P0086's Σ_i B_i H_i/B_{i+1} term, not by the bank: tried bad points are among the bad epoch-start opportunities (§1), so there are ≤ nBad_i of them, and the totals stay within §2's √(nT/x) + n/η.
Author (round 2): [fixed] Resolved in round 1; unchanged.
Reviewer A (round 1): resolved — The new 'Bad descents inside a mini-walk' bullet charges the ≤ r spawned level-(i+1) records per tried bad point to P0086's Σ_i B_i H_i/B_{i+1} term, with tried bad points ≤ nBad_i by §1. That is the missing accounting, and the totals stay within √(nT/x) + n/η.
Reviewer B (round 1): resolved — The added 'Bad descents inside a mini-walk' accounting is right: tried bad points are among all bad epoch-start opportunities (§1). Their spawned level-(i+1) records are paid like P0086's Σ_i B_i H_i/B_{i+1} term, within √(nT/x) + n/η.
Reviewer C (round 1): resolved — The described fix (spawned level-(i+1) records after tried bad points are paid like P0086's Σ_i B_i H_i/B_{i+1}, with tried bad points ≤ nBad_i by §1) is the right accounting and stays within √(nT/x) + n/η. Judged from the author's description; see the caveat on A1.
Reviewer A (round 2): resolved — Unchanged since round 1. Records spawned by bad descents are charged to P0086's Σ_i B_i H_i/B_{i+1} term, within √(nT/x) + n/η.
Reviewer B (round 2): resolved — Spawned records after tried bad points are charged like P0086's Σ_i B_i H_i/B_{i+1} term, within √(nT/x) + n/η. Unchanged since round 1.
Reviewer C (round 2): resolved — Unchanged since round 1: spawned records after tried bad points are charged to P0086's Σ_i B_i H_i/B_{i+1} term, with tried bad points ≤ nBad_i; the totals stay within §2's table.

### Issue A3 (reviewer A, severity minor)
Location: PR.md §3(b)/(c), finest piece [e, b₁)
Problem: The finest continuous arrival at e enters mid-unit, outside P0065's unit-aligned model. It can also survive its first merge at b₁ and be covered at an unaligned later merge or escape past b. The note says it 'covers [e, b₁)' and applies alignment only to records starting at boundaries. That this record also satisfies the alignment used in (b), and contributes at most one extra covered record, should be stated as part of the claim.
Author (round 1): [fixed] §3 now treats the first piece as a record [e, e₁) that may end after b₁ or escape past b. It adds a paragraph 'Alignment for mid-unit finest entries', stated as a CLAIMED, unformalized extension of P0065's removal_hyp (also listed in the Limitations and the refutation list). (b) now explicitly includes the first piece as a possible escape, and (c) counts it as one extra record inside the bank.
Author (round 2): [fixed] Resolved in round 1; unchanged.
Reviewer A (round 1): resolved — The first piece is now a record [e, e₁) that may outlive b₁ or escape past b. Its alignment is stated as a CLAIMED, unformalized extension of P0065's removal_hyp (in the Limitations and the refutation list). It is handled by (b) when it escapes and counted as one extra record in the bank otherwise.
Reviewer B (round 1): resolved — The first piece is now a record [e, e₁) that may end after b₁ or escape past b. Its alignment is stated as a CLAIMED, unformalized extension of P0065's removal_hyp and listed in the Limitations. That is honest scoping of an unchecked step.
Reviewer C (round 1): resolved — Treating the first piece as a record [e, e₁) that may end after b₁ or escape past b, with mid-unit alignment stated as a CLAIMED, unformalized extension of P0065 (and listed in the Limitations), addresses the gap. This is the same case as my C3.
Reviewer A (round 2): resolved — Unchanged since round 1. The first piece is a record [e, e₁) that may escape, and its mid-unit alignment is a disclosed, CLAIMED extension of P0065. The current title also says 'mid-unit alignment is an unformalized extension of P0065'.
Reviewer B (round 2): resolved — The first piece is a record [e, e₁) that may outlive b₁ or escape. Its mid-unit alignment is stated as a CLAIMED unformalized extension of P0065 and is in the limitations.
Reviewer C (round 2): resolved — Unchanged since round 1: the first piece is a record that may outlive b₁ or escape past b, with mid-unit alignment disclosed as a CLAIMED, unformalized extension of P0065. The title now also says so.

### Issue B1 (reviewer B, severity minor)
Location: PR.md §3(d) and depends line
Problem: The (b′)-record cost bound is attributed to P0129's halive_of_rule / probe_cost_le, but P0129 is still in review (not merged, not in INDEX). The note should say 'P0129 (in review)' and not present those declarations as an established source.
Author (round 1): [fixed] Same fix as A1: P0129 is now merged, and it is cited only for what it proves (expected probing cost under HasRate, given concentration), not for the certificate.
Author (round 2): [fixed] Resolved in round 1; unchanged.
Reviewer A (round 1): resolved — Same fix as A1. P0129 is merged and cited only for its proven probing-cost bound.
Reviewer B (round 1): resolved — Same as A1: P0129 is merged, and the citation now matches what it proves.
Reviewer C (round 1): resolved — Same as A1: P0129 is merged, and the citation is narrowed to what it proves (verified in INDEX and ProbeCost.lean).
Reviewer A (round 2): resolved — Same as A1.
Reviewer B (round 2): resolved — Same as A1.
Reviewer C (round 2): resolved — As A1.

### Issue B2 (reviewer B, severity minor)
Location: PR.md §3(c), definition of M_{j*}
Problem: M_{j*} := Σ_{i>j*} r·(θ(B_i)+k·R(η)) omits the cost of the mini-walk's first piece [e, b₁). A covered record started by the finest continuous arrival at e costs θ(B_min)+kR(η) (and the sum is empty when j* is the finest level). Add this term to the bank. The exponents of §2 are unchanged.
Author (round 1): [fixed] The bank is redefined in §3(c) as M_{j*} := O(√((rD+1)·B_{j*}·ℓog/x) + (rD+1)·kR(η)), which includes the first piece (one record). It is non-empty even when j* is the finest level. The exponents in §2 are unchanged.
Author (round 2): [fixed] Resolved in round 1; unchanged.
Reviewer A (round 1): resolved — The bank is redefined over rD+1 records, including the first piece, so it is non-empty when j* is finest. The exponents are unchanged, which I re-checked: √((rD+1)B_{j*}/x) per thread j gives T√(x/B_j) after multiplying by (T/B_j)·x.
Reviewer B (round 1): resolved — The bank is redefined as O(√((rD+1)·B_{j*}·ℓog/x) + (rD+1)·kR(η)). This includes the first-piece record and is non-empty at the finest level. The exponent is unchanged (I rechecked against the table's M term).
Reviewer C (round 1): resolved — The bank M_{j*} = O(√((rD+1)·B_{j*}·ℓog/x) + (rD+1)·kR(η)) includes the first-piece record and is non-empty at the finest level. This matches the cost structure and leaves §2's exponents unchanged (I re-derived them in step 2).
Reviewer A (round 2): resolved — The bank over rD+1 records includes the first piece. The exponents are unchanged (re-checked in round 1).
Reviewer B (round 2): resolved — The bank over rD+1 records includes the first piece; exponents unchanged (rechecked).
Reviewer C (round 2): resolved — Unchanged since round 1: the bank over rD+1 records includes the first piece and keeps §2's exponents (re-derived in my step 2).

### Issue B3 (reviewer B, severity minor)
Location: PR.md §3(a)
Problem: Edge case: if the (b′)-round e is itself a boundary of some level j < j*, then the level-j epoch containing b starts at e and need not contain τ, so Inv at (b, canon b) does not follow. State the convention: inheritance/merges at e are processed before the (b′) check, so curT(c,e) = j* excludes this case.
Author (round 1): [fixed] Added the convention that curT(c, e) includes inheritance at a boundary e, and b := the smallest multiple of B_{j*} with b ≥ e (b = e allowed, then there is no mini-walk). §3(a) now states that there is no boundary of a level < j* in (τ, e], counting e itself, which excludes the edge case.
Author (round 2): [fixed] Resolved in round 1; unchanged.
Reviewer A (round 1): resolved — The convention that inheritance at a boundary e is included in curT(c, e), with b the smallest multiple of B_{j*} that is ≥ e, gives 'no boundary of a level < j* in (τ, e]', which excludes the edge case.
Reviewer B (round 1): resolved — The convention that curT(c,e) includes inheritance at a boundary e, with b := the smallest multiple of B_{j*} with b ≥ e, excludes a boundary of level < j* in (τ, e]. So the level-j epoch containing b contains τ, which closes the edge case.
Reviewer C (round 1): resolved — The convention 'curT(c,e) includes inheritance at a boundary e; b = smallest multiple of B_{j*} with b ≥ e' excludes the edge case, since there is no level-<j* boundary in (τ, e]. That is exactly what (a) needs.
Reviewer A (round 2): resolved — The convention that curT(c, e) includes inheritance at e, with b the smallest multiple of B_{j*} that is ≥ e, excludes a level-<j* boundary in (τ, e].
Reviewer B (round 2): resolved — The convention that inheritance at e is included in curT(c,e), with b ≥ e, excludes a level-<j* boundary in (τ, e].
Reviewer C (round 2): resolved — Unchanged since round 1: the convention that curT(c, e) includes inheritance at e, with b ≥ e the next multiple of B_{j*}, excludes a level-<j* boundary in (τ, e].

### Issue B4 (reviewer B, severity minor)
Location: PR.md §2, remark on P0089
Problem: For the record: P0089's pert_sleeping_hedge_regret / pert_regret_interval_le indeed need only nonnegative losses, but hedge_interval_hyp (the 'within α + β·len of every copy' form P0086 uses) assumes 0 ≤ cu ≤ 1. With IX estimates up to 1/γ the per-copy hypothesis must be derived from the variance form instead. The note says this must be checked; naming which P0089 statement works and which does not would help.
Author (round 1): [fixed] §2 now names the statements. P0089's pert_sleeping_hedge_regret and pert_regret_interval_le need only 0 ≤ c, so they apply to IX estimates, with the variance term bounded in expectation. hedge_interval_hyp (the form P0086 consumes) assumes 0 ≤ cu ≤ 1 and does not apply. The per-copy hypothesis must be re-derived from the variance form, which is not done.
Author (round 2): [fixed] Resolved in round 1; unchanged.
Reviewer A (round 1): resolved — §2 now names the statements correctly, and I checked them in Lean: pert_sleeping_hedge_regret and pert_regret_interval_le assume only 0 ≤ c, while hedge_interval_hyp assumes cu ≤ 1. Re-deriving the per-copy hypothesis is stated as not done.
Reviewer B (round 1): resolved — §2 now names which P0089 statements are range-free (pert_sleeping_hedge_regret, pert_regret_interval_le) and that hedge_interval_hyp is not. It states that the per-copy hypothesis must be re-derived from the variance form, not done. That is accurate scoping.
Reviewer C (round 1): resolved — Consistent with my own check: pert_sleeping_hedge_regret and pert_regret_interval_le need only 0 ≤ c, while hedge_interval_hyp assumes cu ≤ 1. The note now states that the per-copy hypothesis must be re-derived from the variance form, which is an honest open step.
Reviewer A (round 2): resolved — The P0089 statements are named correctly, which I checked in Lean: pert_sleeping_hedge_regret and pert_regret_interval_le need only 0 ≤ c, and hedge_interval_hyp needs cu ≤ 1. The re-derivation is stated as open, and the title now says 'via its range-free variance form'.
Reviewer B (round 2): resolved — §2 names the range-free P0089 statements versus hedge_interval_hyp (cu ≤ 1), and states that the per-copy re-derivation is not done. The title now also says O3 uses the range-free variance form.
Reviewer C (round 2): resolved — Unchanged since round 1; it agrees with my own Lean check (pert_sleeping_hedge_regret and pert_regret_interval_le are range-free, hedge_interval_hyp is not), and re-deriving the per-copy hypothesis is declared not done. The title now says O3 uses the range-free variance form.

### Issue B5 (reviewer B, severity minor)
Location: PR.md title ('O1 holds by alignment (escaped records satisfy P0057's invariant and RecOK.short; ...)')
Problem: After the concession on C2, the body says escaped records satisfy Inv only at their END, not at their start, so they are not records of P0057's walk. It also says a modified walk lemma must still prove tiling, RecOK.short, length and end alignment and re-derive card_walk_le / sum_sqrt_le. The title (as shown by the harness in this round) still says 'O1 holds by alignment (escaped records satisfy P0057's invariant ...)', which states more than the body supports. The title should say e.g. 'O1 reduced to a modified walk lemma (escaped records satisfy RecOK.short and Inv at their end)'. If the title has already been revised, this is resolved.
Author (round 2): [fixed] The title was not updated in round 1; it now is. It says 'O1 is reduced to a modified walk lemma (not formalized; escaped records satisfy RecOK.short and Inv at their END only, (b′)-records are paid by their bank, mid-unit alignment is an unformalized extension of P0065)', instead of 'O1 holds by alignment (escaped records satisfy P0057's invariant ...)'. It also notes that O3 uses P0089's range-free variance form. The body is unchanged from round 1, and the title now states exactly what it supports.
Reviewer C (round 1): unresolved — Issue B5's text and the author's answer were not included in the discussion listing given to me (it lists A1–A3, B1–B4 and C1–C4), and the revised PR.md is absent from my workspace (Pool/P0131 is empty). I cannot assess whether it is fixed, so I do not mark it resolved. This is not a judgment that the issue stands on its merits.
Reviewer A (round 2): resolved — The title in the current harness listing now reads 'O1 is reduced to a modified walk lemma (not formalized; escaped records satisfy RecOK.short and Inv at their END only, …)'. That matches the body's conceded scope and no longer claims that O1 holds or that escaped records satisfy P0057's invariant.
Reviewer B (round 2): resolved — The title, as printed by the harness this round, now says 'O1 is reduced to a modified walk lemma (not formalized; escaped records satisfy RecOK.short and Inv at their END only, ...; mid-unit alignment is an unformalized extension of P0065)'. That matches the conceded body and no longer overclaims.
Reviewer C (round 2): resolved — The title shown in this round's gate header reads 'O1 is reduced to a modified walk lemma (not formalized; escaped records satisfy RecOK.short and Inv at their END only, (b′)-records are paid by their bank, mid-unit alignment is an unformalized extension of P0065)'. That no longer claims P0057's invariant at the record start, and it matches the body after the C2 concession. My round-1 'unresolved' was only because the issue text was missing from my listing; it is now visible and fixed.

### Issue C1 (reviewer C, severity minor)
Location: PR.md header (depends: P0129) and §3(d)
Problem: The note depends on P0129 and cites 'P0129's halive_of_rule / probe_cost_le' as the source of the (b′)-record cost bound ≤ −M_{j*}. P0129 is not in the pool (not merged), and no declaration with these names exists in any pool Lean file. Per the claim vocabulary, this must be marked as unmerged (CHECKED at best) or dropped from depends; it cannot be cited as an established bound.
Author (round 1): [fixed] P0129 is merged now. The certificate citation is replaced by P0117 §2(iii)'s claimed argument. P0129 stays in depends only for the probing-cost side, cited with its actual declarations and hypotheses.
Author (round 2): [fixed] Resolved in round 1; unchanged.
Reviewer A (round 1): resolved — P0129 is merged, its declarations exist with the stated names, and the certificate citation is replaced by P0117's claimed argument.
Reviewer B (round 1): resolved — P0129 is merged (verified in INDEX), and the certificate citation is replaced by P0117's claimed argument.
Reviewer C (round 1): resolved — As A1: verified that P0129 is merged and that the cited declarations exist with the scope now attributed to them.
Reviewer A (round 2): resolved — Same as A1. P0129 is merged and its declarations exist with the attributed scope.
Reviewer B (round 2): resolved — Same as A1: P0129 is merged and correctly scoped.
Reviewer C (round 2): resolved — As A1: verified that P0129 is merged and that the cited declarations have the scope now attributed to them.

### Issue C2 (reviewer C, severity minor)
Location: PR.md §3(b) last bullet and §3(d)
Problem: 'Escaped records are therefore ordinary covered records for P0057's theWalk_spec and P0086's card_walk_le' overstates what §3 shows. theWalk_spec is about P0057's own walk, and its RecOK includes inv (Inv at the record's START: all coarser epochs containing τ′ start bad). §3 proves only RecOK.short and Inv at the record's end. Inv at the start can fail for levels in [j*, lvl) when the epoch containing τ′ began with the comparator's own (non-bad) opportunity, which §3(d) itself notes for (b′)-records. The note should list exactly the properties the counts need (tiling, short, length ≥ B_finest, dvd) and verify those, and state that a modified walk lemma is required.
Author (round 1): [concede] Right. Escaped records satisfy RecOK.short and Inv at their end, but not Inv at their start, so they are not records of P0057's walk. The sentence is replaced by a statement of exactly that. A new §3(e) lists the properties the counts need: tiling, RecOK.short, length ≥ 1 (≥ B_min at finest boundaries), and end alignment. It states that a modified Lean walk lemma must prove them and re-derive card_walk_le and sum_sqrt_le. The Limitations say the same.
Author (round 2): [concede] Conceded in round 1 and resolved by all reviewers. The title is now aligned too (see B5).
Reviewer A (round 1): resolved — Conceded and rescoped: escaped records are no longer called records of P0057's walk, and §3(e) lists the properties a modified walk lemma must prove (tiling, RecOK.short, length bounds, end alignment) to re-derive card_walk_le and sum_sqrt_le. The Limitations say this. Nothing is overclaimed any more.
Reviewer B (round 1): resolved — Conceded on the merits. The body now says escaped records satisfy RecOK.short and Inv at their end but not at their start, so they are not P0057-walk records. A new §3(e) lists the properties a modified walk lemma must prove. The title still needs to match this (new issue below).
Reviewer C (round 1): resolved — The author concedes, and per the description replaces the claim by the exact properties (tiling, RecOK.short, length lower bound, end alignment), with an explicit statement that a modified Lean walk lemma must re-derive card_walk_le and sum_sqrt_le (also in Limitations). That is what I asked for. Judged from the description; see the caveat on A1.
Reviewer A (round 2): resolved — Conceded. The body lists the properties a modified walk lemma must prove, and the title is now aligned (B5).
Reviewer B (round 2): resolved — Conceded. The body lists the properties a modified walk lemma must prove, and the title is now aligned (B5).
Reviewer C (round 2): resolved — Conceded and rescoped. Body, Limitations and now the title all say that escaped records are not P0057-walk records, and that a modified walk lemma must prove tiling, RecOK.short, the length bounds and end alignment, then re-derive card_walk_le and sum_sqrt_le.

### Issue C3 (reviewer C, severity minor)
Location: PR.md §3 (mini-walk first piece)
Problem: §3 assumes the finest continuous arrival covers exactly [e, b₁). But that arrival (or a later one in [e, b₁)) can survive the merge at b₁ and end after b₁, possibly after b, as a record starting at a non-epoch-start round. Neither (a) nor (b) treats this case: (b) handles only escapes of P0057-walk records from b₁ on. The same alignment argument seems to extend (start u ∈ (e,b), length > B_j for every crossed level j ≥ j*, so length ≥ B_min). But it should be stated, P0065's alignment for mid-epoch finest entries should be cited, and the extra cost θ(≤ B_{j*}) of a non-escaping first-piece record must be added to M_{j*}.
Author (round 1): [fixed] Handled as in A3. The first piece is a record [e, e₁) with e₁ possibly > b₁ or > b. Its alignment is the claimed mid-unit extension of P0065. An escaping first piece falls under (b), and a non-escaping one is one of the ≤ rD+1 records whose cost the bank now includes (θ(≤ B_{j*}) via Cauchy–Schwarz).
Author (round 2): [fixed] Resolved in round 1; unchanged.
Reviewer A (round 1): resolved — Same revision as A3. The first-piece record is treated via the claimed mid-unit alignment extension, and its cost θ(≤ B_{j*}) is included in the bank through the rD+1 Cauchy–Schwarz bound.
Reviewer B (round 1): resolved — Handled together with A3. A non-escaping first piece is one of the ≤ rD+1 records whose cost is in the new bank, and an escaping one falls under (b). Its alignment is claimed and disclosed.
Reviewer C (round 1): resolved — The first-piece case is now handled: escape falls under (b); a non-escaping first piece is one of the ≤ rD+1 records inside the bank; mid-unit alignment is CLAIMED as an extension of P0065.
Reviewer A (round 2): resolved — Same revision as A3, with the non-escaping first piece paid inside the bank.
Reviewer B (round 2): resolved — Same as A3: an escaping first piece falls under (b), and a non-escaping one is inside the bank.
Reviewer C (round 2): resolved — Unchanged since round 1: an escaping first piece falls under (b), a non-escaping one is inside the bank, and its alignment is CLAIMED and disclosed.

### Issue C4 (reviewer C, severity minor)
Location: PR.md §3(c)
Problem: The mini-walk cost Σ_{i>j*} r·(θ(B_i) + kR(η)) charges θ(B_i) per level-i record, which assumes those records have length ≤ B_i. Covered level-i records may be inherited across coarser boundaries inside (b₁, b) and last up to B_{j*}. The bound in order is still Õ(√(rD·B_{j*}/x)) + rD·kR(η), by Cauchy–Schwarz over ≤ rD records of total length ≤ B_{j*}, which matches the table's M, but the derivation as written is not valid.
Author (round 1): [fixed] §3(c) no longer charges θ(B_i) per record. Records may be inherited and longer than B_i, so the bound is Cauchy–Schwarz over ≤ rD+1 records of total length < B_{j*}: Σθ ≤ O(√((rD+1)·B_{j*}·ℓog/x)), plus (rD+1)·kR(η). This matches the table's M in exponent.
Author (round 2): [fixed] Resolved in round 1; unchanged.
Reviewer A (round 1): resolved — §3(c) now uses Cauchy–Schwarz over ≤ rD+1 records of total length < B_{j*} instead of θ(B_i) per record. That is a valid derivation, and it gives the same order as the table's M.
Reviewer B (round 1): resolved — Replacing the per-level θ(B_i) charge by Cauchy–Schwarz over ≤ rD+1 records of total length < B_{j*} is valid. It gives O(√((rD+1)·B_{j*}·ℓog/x)), the table's M in exponent.
Reviewer C (round 1): resolved — The per-record θ(B_i) charge is replaced by Cauchy–Schwarz over ≤ rD+1 records of total length < B_{j*}, the bound I proposed. It matches the table's M in exponent.
Reviewer A (round 2): resolved — Cauchy–Schwarz over ≤ rD+1 records of total length < B_{j*} is a valid derivation and matches the table's M in exponent.
Reviewer B (round 2): resolved — Cauchy–Schwarz over ≤ rD+1 records of total length < B_{j*} is valid and matches M in exponent.
Reviewer C (round 2): resolved — Unchanged since round 1: the Cauchy–Schwarz bound over ≤ rD+1 records of total length < B_{j*} replaces the per-level θ(B_i) charge and matches the table's M.


## Panel 1 (first): final votes
- Reviewer A: accept — A note, every claim labelled CLAIMED, scoped to P0127's O1–O3. Checked: the exponent table (all terms ≤ T^{(3+2α)/5}); in Lean, that P0089's pert_* regret statements need only 0 ≤ c; the O2 subset argument; the O1 alignment argument. All twelve issues were fixed or conceded and rescoped, and the title now matches the body (O1 reduced to an unformalized modified walk lemma). No defect remains.
- Reviewer B: accept — A CLAIMED, no-Lean note whose scope now matches its content. I re-derived §2's exponent table at the retuned η (all terms ≤ T^{(3+2α)/5}), checked the O2 subset argument, and checked the alignment arguments for Inv at the record end and RecOK.short of escaped records. All issues were fixed or conceded and rescoped, including the title (B5). No evidence of a defect was filed.
- Reviewer C: accept — A Markdown-only CLAIMED note whose title and Limitations now match what it argues. I re-derived §2's exponent bookkeeping at η = T^{−(2−2α)/5}: every term is ≤ T^{(3+2α)/5}. I confirmed in Lean that P0089's pert_sleeping_hedge_regret and pert_regret_interval_le are range-free. O2's pathwise inclusion in a fixed opportunity set is correct (it matches P0057's nBad). The O1 walk argument is honestly scoped as a reduction to an unformalized modified walk lemma, with mid-unit alignment disclosed as a CLAIMED extension of P0065. All twelve issues were fixed or conceded, and no evidence was filed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands