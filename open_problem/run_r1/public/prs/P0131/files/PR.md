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
