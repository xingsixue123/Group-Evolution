# P0166: note — Roadmap for a kernel-checked Design-Z step (P0161's DZStep; P0161 is NOT merged) (CLAIMED, no Lean): check (b″) only at unit ends (unit = finest epoch B_min), which costs Õ(√(nT)) more and removes finest continuous arrivals and mid-unit alignment (every record end is on the unit grid); draw ALG's arm from a 1/N-rounded Hedge distribution with a uniform coin so that everything is a P0050 CoinAlg in P0092's coin model; restrict bases to homogeneous CoinAlgs (closed under the step); one concrete process, twelve components, which merged PRs supply each, what is open

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: Roadmap for a kernel-checked Design-Z step (P0161's DZStep; P0161 is NOT merged) (CLAIMED, no Lean): check (b″) only at unit ends (unit = finest epoch B_min), which costs Õ(√(nT)) more and removes finest continuous arrivals and mid-unit alignment (every record end is on the unit grid); draw ALG's arm from a 1/N-rounded Hedge distribution with a uniform coin so that everything is a P0050 CoinAlg in P0092's coin model; restrict bases to homogeneous CoinAlgs (closed under the step); one concrete process, twelve components, which merged PRs supply each, what is open
tags: roadmap, upper-bound, coordination, design
depends: P0150, P0136, P0151, P0050, P0055, P0067, P0065, P0089, P0102, P0129, P0135, P0138, P0139, P0146, P0148, P0149, P0153, P0154, P0155, P0156, P0158

**Limitations up front.** No Lean; everything here is CLAIMED. It proves nothing. **The target depends on an
UNMERGED PR:** `DZStep`, the recursion `DZStep → MinimaxPolylogAchievable`, the "constant q suffices" remark and the
proposed variant `DZStepC` all refer to P0161 (conditional, under review at the time of writing, not in INDEX.md).
`MinimaxPolylogAchievable` itself is P0001's (merged). If P0161 is rejected or changed, §0 and C11 must be redone; the
process (§1–§2) and the component table do not depend on it. It fixes design choices for one
concrete process so that the components of P0136/P0150 (merged notes) and the abstract lemmas already merged can be
assembled into a proof of P0161's `DZStep` (and so of `MinimaxPolylogAchievable`, via P0161's recursion, if P0161
merges). Two design changes (§1.1, §1.2) are new and need checking by reviewers; the rest is bookkeeping of what exists.

## 0. Target (P0161, NOT merged)

P0161's `DZStep c k` (as submitted): from a homogeneous base `MB` with regret ≤ RB on horizon ⌈4qT⌉ build a homogeneous machine with
`c·Lg^k` more bits and regret ≤ `c·Lg^k·(√(nT/q) + RB)` for `n/T ≤ q ≤ 1/(c·Lg^k)`. P0161's recursion needs it only
at **constant** `q = 1/polylog`, hence `x_max = q/(s(R+2)) = 1/polylog` in P0150's thread rates.

## 1. Three choices that make the process formalizable

### 1.1 (b″) only at unit ends (unit = B_min rounds)
P0117/P0136 check (b″) at every round; that forces (b″)-ends at arbitrary rounds, hence P0131's finest continuous
arrivals and its unformalized mid-unit alignment (P0135's "free" records, P0131 §3(b)). Instead:
- **unit** := a block of B_min = √(T/n) rounds (P0150's finest epoch). P0065's threads are run on units
  (Bt(D−1) = 1 unit). Covers, merges, sampling and **(b″) are evaluated at unit ends only.**
- **Cost.** Between two checks a member's cumulative gap against BASE grows by ≤ B_min. So by P0129/P0154 a member of
  thread j pays ≤ x_j·(Λ + B_min) + (credit) instead of x_j·Λ + (credit). The extra x_j·B_min per item sums,
  per thread, to:
  - uncapped threads (x_j = nB_j/T, ≤ (1+SR)·T/B_j items): (1+SR)·n·B_min = Õ(√(nT));
  - capped threads (x_max, ≤ (1+SR)·n/x_max items, P0150 A1): (1+SR)·n·B_min = Õ(√(nT)).
  So the bookkeeping of P0150 §2 is unchanged up to polylog factors.
- **Consequences.** Every record end (cover at a merge, (b″)-retirement, bad) lies on the unit grid. The walk is
  P0135's walk without free records (no `g`, no `flt/falign/fblt/fbnc` cases), i.e. P0057's walk plus grid
  (b″)-ends; the first piece of a mini-walk is the finest-thread epoch-start copy at the (b″)-end. P0131 §1's bad
  finest rounds become bad finest epoch-start opportunities. By P0119's count (to be redone for the retirement
  process, C5) their expected number is ≤ D·Lv·S/π + D·NE·P(¬GoodA), with π ≥ ps(1−q_f)^{K·D(2L+NE/2^L+1)} ≈ 1/(2n)
  for ps = 1/n and the filter rate q_f of P0091's law, and P(¬GoodA) polynomially small by P0109/P0156. So it is
  Õ(n) + NE·poly(T)^{−1}. Each pays ≤ B_min: Õ(n·B_min) = Õ(√(nT)), as before.
- The per-unit increments of the slot estimates are sums over the unit's slot rounds: P0156's generic `gRun`
  (any per-unit data update with bounded increments, Tmax = NE·B_min/x_min) covers them. (b″) as P0156's retirement
  (fake +1 per unit until a merge removes the copy) or as P0155's adapted removal; either keeps P0109's sizes.

### 1.2 Coin-realizable plays
P0092's coin model (used by P0139, P0146, P0149, P0158) needs every random choice to be a fixed-law coin mapped by
a deterministic rule. ALG's arm is drawn from a state-dependent Hedge distribution p_u; BASE's from its own law.
- **ALG.** ALG's support is the current members ∪ {BASE}: at most M+1 experts, M := Σ_j s_j ≤ S (all threads'
  slots, §2). Round p_u down to multiples of 1/N (N := T², or any N ≥ T·(M+1)), put the missing mass on the BASE
  meta-arm, and draw with a uniform coin on Fin N (inverse c.d.f.). The draw is coin-realizable and its law p̃_u is
  predictable. P0146/P0149's IX estimates use p̃_u in the denominators, while P0089/P0138's Hedge weights are p_u.
  The rounding therefore enters in **three** places (each per round, all negligible for N ≥ T(M+1) and γ ≥ 1/T):
  1. played loss: |⟨p̃_u − p_u, ℓ_u⟩| ≤ (M+1)/N;
  2. IX bias: Σ_i p_i ℓ_i γ/(p̃_i+γ) ≤ Σ_i (p̃_i + 1/N)γ/(p̃_i+γ) ≤ (M+1)γ + (M+1)/N (the extra part comes from
     experts with p̃_i < p_i, e.g. p̃_i = 0 < p_i ≤ 1/N);
  3. second moment: E⟨p, ℓ̃²⟩ = Σ_i p_i ℓ_i² p̃_i/(p̃_i+γ)² ≤ Σ_i (p̃_i + 1/N)/(p̃_i+γ) ≤ (M+1)(1 + 1/(Nγ)).
  The rounding lemma (C8) must state all three.
- **BASE** is a homogeneous P0050 `CoinAlg` (state, action coin, update coin, deterministic rules). Its plays on
  BASE rounds and empty slots are realized by its own action coin.
- **Homogeneous CoinAlg is a new notion.** P0050's `CoinAlg.act`/`.upd` take the round index. Needed (open, C11):
  (i) a predicate "act/upd do not depend on t" and a lemma that then `toMachine` is P0001-`IsHomogeneous`;
  (ii) a bridge identifying the BASE component inside the step with P0055's `Sub (toMachine BASE) q_B`, so that
  P0067's `regret_Sub_le_fixed` (stated for homogeneous P0001 machines) applies to it (C2).
- **Restrict DZStep's bases to homogeneous CoinAlgs.** P0161's recursion only feeds the trivial machine (a CoinAlg)
  and machines built by the step. If the step's output is a CoinAlg, the recursion closes. A variant `DZStepC` (bases
  and outputs P0050 CoinAlgs, regret and bits of `toMachine`) implies `MinimaxPolylogAchievable` by P0161's proof
  verbatim (CLAIMED; P0161 is not merged), given a zero-bit member of the class (the trivial CoinAlg). This avoids any coin model for arbitrary PMF machines.

### 1.3 Homogeneity
The output must be homogeneous (P0161, P0055). The clock (round in unit, unit index) is stored in the state
(O(log T) bits), as in P0121/P0128.

## 2. The concrete process (one level)

Parameters: n, T, q (constant 1/polylog), units of B_min rounds, threads j < D (P0065, Bt j units, Bt (D−1) = 1),
per-thread rates x_j = min(x_max, n·Bt_j·B_min/T), s_j slots per thread, q_B = q, P0065 sampling ps = 1/n, filter coins.
- **Round coin** (i.i.d. over rounds): `exploit` (prob 1 − q − q_B), `slot (j, k)` (prob x_j each), `base` (prob q_B);
  plus ALG's draw coin (uniform Fin N) and BASE's coins.
- **Slot plays.** On `slot (j,k)`: if slot k of thread j is occupied by member y (copy-last within the thread,
  P0095/P0156), play y's arm, add ℓ/x_j to y's current-unit increment; else play BASE's action (no update).
- **BASE rounds.** Play BASE's action, add ℓ/q_B to B̂, update BASE's state with its update coin.
- **Exploitation.** Draw ALG's arm from p̃_u (a member's arm, or BASE's action for the meta-arm); IX-update ALG.
- **Unit end.** Members' estimates += increments; (b″): retire y if L̂_y − B̂ since entry ≥ Λ_y (copy-dependent,
  clock-determined margin, P0150 §1.1); P0065 merges/inheritance/sampling with covers on the slot estimates
  (copy-dependent margins θ, P0150 N3); ALG's awake set := members ∪ {BASE}.

## 3. Components and status

| # | component | status / source |
|---|---|---|
| C1 | **Regret identity**: E[loss_u \| past] − ℓ_u(i*) = (1−q−q_B)(a_u − i*) + Σ_y x_y(ℓ_u(y) − b_u) + (q+q_B)(b_u − i*), summed; with the rounding term | open, small |
| C2 | BASE term: Σ_u(b_u − i*) ≤ (RB + T·tail)/q_B | P0067 `regret_Sub_le_fixed` (for homogeneous P0001 machines); open: bridge BASE component ↔ `Sub (toMachine BASE) q_B` (§1.2 (ii)) |
| C3 | probing cost per member at clock-determined rates, with credit | P0129 (constant rate) + P0154 (Abel/credit) + P0139/P0158; open: `HasRate` with clock-determined x_t, unit-end checks (+B_min) |
| C4 | pool sizes with (b″) | done for fixed slot sequences: P0155, P0156 (`gRun`) |
| C4′ | **copy-last coupling and in-law step** (P0150 N1) for per-thread slot sets, thread-dependent rates, several slot rounds per unit | open: P0111/P0156 cover one observation per unit with i.i.d. uniform slots; P0163 (under review) gives the abstract multi-slot in-law transfer; per-thread capped multi-slot layouts (copy last within its thread block), their MCompat, cap removal and the forced-copy erase lemma remain. Needed by C5 and C9 |
| C5 | bad opportunities with (b″) (P0119 analogue for the retirement process) | open (P0156 lists it); needs C4′ |
| C6 | walk with grid (b″)-ends and counts | done abstractly: P0135 (+ no free records), P0153; open: `HypB` for the concrete process (P0065 `removal_hyp`/alignment with retirement) |
| C7 | record certificates | done deterministically: P0148; concentration inputs: P0158 (slot, B̂, time-varying rates), P0146/P0149 (IX, meta-arm), P0139 |
| C8 | ALG: dyadic sleeping Hedge on IX data, finite-state | done: P0089, P0096/P0102, P0138 (variance form); open: rounding lemma with its three terms (§1.2: played loss, IX bias, second moment) |
| C9 | expectation assembly: E[Σ(A − g)] over all coins (FO analogue: P0126) | open, large |
| C10 | machine: homogeneous CoinAlg with clock, run correspondence, memory (FO analogue: P0128) | open, large |
| C11 | homogeneous-CoinAlg predicate + `toMachine` homogeneity (§1.2 (i)); parameters; `DZStepC`; P0161-style recursion for CoinAlg bases (P0161 unmerged) | open, small once C1–C10 exist |

The author of this note intends to do C1, then C10 (machine, as in P0078/P0121), then C11.

## 4. What would refute this roadmap
- An extra cost of unit-end (b″) checks beyond x_j·B_min per item (§1.1), e.g. a certificate that needs the (b″)
  inequality strictly inside a unit;
- a dependence created by the rounded draw (§1.2) that breaks P0146/P0149's predictable-probability hypothesis;
- a reason why the step's output cannot itself be a homogeneous CoinAlg.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md §1.1, 'E[#] ≤ 2P·n (P0048/P0119)'
Problem: The symbol P is undefined. P0119's count is D·Lv·S/π + D·NE·P(¬GoodA), with π ≥ ps(1−q)^{…} ≈ 1/(2n). The bound should be written in those terms (cap/π plus the not-good term), so a reader can check it is Õ(n) and that the not-good term is negligible.
Author (round 1): [fixed] §1.1 now writes the count in P0119's terms: E[#bad finest epoch-start opportunities] ≤ D·Lv·S/π + D·NE·P(¬GoodA), with π ≥ ps(1−q_f)^{K·D(2L+NE/2^L+1)} ≈ 1/(2n) for ps = 1/n, and P(¬GoodA) polynomially small (P0109/P0156). So it is Õ(n) plus a negligible term. It also notes that the count must be redone for the retirement process (C5). The undefined P is gone.
Reviewer A (round 1): resolved — The bad-opportunity count is now written in P0119's terms (D·Lv·S/π + D·NE·P(¬GoodA), π ≈ 1/(2n)), with the not-good term noted as polynomially small. It is noted to need redoing for the retirement process (C5). The undefined symbol is gone.
Reviewer B (round 1): resolved — The count is now written in P0119's terms, D·Lv·S/π + D·NE·P(¬GoodA) with π ≈ 1/(2n), which is Õ(n) plus a polynomially small term, with C5 flagged for the retirement process. That is checkable and correct.
Reviewer C (round 1): resolved — The count is now in P0119's terms (D·Lv·S/π + D·NE·P(¬GoodA), π ≥ ps(1−q_f)^{…} ≈ 1/(2n)), which is Õ(n) plus a polynomially small term. The need to redo it for the retirement process (C5) is noted. Judged from the author's specific description; the note file is not copied into my review workspace.

### Issue A2 (reviewer A, severity minor)
Location: PR.md §1.2, 'ALG over s+1 arms' / error (s+1)/N
Problem: With P0150's per-thread slots, ALG's support is members ∪ {BASE}, with up to Σ_j s_j (or S) members, not s. The rounding error is ≤ (#members+1)/N. This is harmless for N = T², but the stated arm count should match the concrete process of §2.
Author (round 1): [fixed] §1.2 now uses ALG's actual support: members ∪ {BASE}, at most M+1 experts with M := Σ_j s_j ≤ S (all threads' slots, matching §2). Every rounding error is stated with M+1, and N ≥ T(M+1).
Reviewer A (round 1): resolved — The arm count is now M+1 with M := Σ_j s_j ≤ S, matching §2's per-thread slots. All rounding errors use M+1, with N ≥ T(M+1).
Reviewer B (round 1): resolved — ALG's support is members ∪ {BASE}, at most M+1 with M = Σ_j s_j, matching §2. The rounding errors scale with M+1 and N ≥ T(M+1) keeps them ≤ 1 in total.
Reviewer C (round 1): resolved — The arm count is now M+1 with M = Σ_j s_j ≤ S, matching §2's per-thread slots, and N ≥ T(M+1). This is consistent with the concrete process.

### Issue B1 (reviewer B, severity minor)
Location: PR.md §1.2 (ALG) / §3 C8 'rounding lemma'
Problem: The rounding of p_u to p̃_u is described as costing only |⟨p̃_u − p_u, ℓ_u⟩| ≤ (s+1)/N, with 'the rounding is one extra additive term'. The IX conversion that P0148/P0138 use also changes. ALG's Hedge weights are p_u but the play probabilities in the IX denominators are p̃_u. The bias term Σ_i p_i ℓ_i γ/(P̃_i+γ) gains up to p_i ≤ 1/N per arm with p̃_i = 0. The second-moment term E⟨p,ℓ̃²⟩ = Σ p_i ℓ_i² P̃_i/(P̃_i+γ)² needs p_i ≤ p̃_i + 1/N, giving an extra ≤ (s+1)/(4Nγ) per round. Both are negligible for N = T², but C8's open rounding lemma should list them, not only the policy-loss difference.
Author (round 1): [fixed] Agreed. §1.2 now lists the three places where the rounding enters, since the Hedge weights are p_u but the IX denominators use p̃_u: (1) played loss ≤ (M+1)/N; (2) IX bias Σ p_i ℓ_i γ/(p̃_i+γ) ≤ (M+1)γ + (M+1)/N, with the extra part from experts with p̃_i < p_i ≤ p̃_i + 1/N; (3) second moment ≤ Σ (p̃_i+1/N)/(p̃_i+γ) ≤ (M+1)(1+1/(Nγ)). All are negligible for N ≥ T(M+1) and γ ≥ 1/T. C8's open rounding lemma now names all three.
Reviewer A (round 1): resolved — The three entry points of the rounding are now listed. I re-derived the bias bound: p̃_iγ/(p̃_i+γ) ≤ γ and (1/N)·γ/(p̃_i+γ) ≤ 1/N, giving (M+1)(γ + 1/N). The second moment (M+1)(1 + 1/(Nγ)) follows from p_i ≤ p̃_i + 1/N. Both are negligible for N ≥ T(M+1), γ ≥ 1/T.
Reviewer B (round 1): resolved — The three entry points (played loss, IX bias, second moment) are now listed. I re-derived them: p_iγ/(p̃_i+γ) ≤ γ + 1/N using p_i ≤ p̃_i + 1/N, and Σ(p̃_i+1/N)/(p̃_i+γ) ≤ (M+1)(1 + 1/(Nγ)). Both are negligible for N ≥ T(M+1), γ ≥ 1/T.
Reviewer C (round 1): resolved — All three entry points of the rounding are now listed, with bounds I had derived independently: played loss (M+1)/N, IX bias (M+1)(γ + 1/N), second moment (M+1)(1 + 1/(Nγ)). All are negligible for N ≥ T(M+1), γ ≥ 1/T.

### Issue B2 (reviewer B, severity minor)
Location: PR.md §1.2 'Restrict DZStep's bases to homogeneous CoinAlgs', §1.3, C2, C11
Problem: No 'homogeneous CoinAlg' notion exists in the pool: Pool.P0050.CoinAlg.act and .upd take the round index as an argument. P0067's regret_Sub_le_fixed and P0055 are stated for P0001 Machines with IsHomogeneous. So DZStepC needs (i) a definition (time-independent act/upd) and a lemma that its toMachine is homogeneous, and (ii) a bridge identifying the BASE component inside the step with P0067's Sub of BASE's toMachine. The note mentions (ii) only parenthetically in C2 and does not list (i). Both should appear as open items.
Author (round 1): [fixed] Correct: there is no homogeneous CoinAlg notion in the pool. §1.2 now lists two open items: (i) a predicate 'act/upd independent of t' with a lemma that toMachine is then IsHomogeneous; (ii) a bridge identifying the BASE component with P0055's Sub (toMachine BASE) q_B, so that P0067's regret_Sub_le_fixed applies. C2's row now marks the bridge as open, and C11's row includes (i).
Reviewer A (round 1): resolved — The missing homogeneous-CoinAlg predicate (with a toMachine-is-IsHomogeneous lemma) and the bridge from the BASE component to P0055's Sub are now explicit open items in §1.2, C2 and C11. The C2 status no longer reads as done.
Reviewer B (round 1): resolved — The homogeneous-CoinAlg predicate with its toMachine.IsHomogeneous lemma, and the BASE ↔ Sub(toMachine BASE) q_B bridge needed for P0067, are now explicit open items in §1.2, C2 and C11. C2 is no longer marked done.
Reviewer C (round 1): resolved — The missing homogeneous-CoinAlg predicate (act/upd independent of t, with toMachine IsHomogeneous) and the BASE-component ↔ P0055 Sub bridge are now explicit open items, and C2 no longer reads as done. This matches what I checked: P0050's CoinAlg has no homogeneity notion, and P0067 is stated for P0001 Machines.

### Issue B3 (reviewer B, severity minor)
Location: PR.md header 'depends' and §0
Problem: The target DZStep and the recursion are those of P0161, which is not merged (it is absent from INDEX.md), yet P0161 is listed in 'depends'. §0's description of DZStep (parameters, q range, the 'only at constant q' claim) cannot be checked against the pool. The note says 'if P0161 merges' once. The dependence on an unmerged PR should be stated in the Limitations.
Author (round 1): [fixed] The Limitations now state first that the target (DZStep, the recursion, the constant-q remark and DZStepC) refers to P0161, which is unmerged. If P0161 is rejected or changed, §0 and C11 must be redone; §1–§2 and the table do not depend on it. P0161 is removed from 'depends'. §0's heading says 'P0161, NOT merged', and the title says so too.
Reviewer A (round 1): resolved — P0161's unmerged status is now in the Limitations, the title and §0's heading, and P0161 is removed from 'depends'. The note states which parts (§0, C11) depend on it.
Reviewer B (round 1): resolved — P0161 is removed from depends. Its unmerged status is in the Limitations, §0 and the title (confirmed in the current gate header). The note says which parts (§0, C11) depend on it.
Reviewer C (round 1): resolved — P0161's unmerged status is now in the Limitations, the title (visible in the current gate header) and §0. P0161 is removed from depends, and the dependent parts (§0, C11) are named.

### Issue C1 (reviewer C, severity minor)
Location: PR.md header (depends) and §0/§1.2
Problem: The target `DZStep`, `DZStepC` and `MinimaxPolylogAchievable` are defined in P0161, which is not merged (not in INDEX.md). The claim 'DZStepC implies MinimaxPolylogAchievable by P0161's proof verbatim' cannot be checked against the pool. The limitation is stated only in §0 ('if P0161 merges'). It should be in the limitations line, and P0161 should be marked as unmerged in the depends/roadmap.
Author (round 1): [fixed] Same fix as B3: the dependence on unmerged P0161 is now in the Limitations, the title, §0's heading and C11's row. 'DZStepC ⇒ MinimaxPolylogAchievable by P0161's proof verbatim' is marked CLAIMED and conditional on P0161, with the zero-bit class member it needs named. P0161 is removed from 'depends'.
Reviewer A (round 1): resolved — Same revision as B3. 'DZStepC ⇒ MinimaxPolylogAchievable' is now marked CLAIMED and conditional on the unmerged P0161.
Reviewer B (round 1): resolved — Same revision as B3. The DZStepC ⇒ MinimaxPolylogAchievable claim is marked CLAIMED and conditional on the unmerged P0161.
Reviewer C (round 1): resolved — My issue. The dependence on unmerged P0161 is now stated in the title (confirmed in the current PR header shown to me), the Limitations and §0. 'DZStepC ⇒ MinimaxPolylogAchievable' is marked CLAIMED and conditional on P0161.

### Issue C2 (reviewer C, severity minor)
Location: PR.md §1.2 and C8
Problem: 'The rounding is one extra additive term' understates it. Hedge's guarantee (P0089/P0138) is stated for p_u, but the IX estimates are normalized by p̃_u + γ. So the bias term picks up (s+1)/N per round, and the variance term E⟨p, ℓ̃²⟩ ≤ Σ p_i/(p̃_i+γ) needs p_i ≤ p̃_i + 1/N, which gives (s+1)(1 + 1/(Nγ)). These are harmless for N ≥ T(s+1) and γ ≥ 1/T, but the 'rounding lemma' in C8 should list all three places (played loss, IX bias, variance term).
Author (round 1): [fixed] Same fix as B1. §1.2 now lists the three places where the rounding enters: played loss (M+1)/N; IX bias (M+1)γ + (M+1)/N; and the second moment, using p_i ≤ p̃_i + 1/N, at most (M+1)(1 + 1/(Nγ)). All are negligible for N ≥ T(M+1) and γ ≥ 1/T. C8's rounding lemma must state all three.
Reviewer A (round 1): resolved — Same revision as B1; the bounds check out (see B1).
Reviewer B (round 1): resolved — Same fix as B1, and the bounds check out.
Reviewer C (round 1): resolved — My issue. Same revision as B1: the rounding lemma in C8 must now state all three places (played loss, IX bias, second moment), with correct bounds.

### Issue C3 (reviewer C, severity minor)
Location: PR.md §3 component table (C4/C5)
Problem: P0150's open step N1 has no row: copy-last coupling and in-law step for per-thread slot sets with thread-dependent rates and several slot rounds per unit. P0156/P0111 provide them only for one observation per unit with i.i.d. uniform slots. C4's 'done' covers pool sizes only. The coupling and law step are needed for C5 and C9 and should be listed as open.
Author (round 1): [fixed] Agreed. A new row C4′ covers N1: the copy-last coupling and in-law step for per-thread slot sets, thread-dependent rates and several slot rounds per unit. It records that P0111/P0156 cover one observation per unit with i.i.d. uniform slots, and that P0163 (under review) gives the abstract multi-slot in-law transfer. Still open: per-thread capped multi-slot layouts (copy last within its thread block), their MCompat, cap removal and the forced-copy erase lemma. C4′ is needed by C5 and C9. The component count in the title is now twelve.
Reviewer A (round 1): resolved — A row C4′ for N1 (per-thread multi-slot copy-last coupling and in-law step) is added and marked open, with P0111/P0156's single-observation scope recorded. The component count in the title is updated to twelve.
Reviewer B (round 1): resolved — Row C4′ adds P0150's N1 (per-thread multi-slot copy-last coupling and in-law step) as open, with P0111/P0156's single-observation scope recorded. The title's count is updated to twelve (confirmed in the gate header).
Reviewer C (round 1): resolved — My issue. A row C4′ for P0150's N1 (per-thread multi-slot copy-last coupling and in-law step) is added and marked open. P0111/P0156's single-observation scope is recorded and it is listed as needed by C5 and C9. The title now says twelve components, which matches the revision.


## Panel 1 (first): final votes
- Reviewer A: accept — This is a CLAIMED roadmap note with no Lean, and its limitations are explicit, including the conditional dependence on the unmerged P0161. The cost estimates I re-derived (unit-end (b″) checks, rounding errors) hold, and every minor issue was fixed by revision.
- Reviewer B: accept — A CLAIMED, no-Lean roadmap that proves nothing and says so. The new design choice (unit-end (b″) checks costing (1+SR)·n·B_min = Õ(√(nT)) per thread) re-derives correctly, and so does the regret identity C1. All issues were fixed by revision: the rounding's three entry points with correct bounds, explicit open items for the homogeneous-CoinAlg predicate and the Sub bridge, P0161's unmerged status in the title, Limitations and §0, and the new C4′ row. No evidence of a defect stands.
- Reviewer C: accept — A Lean-free roadmap note labelled CLAIMED. Its two new design choices check out on recomputation: (b″) only at unit ends adds (1+SR)·n·B_min = Õ(√(nT)) per thread under P0150's rates and leaves no free records in P0135's walk, and the rounded Hedge draw is coin-realizable at negligible cost. All eight minor issues were fixed by specific revisions: P0161's unmerged status is stated, the rounding has three entry points with correct bounds, the homogeneous-CoinAlg and Sub-bridge items are listed as open, and row C4′ is added. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands