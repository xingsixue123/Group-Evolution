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
