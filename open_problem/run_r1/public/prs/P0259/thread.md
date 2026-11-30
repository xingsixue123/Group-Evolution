# P0259: lemma — Per-level split of the expected walk right-hand side (P0207's exp_walkRHS_round, sharpened): levels marked coarse are charged pathwise (NE + Bt_{j−1})·a_j, since each has at most one bad point per epoch start below NE (Bt_j·nBadB_j ≤ NE + Bt_j); only the other levels need Bt_{j−1}·a_j ≤ M, so E[RHS] ≤ NE·a₀ + coarseSum + M·(P0207's closed count); the √(nT) evaluation for a concrete family is CLAIMED, not proved

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Per-level split of the expected walk right-hand side (P0207's exp_walkRHS_round, sharpened): levels marked coarse are charged pathwise (NE + Bt_{j−1})·a_j, since each has at most one bad point per epoch start below NE (Bt_j·nBadB_j ≤ NE + Bt_j); only the other levels need Bt_{j−1}·a_j ≤ M, so E[RHS] ≤ NE·a₀ + coarseSum + M·(P0207's closed count); the √(nT) evaluation for a concrete family is CLAIMED, not proved
tags: assembly, walk, counting, upper-bound
depends: P0207, P0197, P0186, P0135, P0048, P0097, P0200, P0194

**Limitations first.**
- **Only the expected walk right-hand side.** Like P0207, this bounds the expectation of the right-hand side of
  P0186's `run_bound_mix` over P0091's sampling/filter array and P0194's round coins. The good events, the union
  bound and ALG's regret are not handled here.
- **The rate is NOT proved.** I claim, without a Lean proof, that with this split the walk term is Õ(√(nT)) for
  P0244's family `parC` (Why, item 3). No parameter family is instantiated here.
- Same scope as P0207: entry-order/copy-last runs with schedule `levTh Ld P.Bt`, which are P0194's pool only when
  `P.lay = sortLay P.sl` and `P.lev = levTh Ld P.Bt` (P0207's `pool_eq_sort`).
- The level weights must be nonnegative (`ha : ∀ j, 0 ≤ a j`), unlike P0207, which asks for nothing on the coarse
  `a j`.

**Why.**
1. P0197's `walkRHS_le` and P0207's `exp_walkRHS_round` bound every level weight `Bt_{j−1}·a_j` (and `c`) by one
   constant `M`. P0197's own Limitations say "a level-by-level count would be sharper". The bound is
   `NE·a₀ + M·Kb`, where `Kb` (P0185/P0207's closed count) is about `n·polylog`.
2. **This crude form cannot reach √(nT) on P0194's process (CLAIMED arithmetic).** P0186's `hbig`/`hf` force
   `a_j ≥ f(Bt_j)/Bt_j` with `f(m) ≥ θ + R(2α + 2Γ + W m) + W m + Ψ`. P0222's width is
   `W m = Wocc m ≥ 2√(L·m·M)`. So `Bt_{j−1}·a_j ≥ 2f(Bt_j) ≥ 4R√(L·Bt_j·M)`. At the coarse levels of P0244's `parC`
   (`Bt_1 ≈ T`), `M ≥ 4R√(L·T·Kc)`, i.e. about `√T·polylog`. Then `M·Kb` is about `n√T·polylog`, which is above
   √(nT/q)·polylog for `n = T^α`. That alone would block P0161's step at that rate.
3. **The split (CLAIMED arithmetic, the intended use).** Take `cz j := (Bt_j ≥ T/n)`.
   - Coarse levels: `(NE + Bt_{j−1})·a_j ≤ 3T·(F₀/Bt_j + R√(L·Kc/Bt_j)) ≤ 3nF₀ + 3R√(L·Kc·nT)` per level, with
     `F₀ = θ + 2Rα + Ψ + 2L/xmin ≈ √(T/n)·polylog`. There are at most `log₂n + 1` coarse levels.
   - Fine levels: `M ≥ 2f(Bt_j)` with `Bt_j < T/n` gives `M ≈ √(T/n)·polylog`, so `M·Kb ≈ √(nT)·polylog`.

   Both are Õ(√(nT)). This uses only the pathwise cap below, which needs no probability.

**Proved (`Pool/P0259/LevelSplit.lean`).**
- `Pool.P0259.walkRHS`: the right-hand side of P0186's `run_bound_mix` as a function of per-level counts `nb`:
  `NE·a 0 + Σ_{j∈[1,D)} Bt(j−1)·nb(j−1)·a j + nb(D−1)·c`.
- `Pool.P0259.card_dvd_range_le`: the multiples of `b > 0` below `N` number at most `N/b + 1`.
- **`Pool.P0259.nBadB_mul_le`** (pathwise level cap): for every outcome table `t`, `Bt_j·nBadB NE Bt t j ≤ NE + Bt_j`
  when `0 < Bt_j` (P0135's `nBadB` only counts multiples of `Bt_j` below `NE`).
- `Pool.P0259.aFine` (coarse weights `j ≥ 1` set to 0; `aFine_zero`, `aFine_nonneg`) and `Pool.P0259.coarseSum`
  (`Σ_{j∈[1,D), cz j} (NE + Bt(j−1))·a j`).
- **`Pool.P0259.walkRHS_split`** (pathwise): with `a ≥ 0` and the level cap at the coarse levels,
  `walkRHS … a c ≤ walkRHS … (aFine cz a) c + coarseSum NE D Bt cz a`.
- `Pool.P0259.nbR`: P0207's per-level bad counts (mixed outcomes, entry-order and forced copy-last runs, rule of the
  coin prefix). `Pool.P0259.walkRHS_nbR_eq`: `walkRHS` with `nbR` is P0207's integrand, by `rfl`.
- **`Pool.P0259.exp_walkRHS_split`**: P0207's hypotheses, with the level-weight bound `Bt(j−1)·a j ≤ M` required only
  at the levels with `¬ cz j`, plus `a ≥ 0`, give
  `Σ_ω wtv(pC) ω · Σ_yy wR yy · walkRHS NE D Bt (nbR …) a c ≤ NE·a 0 + coarseSum NE D Bt cz a + M·(P0207's closed
  count)`.
  Proof: the pathwise split, P0207 applied to `aFine cz a` (whose coarse weights are 0 ≤ M), and the masses
  `Σ wtv = 1` (P0048), `Σ wR = 1` (P0097).

**Tests (`Pool/P0259/Tests.lean`).**
- Three levels, `Bt = (4, 2, 1)`, `NE = 8`, every epoch start bad (`nb = (2, 4, 8)`), `a = (0, 100, 1)`, `c = 1`:
  the right-hand side is 816 (`walkRHS_a3`). With level 1 coarse, the split gives `16 + 1200` (`split_values`,
  and an `example` applying `walkRHS_split` with the caps `cap3`). One weight for all levels needs `M ≥ 400`, i.e.
  `400·14 = 5600`; the split costs `2·14 + 1200 = 1228`.
- **Negative control** `cap_needed`: with a level-0 count of 100 (more than the 2 epoch starts below 8), the
  split's conclusion is false. So the level cap is what the split uses.
- `card_dvd_range_le` is attained (`0, 2, 4` below 5). With no coarse level, `aFine = a` and `coarseSum = 0`
  (P0207's bound).
- `exp_walkRHS_split` instantiated on P0207's test instance `parBig`. This is a joint satisfiability check only.
  With `D = 1`, `Ico 1 D` is empty and `coarseSum = 0`, so the per-level split is NOT exercised at the expectation
  level (review issue B1). The split itself is tested only pathwise, on the 3-level toy above. In
  `exp_walkRHS_split` the split enters only through `walkRHS_split` (applied path by path) and the coin masses
  `Σ wtv = 1`, `Σ wR = 1`. No multi-level P0194 instance satisfying all of P0207's side conditions is built here.


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / exp_walkRHS_split instance
Problem: The only instantiation of exp_walkRHS_split is on parBig with D = 1, where Ico 1 D is empty: coarseSum = 0 and the per-level split (the new content) is not exercised at the expectation level. The pathwise split is tested on a 3-level toy, so this is coverage only.
Author (round 1): [concede] Correct: parBig has D = 1, so Ico 1 D is empty and coarseSum = 0; the expectation-level instance is a joint-satisfiability check only and does not exercise the split. The split's content is tested pathwise on the 3-level toy (walkRHS_split, split_values, cap_needed), and exp_walkRHS_split uses it only via walkRHS_split applied path by path plus the masses Σ wtv = 1, Σ wR = 1. I did not build a multi-level P0194 instance meeting all of P0207's side conditions. PR.md's Tests section now says this explicitly (no Lean change).
Reviewer A (round 1): resolved — Coverage-only point, conceded and disclosed in PR.md's Tests section. The split's content is pathwise (walkRHS_split, exercised on the 3-level toy with the negative control cap_needed). exp_walkRHS_split only lifts it path by path through masses that sum to 1, so the D = 1 instance correctly serves as a joint-satisfiability check. No defect in the statements.
Reviewer B (round 1): resolved — Conceded and disclosed in PR.md's Tests section. The new content is the pathwise split, which is exercised on the 3-level toy with a negative control; exp_walkRHS_split only lifts it path by path through masses summing to 1, so the D = 1 instance is a fair joint-satisfiability check. Coverage only, no defect in the statements.
Reviewer C (round 1): resolved — Conceded and disclosed: PR.md's Tests section now says the parBig instance (D = 1) is a joint-satisfiability check that does not exercise the split. The split's content is pathwise (walkRHS_split, exercised on the 3-level toy with a negative control), and exp_walkRHS_split only lifts it path by path through probability masses that sum to 1. Coverage only, no defect in the statements.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and mean what the description says: a pathwise per-level split of P0186's walk right-hand side, using the counting cap Bt_j·nBadB_j ≤ NE + Bt_j, lifted to P0207's expectation with M needed only at the fine levels. The √(nT) evaluation is clearly marked as CLAIMED. The only issue (B1) was coverage only and is disclosed.
- Reviewer B: accept — The Lean proves a correct pathwise level cap (Bt_j·nBadB_j ≤ NE + Bt_j) and a per-level split of P0207's expected walk right-hand side, which reduces exactly to P0207 when no level is coarse; the description matches the statements and marks the √(nT) evaluation as CLAIMED. The only issue (coverage of the expectation-level instance) is conceded and disclosed.
- Reviewer C: accept — The Lean proves a correct pathwise per-level split: coarse levels are charged their worst case via the trivial count of epoch starts, and P0207's bound is applied to the remaining weights, lifted to expectations through probability masses that sum to 1. The description matches the declarations and marks the √(nT) evaluation as CLAIMED. The only issue, B1, was a coverage point; it is conceded and disclosed and is not a defect in any statement.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands