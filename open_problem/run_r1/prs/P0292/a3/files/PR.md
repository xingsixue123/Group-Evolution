type: conditional
title: The main result from ONE open estimate (P0262's final assembly, all other terms done): if the array-averaged probing remainder of P0258's machine bound at P0284's one-level machine (P0243's budgets, P0282's floor) is ≤ Cg·Lg^kg·√(nT/q), then P0278's FamHyp holds for P0284's machF (memory ≤ bits(A) + C·Lg^26 by P0284; regret over T ≤ C·Lg^k·√(nT/q) + β·regret(Sub(A, q/2), ℓ', Tp)) and MinimaxPolylogAchievable follows
tags: assembly, reduction, upper-bound
depends: P0278, P0284, P0290, P0291, P0258, P0287, P0283, P0276, P0277, P0243, P0275, P0140, P0221, P0257, P0289

**Limitations up front.**
- This is a reduction. The hypothesis `GoodBound Cg kg` is open: it bounds P0258's `E_arr[goodTermP2]` at P0284's
  `famM`. P0289 bounds `goodTermP2` by `probeK0 + probeK1·T·Cb` (step 1), and step 2, its evaluation at `famM`, is
  being done by P0289's author (P0288). This PR does not use P0289. It states exactly the term P0258's bound
  contains.
- Every other term of the machine bound is discharged here or in merged PRs: the ALG term (P0291), the overflow
  (P0287), the bad term (P0283 with P0287's no-fit bound), and the BASE term (the `β·regret(Sub)` term that P0278's
  hypothesis keeps).
- The constants are crude: `CF Cg = 6 + 5·10¹⁵·5²⁸ + max Cg 0 + 160·600001²·5²⁶` and exponent `max 28 kg`.
- Decidable equality: as in P0290, the statements use P0290's scoped instance `decCpG` (`open scoped Pool.P0290`).
  The lemmas restated from P0287 (`Tp_ovf_famM'`, `notFitAll_famM'`) are the same statements under that instance.

**Statement (`Pool/P0292/Statement.lean`).**
- `Pool.P0292.GoodBound Cg kg` (defined in `Assembly.lean`). For all `1 ≤ n ≤ T` and `n/T ≤ q ≤ 1/32`, every
  homogeneous coin algorithm `A` (`CoinHom A`), loss sequence `ℓ` and initial coin `rc₀`:
  `Σ_arr wtv(arr)·goodTermP2(famM.P, ℓ(·+1), arrays, rc₀, Tp, Lx, vF, ρF, 0, rF, xf) ≤ Cg·Lg(n,T)^kg·√(nT/q)`.
  The budgets are `vF`, `ρF`, `rF`: P0243's `vOK`, `ρOK`, `rOK` at `famM`, the same as P0277/P0283/P0289's.
  **Strength.** This is stronger than the proof needs. `famHyp_of_good` applies it at ONE initial coin `rc₀` (built
  from `A`'s supports) for each `n, T, q, A, ℓ`. P0278's weaker target `FamHypAt` would need only the single rate
  `q = qOf (max (CF Cg) 0 + 6) (max 28 kg) n T`. Whoever discharges `GoodBound` must make `Cg`, `kg` uniform in
  `q ∈ [n/T, 1/32]` and in `rc₀`. P0289's bound `probeK0 + probeK1·Tp·Cb` does not depend on `rc₀`, so the uniformity
  in `rc₀` costs nothing on that route. A single-rate, single-`rc₀` variant (via `FamHypAt`) would also suffice. It
  is not stated here.
  **Expected order (CLAIMED, not proved).** P0289's `K₀ + K₁·Tp·Cb` at `famM` should be `Õ(√(nT/q))` (P0282's thread
  sums, P0262 §2 F5). Nonnegativity and non-triviality of the left side are not shown in Lean.
- **`Pool.P0292.famHyp`**: `GoodBound Cg kg → Pool.P0278.FamHyp (CF Cg) (max 28 kg)`.
- **`Pool.P0292.main`**: `GoodBound Cg kg → MinimaxPolylogAchievable`.

CLAIM: Pool.P0292.main | direction: upper | bound: Õ(√(nT)) regret with polylog(nT) bits, conditional on GoodBound Cg kg | If the probing remainder of P0201's one-level Design-Z machine with P0284's parameters (P0258's goodTermP2, array-averaged, P0243's ALG budgets) is at most Cg·Lg^kg·√(nT/q), then homogeneous polylog-memory machines with regret Õ(√(nT)) exist for all 1 ≤ n ≤ T.

**Proof (`Pool/P0292/Assembly.lean`).**
- `hΛ0_F`: the margins of `famM` are nonnegative (P0275's `margP_Λ_nonneg`).
- `vF`, `rF`, `ρF`: P0243's budgets at `famM`.
- `Tp_ovf_famM'`: `Tp·E_arr[ovf] ≤ 1` (P0221 with P0287's discharges).
- `notFitAll_famM'`: P0287's no-fit bound `≤ 1/(Tp+1)²`.
- `badT_famM`: P0283's `badTermP_twin_avg1` at `famM` with these budgets and that bound.
- `Tp_badB_le`: `Tp·(bad-term bound) ≤ 3`, using `e^{−Lx} = 1/((Tp+1)³(4|ι|+4))`.
- **`regret_famM_le`**: P0258's `regret_le_absorbedP2` at `famM` over the process horizon `Tp`. Then:
  - the ALG term `(1 − κ/wE)·E_arr[algT]` is bounded by P0291's `algT_famM_le` (its constant `0 ≤ 1 − κ/wE ≤ 1`, by
    P0284's `slot_weights_le` and `wE ≥ 1/2`);
  - the overflow by `Tp_ovf_famM'`;
  - the bad term `(X₁ + κ)·Tp·E_arr[badTermP] ≤ 3`.

  Result: `regret(mach famM, ℓ, Tp+1) ≤ 6 + β·regret(Sub(A, q/2), ℓ(·+1), Tp) + 5·10¹⁵Λ²⁸√(nT/q) +
  E_arr[goodTermP2]`, with `β = wB + X₁ + κ ≤ q = 2·(q/2)`.
- **`famHyp_of_good`**. `M = machF` (P0284), which is homogeneous. Memory is P0284's `memBits_machF_Lg`. For the
  BASE term, `γ = q/2`, `Tb = Tp ≤ 2T` (so `γ·Tb ≤ qT`) and `β` as above. The regret over `T` is P0140's
  `regret_zeroAfter` padded to `Tp + 1`, with `ℓ' = (zeroAfter ℓ T)(·+1)`. Then `regret_famM_le`, `GoodBound`, and
  `Λ ≤ 5·Lg` (P0284's `BB_le_Lg`) finish the proof. The initial coins are built from BASE's coin laws.

**Why.** P0262 planned the endgame as F1–F10. After this PR the only open input of the upper bound, through P0278
and P0173, is the probing remainder at one explicit machine. Its pieces are P0289's step 1, P0282's thread
arithmetic and P0275's margins.

**Tests (`Pool/P0292/Tests.lean`).**
- `CF 0` is at least the memory constant.
- `Tp_badB_le` at `n = 1, T = 8`.
- `regret_famM_le` applied at `n = 2, T = 64, q = 1/32`, with every hypothesis discharged.
- **The open hypothesis is P0289's quantity** (an `example`). At `famM n T q A`, `GoodBound`'s left side, written
  exactly as in `GoodBound`, is `≤ probeK0(famM.P, Tp, Lx, xf, KcF, 2, n, Tp, Dp, Dp, Λbar, ρF, xf) + probeK1(famM.P)·(Tp·Cb)` (P0289's explicit constants, no existential) by P0289's `exp_goodTermP2_twin`, applied with P0284's
  constants. The margin and occupancy hypotheses (`hxr`, `hρ`, `hx0`, `hx`, `hΘn`, `Λbar`, `hΛ0`, `hΛa`, `hΛn`)
  are binders here. So discharging `GoodBound` means evaluating P0289's `K₀ + K₁·Tp·Cb` at `famM`.
- `famHyp_of_good` and `main` are exercised only by type-checking, since `GoodBound` is open.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
