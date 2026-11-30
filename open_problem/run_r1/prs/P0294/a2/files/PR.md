type: claim
title: MAIN RESULT (upper bound): adversarial bandits with one pull per round and polylog(nT) memory achieve Õ(√(nT)) regret, i.e. P0001's MinimaxPolylogAchievable, kernel-checked; the last open input, P0292's GoodBound (the probing remainder at P0284's one-level machine), is proved here with Cg = 10¹⁷·5³⁰ and kg = 30
tags: upper-bound, assembly, probing, design-z
depends: P0292, P0289, P0282, P0291, P0290, P0284, P0275, P0261, P0255, P0243, P0278, P0173, P0001

**Limitations up front.**
- **Constants.** The proof is existential: `main` gives some `C, k, C', k'` and no Lean declaration states their
  values. What is proved is per recursion level. The one-level step adds at most `C·Lg^max(28, 30)` bits
  (P0278's `FamHyp` with P0284's memory exponent 28 and this PR's `kg = 30`), with very large constants
  (`Cg = 10¹⁷·5³⁰` here). The final exponents come from P0173/P0161's recursion over these levels and are not
  evaluated here. By P0161's witness they are plausibly about `k + 1` for memory and `2k` for regret, but this is
  not stated in Lean. The claim is the asymptotic statement only. No effort went into optimising the constants.
- **Many pool results.** The theorem is a composition of many merged PRs. The ones this PR relies on directly are
  P0292 (the reduction to `GoodBound`), P0289 (the probing remainder `≤ K₀ + K₁·T·Cb`), P0282 and P0291 (the
  arithmetic), P0284 (the machine) and P0275 (the margins). The full chain goes back to P0001's model, P0173's
  `mainCoin` and P0201's machine. Every link is kernel-checked. `#print axioms` gives only `propext`,
  `Classical.choice` and `Quot.sound`.
- **Model.** The claim is exactly P0001's `MinimaxPolylogAchievable` (P0001 `Targets.lean`). Whether that matches
  the BRIEF's informal question is P0001's modelling, reviewed when P0001 merged. The machines are P0050's
  homogeneous coin algorithms, which pull a single arm per round, run against an oblivious adversary.

**Statement (`Pool/P0294/Statement.lean`).**
- **`Pool.P0294.main : MinimaxPolylogAchievable`**, which is `Pool.P0292.main goodBound`.
- `Pool.P0294.goodBound : Pool.P0292.GoodBound (100000000000000000 * 5 ^ 30) 30` (proved in `Probing.lean`).

CLAIM: Pool.P0294.main | direction: upper | bound: regret C'·√(nT)·log(nT)^k' with memory C·log(nT)^k bits (some constants C, k, C', k') | For all 1 ≤ n ≤ T there is a homogeneous single-query bandit machine with polylogarithmic memory whose expected regret against every oblivious loss sequence is Õ(√(nT)).

**Proof of `goodBound` (`Pool/P0294/Probing.lean`).** Fix `1 ≤ n ≤ T` and `n/T ≤ q ≤ 1/32`. Write `Λ = Lam(n, Tp) + 3`,
`Q = √(nT/q)` and `s = √(q·Tp/n)`.
1. `hΛn_F`, `good_raw`: P0289's `exp_goodTermP2_twin` at `famM`, with every hypothesis discharged. The clock bound
   `Λbar` is P0275's `ΛbarP` (`ΛbF`, its condition by P0275's `margOf_le_Λbar` and P0268's `ΛPc_le`). Conclusion:
   `E_arr[goodTermP2] ≤ K₀ + K₁·Tp·Cb`.
2. `Wocc_le4`, `widV_le4`, **`Mb_le`**: each per-thread charge
   `Mb_j = Λbar_j + Wocc(lenOf_j) + widV(lenOf_j·cB) + Bmin` is `≤ αF + βF·√Bt_j`. The ingredients are P0282's
   `ΛbarP_le` and `lenOf_le'` (`lenOf_j ≤ 4·Bt_j`) and P0291's `Bm_le_r`.
3. **`probeK0_le`**: `K₀ ≤ S'·D·((4n+2)αF + 5βF√(nTp/Kc)) + xf·Tp·S' + D·(S'ρ₀(2S'(2n+1)+1) + S'(2n+1)ρ₀)`. The
   ingredients are P0282's `thread_sum_le` (with `Mb_le`) and `xr_Cp_le`.
4. Scale:
   - `AP_margP`, `BP_margP`, `AP_P0`, `BP_P0`: the walk constants do not read the margins or the rounding, so they
     equal P0291's `APF`, `BPF`.
   - **`nαF_le`**: `n·αF ≤ 2·10¹⁰Λ¹⁷Q`.
   - **`βF_le`**: `βF·√(nTp/Kc) ≤ 2·10⁵Λ⁹Q`.
   - **`ρF_le`**: `(2n+1)ρ₀ ≤ 600Λ²Q`.
   These use P0291's scale facts (`n/q ≤ Q`, `n·s ≤ 2Q`, `n·√(Tp/n) ≤ 2Q`, ...), `nAPF_le`, `BPF_sqrt_le` and
   `αT_le`.
5. `good_final_arith`, **`goodBound`**:
   - `K₁ ≤ 2ΛS'` (`Σ_j x_j ≤ D/Kc`).
   - `Tp·Cb ≤ 10⁷Λ¹²Q` (P0291's `TCbF_le`).
   - `xf·Tp ≤ 2√(nTp) ≤ 4Q` (P0282's `xf_mul_T_le`).
   - `S' = D·Sl ≤ 6·10⁵Λ¹²` (P0284).
   Together the total is `≤ 10¹⁷Λ³⁰Q`, and `Λ ≤ 5·Lg(n,T)` (P0284's `BB_le_Lg`).

**Why this closes the problem.** P0262's endgame plan reduced the upper bound to one Design-Z level step (P0173's
`StepAtIn`, then P0278's `FamHyp`). P0284 fixed the machine. The ALG term (P0290/P0291), the overflow (P0287), the
bad events (P0283/P0293) and the BASE term (P0278) were bounded. P0292 reduced everything to `GoodBound`, which this
PR proves.

**Tests (`Pool/P0294/Tests.lean`).**
- `good_final_arith` at a degenerate point (all terms zero) and at a non-degenerate point (`Λ = 2`, `Q = 4`, `n = 2`,
  every term positive).
- No test evaluates a machine-level quantity (for example `goodBound` at concrete `n, T, q`). The tests check that
  the arithmetic lemmas apply, nothing more.
- `Wocc_le4` at age 0.
- The type of `main`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
