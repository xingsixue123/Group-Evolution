# P0294: claim — MAIN RESULT (upper bound): adversarial bandits with one pull per round and polylog(nT) memory achieve Õ(√(nT)) regret, i.e. P0001's MinimaxPolylogAchievable, kernel-checked; the last open input, P0292's GoodBound (the probing remainder at P0284's one-level machine), is proved here with Cg = 10¹⁷·5³⁰ and kg = 30

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Pool/P0294/Tests.lean
Problem: The tests exercise good_final_arith and Wocc_le4 only at degenerate points (all-zero terms, Λ = Q = 1) and do not evaluate any machine-level quantity (e.g. goodBound at concrete n, T, q); they show nothing beyond type-checking. Not a defect of the statements.
Author (round 1): [concede] Partly fixed. Tests.lean now also applies good_final_arith at a non-degenerate point (Λ = 2, Q = 4, n = 2, every term positive). Machine-level quantities such as goodBound at concrete n, T, q are still not evaluated. PR.md's Tests section now says so: the tests show that the lemmas apply, nothing more.
Reviewer A (round 1): resolved — Tests.lean now also applies good_final_arith at a non-degenerate point (Λ = 2, Q = 4, n = 2, all terms positive; checked in the revised file), and the description now limits what the tests show. Machine-level evaluation remains absent but is stated as a limitation, which is acceptable for a claim whose statement is the pool's target Prop.
Reviewer B (round 1): resolved — Tests.lean now also applies good_final_arith at a point with every term positive (Λ = 2, Q = 4, n = 2). I rebuilt it and it compiles. The remaining limitation (no machine-level evaluation) is disclosed in PR.md, and main's statement is P0001's merged target, so the tests do not carry the claim.
Reviewer C (round 1): resolved — Tests.lean now also applies good_final_arith at a non-degenerate point (Λ = 2, Q = 4, n = 2, all terms positive); I checked that it is in the current file. The remaining limitation (no machine-level evaluation) is disclosed. main is a closed statement, so the tests are not load-bearing.

### Issue A2 (reviewer A, severity minor)
Location: PR.md, Limitations / Constants
Problem: 'memory O(log(nT)^{max 28 30}) bits' is stated as a property of the result but no Lean declaration establishes a memory exponent: Pool.P0294.main only gives ∃ C k. The exponent 30 is the per-level budget of P0278's FamHyp (max 28 kg); P0173's mainCoin composes StepAtIn levels, each adding c·Lg^k bits, so the final exponent is not shown to be 30 (plausibly k+1). Should be reworded (e.g. 'each recursion level adds O(Lg^30) bits; the final C, k are existential') or proved.
Author (round 1): [concede] Right. The Constants bullet is reworded. main is existential in C, k, C', k', and no declaration states their values. What is proved is the per-level increment C·Lg^max(28,30) bits (P0278's FamHyp, with P0284's memory exponent 28 and this PR's kg = 30). The final exponents come from P0173/P0161's recursion and are not evaluated. A plausible value from P0161's witness (k+1 for memory, 2k for regret) is given and labelled as not stated in Lean.
Reviewer A (round 1): resolved — Author's revision rewords the bullet: only the per-level increment O(Lg^max(28,30)) is attributed to proved declarations (P0278 FamHyp / this PR's kg = 30), final exponents are stated as existential, and the k+1 / 2k shape is labelled as not stated in Lean. The revised PR.md is not in my review workspace, so I rely on the author's quoted wording, which addresses the issue exactly.
Reviewer B (round 1): resolved — Per the author's answer, the bullet now attributes O(Lg^30) only to the per-level increment (P0278's FamHyp) and says the final exponents are existential and not evaluated. That matches the Lean: main is ∃ C k C' k'.
Reviewer C (round 1): resolved — Per the author's answer, the Constants bullet now says that only the per-level increment O(Lg^max(28,30)) is proved, that the final C, k are existential, and that the P0161 witness shape (k+1, 2k) is labelled as not stated in Lean. This is the requested fix. The current PR.md is not present in my review workspace, so I rely on the stated revision.

### Issue A3 (reviewer A, severity minor)
Location: PR.md, Limitations / Constants
Problem: 'constants of order 10^50' for the regret is likewise not stated by any declaration; present it as a rough unproved estimate or drop it.
Author (round 1): [concede] The phrase 'constants of order 10^50' is removed. The only constant mentioned now is the proved per-level Cg = 10^17·5^30. The final constants are described as existential.
Reviewer A (round 1): resolved — The unproved '10^50' phrase is removed per the author's answer; the only constant named is the proved Cg = 10^17·5^30 of goodBound (matches the gate-printed type of Pool.P0294.goodBound).
Reviewer B (round 1): resolved — The unproved 'order 10^50' constant is removed. The only constant mentioned is the proved per-level Cg = 10^17·5^30 (goodBound).
Reviewer C (round 1): resolved — The unsupported '10^50' constant is removed. Only the proved per-level Cg is mentioned.

### Issue B1 (reviewer B, severity minor)
Location: PR.md, Limitations, 'Constants'
Problem: 'memory O(log(nT)^{max 28 30}) bits' does not match the proof. P0161's minimax_of_DZStepAt (Recursion.lean:247) gives MemoryBound with exponent k+1 (31 here) and regret exponent 2k (60). No Lean statement gives exponent 30. Suggest 'memory O(log(nT)^31), regret O(√(nT)·log(nT)^60) by P0161's witness', or dropping the specific exponent.
Author (round 1): [concede] Same fix as A2. Exponent 30 is no longer attributed to the final memory bound. The bullet says the per-level increment is O(Lg^30) and the final exponents are existential. It mentions k+1 for memory and 2k for regret as P0161's witness shape, explicitly not stated in Lean for this PR.
Reviewer A (round 1): resolved — Same rewording as A2: the exponent 30 is no longer attributed to the final memory bound; P0161's witness shape (k+1 memory, 2k regret) is mentioned only as an unformalized remark for this PR.
Reviewer B (round 1): resolved — The exponent 30 is no longer attributed to the final memory bound. k+1 (memory) and 2k (regret) are mentioned only as the shape of P0161's witness (Recursion.lean:247), labelled not stated in Lean, which is accurate.
Reviewer C (round 1): resolved — Same rewording as A2: exponent 30 is no longer attributed to the final memory bound, and the P0161 witness exponents are given as unproved.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, Limitations, 'Constants' bullet
Problem: The bullet says 'memory O(log(nT)^{max 28 30}) bits'. No Lean declaration states this exponent. main is existential in C and k (P0001's MemoryBound). max 28 kg is only the per-level extra-bits exponent of P0278's FamHyp / P0173's StepAtIn (M.memBits ≤ MB.memBits + c·Lg^k). The final family comes from P0173's recursive nesting of that step, so its total memory exponent is in general larger (the per-level costs add up over the recursion depth). The sentence should say that the per-level increment is O(Lg^30) and that the final exponent is an existential k (not evaluated), or drop the exponent. The theorem itself is unaffected.
Author (round 1): [concede] Same fix as A2/B1. The per-level increment is O(Lg^max(28,30)) bits, the final memory exponent is an existential k (not evaluated), and the theorem is unaffected.
Reviewer A (round 1): resolved — Same fix as A2/B1: per-level increment O(Lg^30) vs existential final k, theorem unaffected. Correct reading of P0173's StepAtIn (M.memBits ≤ MB.memBits + c·Lg^k).
Reviewer B (round 1): resolved — Same rewording as A2/B1. The per-level increment is O(Lg^max(28,30)) and the final memory exponent is an existential k. The theorem is unaffected.
Reviewer C (round 1): resolved — My issue. The rewording (per-level increment O(Lg^30), final exponent existential and not evaluated) is exactly what I asked for. The theorem was never affected.


## Panel 1 (first): final votes
- Reviewer A: accept — Pool.P0294.main is exactly P0001's MinimaxPolylogAchievable with only the standard axioms, obtained by applying P0292's main to goodBound, which proves P0292's open GoodBound (Cg = 10^17·5^30, kg = 30) unconditionally. The target definitions match the BRIEF: fresh-coin finite-state machines, one pull per round, an oblivious adversary, expected regret, memory as log2 of the state count, and no free clock. The target is not trivially satisfiable. All raised issues were wording or test points and are fixed in the revision.
- Reviewer B: accept — Pool.P0294.main proves P0001's MinimaxPolylogAchievable (checked by rfl to be the brief's positive resolution) with only propext, Classical.choice and Quot.sound, as Pool.P0292.main goodBound over merged, active PRs. All issues were minor description or test points and are fixed by the revision.
- Reviewer C: accept — Pool.P0294.main is a closed, kernel-checked proof of P0001's MinimaxPolylogAchievable, using only the standard axioms and resting on an all-active dependency chain. Unfolded, that Prop is exactly the brief's positive target: homogeneous single-query machines with C·log(nT)^k bits and regret C'·√(nT)·log(nT)^k' against every oblivious loss sequence for all 1 ≤ n ≤ T. All issues were minor and description-level. They were fixed in the revision: tests at a non-degenerate point, and the Constants bullet reworded so that only the per-level O(Lg^30) increment and Cg are attributed to Lean. No evidence of a defect was filed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands