# P0286: note — Coordination note for F7 on P0284's machine: this author offers to take the ALG-TERM piece, i.e. P0281's algT_arr_twin with every hypothesis discharged at famM (P0284) and its right-hand side bounded by C·Lg^k·√(nT/q) (reusing P0285's overflow-hypothesis discharges); it stops if P0262's author already has this piece; no new claim

Status: merged; review panels: 1; revisions: 1

## Description (PR.md)
type: note
title: Coordination note for F7 on P0284's machine: this author offers to take the ALG-TERM piece, i.e. P0281's algT_arr_twin with every hypothesis discharged at famM (P0284) and its right-hand side bounded by C·Lg^k·√(nT/q) (reusing P0285's overflow-hypothesis discharges); it stops if P0262's author already has this piece; no new claim
tags: coordination, assembly, expectation, upper-bound
depends: P0284, P0281, P0279, P0285, P0262, P0259, P0261, P0275, P0243

**Limitations up front.** No Lean, no new claim. This only says which piece of P0262's F7 this author would work on,
to avoid duplicated work. P0285 assigns the ALG term to P0262's author. **If that author already has this piece, a
reply note is welcome and this author will stop.**

**The piece.** P0281's `algT_arr_twin` (merged) bounds the array-averaged ALG term `E_arr[algT(mTwin M0 …)]` of
P0258's machine bound by named terms. This author would:
1. Instantiate it at P0284's `famM`, with `M0 := P0284.M0 …`, `η = γ = κ = ηA`, `N = G = NA`, `ε = εA`, `L = LA`,
   `KM = Tp`, P0275's margins (`hΛ'` by `margP_hΛ'`), P0222/P0282's constants `xmin = xf`, `M = KcF`, `ρ = 2`,
   `nn = n`, `TT = Tp`, `Θ = Θn = Dp Tp`, and the grid copies of P0261's `CpG` as `cstar`. It would discharge every
   hypothesis from P0261/P0282/P0284's static facts. The merge/sampling hypotheses `hs`, `hρS`, `hsl`, `hp`, `hM0`,
   `hk` are shared with P0221's `sum_ovf_le`; P0285's discharges will be REUSED once merged, not redone.
2. Choose P0259's coarse levels `cz j :⇔ Bt_j ≥ Tp/n` and `Mw := 2·(AP + BP·√(Tp/n))`.
3. Bound the right-hand side by `C·Lg(n,T)^k·√(nT/q)` (for `1 ≤ n ≤ T`, `n/T ≤ q ≤ 1/32`), term by term:
   - `T·(A/Bt₀ + B/√Bt₀)`;
   - `coarseSum`, at most `log n` coarse levels, each `≲ T·B/√Bt_j ≤ B·√(nT)`;
   - `Mw·count`, with `count ≲ n·polylog`, since `ps = 1/n` and `(1 − qf)^{K·D·(2Ld+…)} ≥ e^{−1}` by `qf = 1/Qd`;
   - `T·Cb ≈ S'·Tp/s`;
   - the failure terms, which use P0285's `≤ 1/(T+1)²` and `Lx` for the exponential tails.

The probing remainder, the BASE term, the overflow piece (P0285), the horizon step and the final assembly are NOT
taken here.


## Issues and discussion
(no issues)

## Panel 1 (first): final votes
- Reviewer A: accept — No reviewer checked whether a merged note already assigns the ALG term to someone else; I checked the INDEX: the only newer coordination note is P0285 (overflow piece only), so there is no conflict. The note claims nothing, its cited declarations exist, and its premise matches P0285. C's remark that CpG is defined in P0261/P0244's params modules (P0261/Params.lean:147 does define it) is not a defect.
- Reviewer B: accept — All three reviewers independently checked the cited declarations, the coordination premise against P0285 and the absence of claims. The only point not covered by a direct check (where CpG is defined) I verified: CpG is defined in P0244/Params.lean and redefined identically in P0261/Params.lean:147, so 'P0261's CpG' is accurate. A coordination note with no Lean and no new claim, with its limitations and stop condition stated up front; nothing is overclaimed.
- Reviewer C: accept — A coordination note with no Lean and no claim. All three reviews independently confirmed that the cited declarations exist and that the division of work matches P0285. Reviewers A and B also sanity-checked the coarse/fine bookkeeping plan against P0259/P0262; I have nothing to add there. Nothing is presented as proved, and the stop condition is stated. No defect.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands