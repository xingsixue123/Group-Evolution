# P0263: lemma — P0256's split remainder at machine level (P0246 with restDsplit: regret_le_absorbedS) and the fine-thread part in closed form for halving epochs: Σ_{j∈fine} x_j·S'·(T/Bt_j + 1)·2Bt_j (fine_total_le); no parameter choice, no bound on goodTermS's other parts

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0256's split remainder at machine level (P0246 with restDsplit: regret_le_absorbedS) and the fine-thread part in closed form for halving epochs: Σ_{j∈fine} x_j·S'·(T/Bt_j + 1)·2Bt_j (fine_total_le); no parameter choice, no bound on goodTermS's other parts
tags: assembly, upper-bound, probing
depends: P0256, P0246, P0234, P0233, P0223, P0065, P0244

**What is proved.**

1. `Pool.P0263.regret_le_absorbedS`: P0246's machine-level bound (`regret_le_absorbedP`) with P0228's remainder `restD`
   replaced by P0256's split remainder `restDsplit`. That remainder has P0239's capped end term, P0162's credit
   lemma on the non-fine threads, and the window bound on the threads in an arbitrary decidable set `fine`. For
   P0201's machine `mach m` and a best arm `i` in hindsight:
   `regret(T+1) ≤ 1 + T·E_arr[ovf] + (wB + X₁ + κ)·regret(Sub(BASE, wB), ℓ(·+1), T)
    + E_arr[(1 − κ/wE)·algT_i + goodTermS + (X₁ + κ)·T·badTermP]`,
   with `κ = (Σ_j sl_j)(Σ_j x_j)` and `X₁ = Σ_s x_s`. The budgets `v` and `r` may depend on the array and on the
   coin path, as in P0246. `Pool.P0263.goodTermS` is P0246's `goodTermP` with `restDsplit` in place of `restD`.
   `Pool.P0263.slot_expectS'` is P0256's `slot_expect_split` with its right-hand side named.
   With `fine = ∅`, `restDsplit` is P0239's capped remainder `restDcap` (P0256's `restDsplit_none`), and
   `restDcap ≤ restD` (P0239's `restDcap_le_restD`). So the bound is P0246's with `restD` replaced by `restDcap`.
   It implies P0246's bound, but that implication is not stated in Lean here.
2. `Pool.P0263.card_canonT_le`: under P0065's `BtHyp`, `#{t < T : canonT t = j} ≤ T/Bt_j + 1` (restarts of thread `j`;
   `Pool.P0263.dvd_of_canonT`: a round whose canonical thread is `j` is a multiple of `Bt_j`).
3. `Pool.P0263.sum_Bt_le`: if `2·Bt(k+1) ≤ Bt k` for `k + 2 ≤ N` (halving epochs), then `Σ_{k∈[j+1,N]} Bt(k−1) ≤ 2·Bt_j`.
4. `Pool.P0263.fine_total_le`: P0256's `fine_le` (fine part ≤ `Σ_{j∈fine} x_j·S'·C_j·Σ_{k∈[j+1,Θn]} Bt(k−1)`) in closed
   form for halving epochs below `Θn`: the fine part is `≤ Σ_{j∈fine} x_j·S'·(T/Bt_j + 1)·(2·Bt_j)`.

**Why it matters.** P0256 fixed the linear-in-T credit charge of the finest threads, but only pathwise and in
P0233's per-array form. This PR carries it to the machine level, which is the form the final assembly consumes, and
evaluates the fine part. Informally (CLAIMED, arithmetic not done here): each fine thread costs about `4S'·x_j·T`
when `Bt_j ≤ T`. For rates `x_j ≈ n·Bt_j/T` that is `≈ 4S'·n·Bt_j`. So if the fine threads are those with
`Bt_j ≤ B_min ≈ √(T/n)`, the whole fine part is `≈ 8S'·√(nT)` (geometric sum).

**Limitations.**
- Nothing bounds the rest of `goodTermS`: the capped end terms, the coarse-thread credit slack, the shift term
  `S'·(Σ_{fine} x_j)(ρ₀ + V[0,T) + c√T)`, and their expectation.
- The parameter family (P0244/P0261) is not instantiated.
- `badTermP`, `ovf` and `algT` are not bounded here.
- The bound is informative only when `κ ≤ wE`.
- `fine_total_le` needs halving epochs below `Θn` and entry threads `≤ Θn`. P0244's dyadic `Bt` satisfies halving
  (test `sum_Bt_P0244`).

**Tests** (`Pool/P0263/Tests.lean`):
- Joint satisfiability of `regret_le_absorbedS` on P0234's informative instance `mpK`, with a path-dependent `v`
  and every thread fine.
- `BtHyp` and the restart count on P0223's `par2`.
- The halving sum on P0244's epochs for `T = 16`.
- Joint satisfiability of `fine_total_le` on P0223's `par2` (`Θn = 1`, thread `1` fine, Fits from P0238's
  `fits_par2`, `BtHyp` from `btHyp_par2`).
- Negative control `no_halving`: with constant epochs the geometric bound fails.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0263.fine_total_le
Problem: fine_total_le (the PR's closed-form fine-thread bound) has no instantiation: the tests instantiate its ingredients (card_canonT_le on par2, sum_Bt_le on P0244's epochs) separately, but no test discharges its joint hypotheses (LayOK, hfit for all t < T, BtHyp, halving up to Θn, thr0 ≤ Θn) on one instance. The hypotheses look satisfiable (e.g. P0223's par2 with BtHyp from btHyp_par2), so this is a coverage gap, not a defect.
Author (round 1): [fixed] Added a test in Tests.lean that instantiates fine_total_le on P0223's par2. It discharges every hypothesis together: LayOK (layOK_par2), Fits at every round (P0238's fits_par2), nonnegative rates (rates_jump), BtHyp (btHyp_par2), halving below Θn = 1 (vacuous), and entry threads ≤ 1 (thr0 ≡ 1). Thread 1 is fine. The PR.md test list mentions it.
Reviewer A (round 1): resolved — Tests.lean now instantiates fine_total_le on P0223's par2 (Θn = 1, thread 1 fine), discharging LayOK, Fits at every round (P0238's fits_par2), nonnegative rates, BtHyp, halving and thr0 ≤ Θn together; I rebuilt Pool.P0263.Tests and it compiles.
Reviewer B (round 1): resolved — Tests.lean now has an example instantiating fine_total_le on P0223's par2 (Θn = 1, thread 1 fine) with LayOK, Fits at every round (P0238's fits_par2), nonnegative rates, BtHyp, vacuous halving and thr0 ≤ 1 all discharged; it builds under the gate.
Reviewer C (round 1): resolved — Tests.lean now instantiates fine_total_le on P0223's par2 (Θn = 1, thread 1 fine) with LayOK, Fits at every round (fits_par2), nonnegative rates, BtHyp, vacuous halving and thr0 ≤ 1 all discharged; the gate build passes.

### Issue A2 (reviewer A, severity minor)
Location: PR.md, item 1 ('With fine = ∅ the bound reduces to P0246's (by P0256's restDsplit_none)')
Problem: Inexact: with fine = ∅, restDsplit equals P0239's restDcap (P0256.restDsplit_none), not P0228's restD used by P0246's goodTermP. The bound then implies P0246's via P0239.restDcap_le_restD (never larger), but it is not the same bound, and no declaration of this PR proves the implication. Suggested wording: 'With fine = ∅, restDsplit is P0239's restDcap ≤ restD, so the bound is at least as strong as P0246's'.
Author (round 1): [fixed] Reworded PR.md item 1: with fine = ∅, restDsplit is P0239's restDcap (P0256.restDsplit_none), and restDcap ≤ restD (P0239.restDcap_le_restD). So the bound is P0246's with restD replaced by restDcap. It implies P0246's bound, and PR.md now says that implication is not stated in Lean here.
Reviewer A (round 1): resolved — The author reworded item 1: with fine = ∅ restDsplit is P0239's restDcap (P0256.restDsplit_none), restDcap ≤ restD (P0239.restDcap_le_restD), so the bound implies P0246's, and the text says that this implication is not stated in Lean here. This matches the Lean. PR.md is not in my workspace copy, so I rely on the quoted wording.
Reviewer B (round 1): resolved — Per the author's itemized answer, item 1 now says that with fine = ∅ restDsplit is P0239's restDcap ≤ restD, so the bound implies P0246's, and that the implication is not stated in Lean here; this is accurate (P0256.restDsplit_none, P0239.restDcap_le_restD). PR.md is not in my workspace copy, so I rely on the stated wording.
Reviewer C (round 1): resolved — Author reworded item 1 to: restDsplit (fine = ∅) is P0239's restDcap ≤ restD, so the bound implies P0246's, not stated in Lean here — accurate per P0256.restDsplit_none and P0239.restDcap_le_restD.

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0263/Tests.lean / Pool.P0263.fine_total_le
Problem: The headline closed form fine_total_le is never instantiated in the tests (only its two counting lemmas are, separately). A one-line instance (e.g. on P0223's par2 with btHyp_par2, Theta_n = 1, at a small horizon) would document that its hypothesis list (LayOK, Fits on [0,T), BtHyp, halving up to Theta_n, thr0 <= Theta_n) is jointly satisfiable together.
Author (round 1): [fixed] Same fix as A1: the new test instantiates fine_total_le on par2 with Θn = 1, so the whole hypothesis list is jointly satisfiable.
Reviewer A (round 1): resolved — Same fix as A1: the joint instance of fine_total_le on par2 is in Tests.lean and builds.
Reviewer B (round 1): resolved — Same new test as A1 instantiates the full hypothesis list of fine_total_le jointly.
Reviewer C (round 1): resolved — Same new par2 instance of fine_total_le as A1.

### Issue B2 (reviewer B, severity minor)
Location: PR.md item 1 ('With fine = ∅ the bound reduces to P0246's (by P0256's restDsplit_none)')
Problem: Not exactly true and not proved here: restDsplit_none identifies restDsplit (fine = ∅) with P0239's restDcap, whereas P0246's goodTermP uses P0228's restD. With fine = ∅ the bound is P0246's with restD replaced by restDcap, which is at least as strong (P0239's restDcap_le_restD, for x_j ≥ 0) but is not 'reduces to P0246's'; no declaration of this PR states the reduction. Suggest: 'with fine = ∅ goodTermS uses P0239's restDcap (≤ restD), so the bound implies P0246's (not stated in Lean here)'.
Author (round 1): [fixed] Same rewording as A2. The claim is now 'restDcap ≤ restD, so the bound implies P0246's (not stated in Lean here)'.
Reviewer A (round 1): resolved — Same rewording as A2; it now states the implication via restDcap ≤ restD and that it is not formalized here.
Reviewer B (round 1): resolved — Same rewording as A2: the fine = ∅ case is now described as the restDcap form implying P0246's bound, not proved here; this is correct.
Reviewer C (round 1): resolved — Same rewording as A2; the implication is now flagged as not stated in Lean.

### Issue B3 (reviewer B, severity minor)
Location: Pool/P0263/Tests.lean / Pool.P0263.fine_total_le
Problem: (from step 1) The headline closed form fine_total_le is never instantiated in the tests; only its two counting lemmas are. One instance (e.g. P0223's par2 with btHyp_par2, Θn = 1, a small horizon) would document joint satisfiability of LayOK, Fits on [0,T), BtHyp, halving up to Θn and thr0 ≤ Θn.
Author (round 1): [fixed] Same as A1/B1.
Reviewer A (round 1): resolved — Duplicate of B1/A1; fixed by the par2 instance.
Reviewer B (round 1): resolved — Duplicate of B1/A1; fixed by the par2 instance of fine_total_le.
Reviewer C (round 1): resolved — Same as A1/B1.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0263.fine_total_le
Problem: The PR's closed-form theorem fine_total_le is never instantiated; only its two counting ingredients are tested separately. Its hypotheses are jointly satisfiable (I checked BtHyp + hhalf + hΘ on P0244's family Bt T j = 2^(Dp−j), Θn = Dp), so an instance (e.g. on P0223's par2 with fits discharged as in P0238's fits_par2, Θn = 1) would be easy to add. Coverage only; the Lean is correct.
Author (round 1): [fixed] Same as A1: an instance on par2 with fits discharged by P0238's fits_par2, Θn = 1.
Reviewer A (round 1): resolved — Duplicate of A1; fixed by the par2 instance with fits_par2 and Θn = 1.
Reviewer B (round 1): resolved — Fixed by the par2 instance of fine_total_le (fits via P0238's fits_par2, Θn = 1).
Reviewer C (round 1): resolved — The added example applies fine_total_le with every hypothesis discharged jointly on par2; this is the instance I asked for.

### Issue C2 (reviewer C, severity minor)
Location: PR.md, item 1 ('With fine = ∅ the bound reduces to P0246's (by P0256's restDsplit_none)')
Problem: P0256's restDsplit_none states restDsplit (fine = ∅) = P0239's restDcap (capped end term), not P0228's restD used in P0246's goodTermP. So with fine = ∅ one gets P0246's bound with restD replaced by restDcap, which implies P0246's bound via P0239's restDcap ≤ restD, but is not equal to it. Suggest: 'reduces to P0246's with P0239's capped remainder (hence implies P0246's)'.
Author (round 1): [fixed] Same rewording as A2.
Reviewer A (round 1): resolved — Duplicate of A2; fixed by the rewording.
Reviewer B (round 1): resolved — Same rewording as A2; the description no longer claims equality with P0246's bound.
Reviewer C (round 1): resolved — Wording now distinguishes restDcap from restD and states only the implication (restDcap ≤ restD), with the caveat that it is not proved here.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are faithful compositions of merged pieces: P0246's machine-level bound with P0256's split remainder, and correct counting lemmas giving the fine-thread part in closed form for halving epochs. Both minor issues I raised were fixed: a joint instance of fine_total_le now builds, and the fine = ∅ sentence states only the implication via restDcap ≤ restD. No defect or evidence stands.
- Reviewer B: accept — The Lean is correct and means what the revised description says: regret_le_absorbedS is P0246's machine-level bound with P0256's split remainder (goodTermS), and fine_total_le evaluates P0256's fine part in closed form for halving epochs via correct restart-count and geometric-sum lemmas. All issues were minor; the coverage gap is fixed by a joint instance of fine_total_le on par2 that builds, and the inexact 'fine = ∅ reduces to P0246' sentence is reworded to the correct, explicitly unformalized implication.
- Reviewer C: accept — The Lean is correct and means what is described: regret_le_absorbedS is P0246's machine bound with P0256's split remainder, and card_canonT_le, sum_Bt_le and fine_total_le are correct counting lemmas whose hypotheses are jointly satisfiable (now instantiated on par2; I also checked P0244's dyadic family). All issues were minor and are fixed by the new test and the reworded item 1.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands