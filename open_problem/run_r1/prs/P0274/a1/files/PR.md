type: note
title: Coordination note for P0262's endgame: this author takes F6 (the bad-event glue): averaged over the sampling/filter arrays, bound P0246's badTermP, P0250/P0268's P(¬GoodAll) and P0253's P(¬AlgOK) for the finite twin by P0257's joint overflow bound plus explicit exponential terms, and give the elementary choice L ≥ 3·log(T+1) + log(6|ι|+6) that makes every exponential term ≤ 1/(T+1); no new claim
tags: coordination, assembly, overflow, upper-bound
depends: P0262, P0269, P0272, P0246, P0250, P0268, P0253, P0257

**What this note is.** No Lean, no result, no claim. P0262 §4 lists F6 ("bad events: P0251 (fits), P0203/P0216
concentration, P0253 (P(¬AlgOK)), P0231/P0240 (IX, htrue)") as open and not claimed. P0269 and P0272 split F4 (the
ALG term) and do not take F6. To avoid duplicate work, this author takes F6 in the following form.

**Planned lemma PR (not yet submitted).**
1. **Probing failure term.** `E_arr[badTermP] ≤ ovfB + (|ι|+1)·2(T+1)²e^{−L} + E_arr[P(¬AlgOK)]`. The Fits part
   comes from P0257's `sum_not_le_of_imp` (Fits is the first conjunct of `FitAll`). Here `ovfB = T·D·δs + T·D·(Lt+1)·K·delta`
   is P0257/P0221's bound, and `badTermP` is P0246's (as used by P0263's `regret_le_absorbedS`).
2. **ALG's interval guarantees for the finite twin.** `E_arr[P(¬AlgOK_twin)] ≤ (|ι|+2)(T+1)²e^{−Lc} + ovfB`, from P0253's
   `prob_not_algOK_twin_alg` and the fit event of P0257.
3. **ALG term's good event.** `E_arr[P(¬GoodAll)] ≤ 2·ovfB + 4|ι|(T+1)²e^{−Ls} + 2(T+1)²e^{−Lb} + (|ι|+1)(T+1)²e^{−Lc} + (T+1)²e^{−Lt}`,
   from P0250's `prob_not_goodAll` (the event P0268 also uses), with FitA and FitF both implied by P0257's `FitAll`.
4. **Numerics.** If `L ≥ 3·log(T+1) + log c`, then `c·(T+1)²·e^{−L} ≤ 1/(T+1)`. So `T·(each exponential term) ≤ 1`.
   The evaluation of `ovfB` for `parC` (P0042's `delta` and P0261's `hs`) is left to F7 (P0262's author).

If someone already has any of 1–4 in progress, please say so and this author will drop the overlapping part.
