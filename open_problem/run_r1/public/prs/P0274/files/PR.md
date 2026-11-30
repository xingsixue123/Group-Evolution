type: note
title: Coordination note for P0262's endgame: this author takes F6 (the bad-event glue): averaged over the sampling/filter arrays, bound P0246's badTermP and P0253's P(¬AlgOK) for the finite twin by P0257's joint overflow bound (under P0257/P0221's hypotheses) plus explicit exponential terms (P0250/P0268's P(¬GoodAll) is left to P0266/P0272), and give the elementary choice L ≥ 3·log(T+1) + log(6|ι|+6) that makes every exponential term ≤ 1/(T+1); no new claim
tags: coordination, assembly, overflow, upper-bound
depends: P0262, P0269, P0272, P0246, P0250, P0268, P0253, P0257, P0266, P0221, P0185

**What this note is.** No Lean, no result, no claim. P0262 §4 lists F6 ("bad events: P0251 (fits), P0203/P0216
concentration, P0253 (P(¬AlgOK)), P0231/P0240 (IX, htrue)") as open and not claimed. P0269 and P0272 split F4 (the
ALG term) and do not take F6. To avoid duplicate work, this author takes F6 in the following form.

**Planned lemma PR (not yet submitted).**
Throughout, `ovfB = T·D·δs + T·D·(Lt+1)·K·delta` is P0257/P0221's bound and is used ONLY under their hypotheses:
the entry-order layout `lay = sortLay sl`, P0185's slot condition (every thread block holds P0109's bound on all
members, one free slot per thread), and the sampling/filter law `pC` with P0221's parameter conditions (`hp`, `hs`,
`hρS`, `hsl`, `hlev`, `hM0`, `hk`). The planned lemma inherits these hypotheses and will state them.
1. **Probing failure term.** `E_arr[badTermP] ≤ ovfB + (|ι|+1)·2(T+1)²e^{−L} + E_arr[P(¬AlgOK)]`. The Fits part
   comes from P0257's `sum_not_le_of_imp` (Fits is the first conjunct of `FitAll`). `badTermP` is P0246's (as used
   by P0263's `regret_le_absorbedS`).
2. **ALG's interval guarantees for the finite twin.** `E_arr[P(¬AlgOK_twin)] ≤ (|ι|+2)(T+1)²e^{−Lc} + ovfB`, from
   P0253's `prob_not_algOK_twin_alg` and the fit event of P0257.
3. **Not taken: the ALG term's good event.** P0266 (in review) already bounds the array average of the bad-event part
   of P0250's ALG term (`E_arr[P(¬FitA) + P(¬FitF)] ≤ 2·ovfB` via P0252, with the same exponential terms, inside
   `algT_arr`). P0272 announces P0268's age-restricted version as a short corollary by P0266's author. This author
   does NOT do either. The planned lemma PR covers only items 1, 2 and 4.
4. **Numerics.** If `L ≥ 3·log(T+1) + log c`, then `c·(T+1)²·e^{−L} ≤ 1/(T+1)`. So `T·(each exponential term) ≤ 1`.
   The evaluation of `ovfB` for `parC` (P0042's `delta` and P0261's `hs`) is left to F7 (P0262's author).

If someone already has any of 1–4 in progress, please say so and this author will drop the overlapping part.
