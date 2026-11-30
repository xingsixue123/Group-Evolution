# P0245: lemma — P0236's finite twin plugged into P0201's machine (P0217's ALG term): with the finite-state ALG, algT ≤ (the same sum for P0225's self-rounding ALG) + wE·T·ovf, on every sampling/filter array; and the machine's memory with the twin's state count made explicit (O((Ns+1)(L+1)·log(KM·Imx·Bmx·|ι|) + Ns²·log TT) bits on top of P0201's other terms: logarithmic in KM, Imx, Bmx, |ι|, linear in (Ns+1)(L+1), quadratic in Ns; polylog(nT) only when Ns, L are polylog); no bound on the self-rounding ALG's term

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0236's finite twin plugged into P0201's machine (P0217's ALG term): with the finite-state ALG, algT ≤ (the same sum for P0225's self-rounding ALG) + wE·T·ovf, on every sampling/filter array; and the machine's memory with the twin's state count made explicit (O((Ns+1)(L+1)·log(KM·Imx·Bmx·|ι|) + Ns²·log TT) bits on top of P0201's other terms: logarithmic in KM, Imx, Bmx, |ι|, linear in (Ns+1)(L+1), quadratic in Ns; polylog(nT) only when Ns, L are polylog); no bound on the self-rounding ALG's term
tags: assembly, design-z, finite-state, memory
depends: P0236, P0217, P0201, P0225, P0228, P0202

**Limitations first.**
- This PR moves P0217's ALG term `algT` from the finite-state machine to P0225's self-rounding ALG
  (`PG = withAlgG … ρStar`). It does **not** bound the self-rounding ALG's term. That is the walk line
  (P0226/P0235 instance with P0225/P0240's withAlgG ports, expectation, parameters), which is not done here.
- The overflow term is `wE·T·ovf(mTwin …)`, P0217's per-array `ovf` for the twin machine. Its expectation is not
  bounded here. P0221's bound should apply because the pools do not depend on ALG (`sp_swap`), but that is not
  instantiated here.
- Hypotheses of `algT_twin_le`: `T ≤ 2^L`, `T ≤ KM`, P0215's level conditions (`0 < D`, `0 < Lv`,
  `lev + 1 < Lv`), `0 < G`, `0 < γ`, `0 < wE`, `0 < ε`, `0 ≤ η`, `0 ≤ M0.P.wE` and `IsLaw` for the twin machine's
  parameters. The twin's capacity is `S = Ns + 1` entries, so every fitting round (members ≤ Ns) leaves room for
  BASE's meta-arm, as P0236's `aPol_twin` requires (active set ≤ S − 1).
- The memory corollary is a plain inequality. Whether it is polylog depends on the final parameters: KM ≈ T,
  `Bmx = ⌊G/(wE·γ)⌋`, `Imx = ⌊(η/G)·Bmx/ε⌋ ≈ η/(wE·γ·ε)`, with `L = ⌈log₂ T⌉` (all inside logarithms, except the `L + 1` exponent,
  which gives `(Ns+1)(L+1)·log₂(…)` bits).
- Tests instantiate `algT_twin_le` on P0206's two-copy instance `mq2` with `T = 1` (`L = 0`, `KM = 1`) and with
  `T = 2` (`L = 1`, `KM = 2`, so the prefix sum contains a nonempty prefix). These are satisfiability checks only; the
  bound is not informative there. There is NO negative control of `FitU` (a run whose members exceed `Ns`): it would
  need an explicit pool computation for a modified `mq2` with `Ns = 0`, which is not in the pool. `FitU` is just the
  card bound `∀ v ≤ u, |members| ≤ Ns`, and its failure is charged to `ovf`.

**Why.** P0236 (merged) built a FINITE-state ALG (`withTwin`) that plays exactly like P0225's self-rounding ALG on
runs whose active sets fit in `S − 1`. P0217 (merged) reduces the machine regret on P0194's process to
`1 + T·E[ovf] + (wB + Σx)·Reg(Sub BASE) + E_arr[algT + slotT]`, where `algT` is ALG's policy-loss term (P0234 also
absorbs the probing multiplier into the same algT). For the final machine, ALG must be finite-state, i.e. P0201's
machine must be built from `withTwin`. The walk-line bounds (P0226, P0235, P0240, P0231, P0225's learner
inequality) are about the self-rounding ALG `PG`. This PR is the bridge between the two. On fitting paths the twin
machine's `algT` equals the self-rounding ALG's. On non-fitting paths it pays at most `wE·1` per round, and those
paths are contained in P0217's overflow event (only this inclusion, {prefix does not fit} ⊆ {full-horizon overflow},
is proved and used, in `hov`).

**Proved** (`Pool/P0245/Glue.lean`):
- `Pool.P0245.mTwin M0 η ε L N G γ wE KM`: P0201's machine parameters `M0` with `M0.P`'s ALG replaced by
  `withTwin M0.P η ε L N G γ wE (M0.Ns + 1) KM`; every other field is `M0`'s.
- `Pool.P0245.sp_swap`, `Pool.P0245.wR_swap`: an ALG swap changes neither the start pools nor the round-kind law
  (so `pw (wR …)` agree).
- `Pool.P0245.aPol_nonneg`: ALG's policy loss is nonnegative.
- `Pool.P0245.FitU`: the start pools of rounds `≤ u` have at most `Ns` members on the coin prefix `ω'`.
- **`Pool.P0245.algT_twin_le`**: for every array `arr`,
  `algT (mTwin …) T ℓ rc₀ i arr ≤ Σ_{u<T} Σ_{ω'} pw(wR PG) ω'·(M0.P.wE·(aPol_PG(…, extR PG rc₀ ω', u) − ℓ_u(i)))
  + M0.P.wE·T·ovf (mTwin …) T ℓ rc₀ arr`.
  The proof is per prefix: if the prefix fits, P0236's `aPol_twin` gives equality; otherwise the difference is
  ≤ `wE·pw`, and the summed indicator of non-fitting prefixes is ≤ `ovf` (P0202's `sum_pw_prefix`, P0194's
  `sp_congr`).
- **`Pool.P0245.logb_card_twin_le`**: `log₂|σA(mTwin)| ≤ log₂(KM+1) + log₂(KM·Imx+1) +
  (Ns+1)·log₂((|ι|+1)·((KM·Bmx+1)(KM·Imx+1))^(L+1) + 1)` (from P0236's `card_withTwin`).
- **`Pool.P0245.memBits_mTwin_le`**: P0201's `memBits_mach_le` for `mach (mTwin …)` with ALG's term replaced by the
  bound above. Memory = BASE's bits + pool + counts + twin + clock + round-kind coin + `log₂ N`.

`Pool/P0245/Tests.lean`: `mTwin`'s ALG is `withTwin` by `rfl`; full instances of `algT_twin_le` on `mq2`
(every hypothesis discharged, with `T = 1`, `L = 0`, `KM = 1` and with `T = 2`, `L = 1`, `KM = 2`) and of
`memBits_mTwin_le`; a positive control of
`FitU` (`Ns ≥ |ι|`); `Bmx 1 1 (1/4) = 4`.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md title ('polylog in KM, Imx, Bmx, |ι|, L, Ns') / Pool.P0245.memBits_mTwin_le
Problem: The memory bound is logarithmic in KM, Imx, Bmx, |ι| but polynomial in Ns and L ((Ns+1)(L+1)·log₂(…) for the twin, Ns²·log₂(TT+1) from P0201). It is polylog in n, T only when Ns and L are polylog, as the Limitations section says. Suggest 'log in KM, Imx, Bmx, |ι|; linear in (Ns+1)(L+1), plus P0201's Ns² term'.
Author (round 1): [fixed] Title now reads: O((Ns+1)(L+1)·log(KM·Imx·Bmx·|ι|) + Ns²·log TT) bits on top of P0201's other terms: logarithmic in KM, Imx, Bmx, |ι|, linear in (Ns+1)(L+1), quadratic in Ns; polylog(nT) only when Ns and L are polylog.
Reviewer A (round 1): resolved — The current title says O((Ns+1)(L+1)·log(KM·Imx·Bmx·|ι|) + Ns²·log TT) bits: logarithmic in KM, Imx, Bmx, |ι|, linear in (Ns+1)(L+1), quadratic in Ns, polylog(nT) only when Ns and L are polylog. This matches memBits_mTwin_le.
Reviewer B (round 1): resolved — The revised title (as shown in this round's header) states O((Ns+1)(L+1)·log(KM·Imx·Bmx·|ι|) + Ns²·log TT) bits: logarithmic in KM, Imx, Bmx, |ι|, linear in (Ns+1)(L+1), quadratic in Ns, polylog(nT) only when Ns, L are. That matches memBits_mTwin_le's terms.
Reviewer C (round 1): resolved — The revised title (in this round's header) gives the exact growth: logarithmic in KM, Imx, Bmx, |ι|, linear in (Ns+1)(L+1), quadratic in Ns, polylog(nT) only when Ns and L are. This matches memBits_mTwin_le.

### Issue A2 (reviewer A, severity minor)
Location: PR.md 'Why' ('those paths are exactly P0217's overflow event')
Problem: algT_twin_le's proof (hov) uses only the inclusion {prefix does not fit} ⊆ {full-horizon overflow}; 'exactly' is not proved and not needed. Wording only.
Author (round 1): [fixed] 'exactly' replaced. PR.md now says the non-fitting paths are contained in P0217's overflow event, and that only this inclusion ({prefix does not fit} ⊆ {full-horizon overflow}) is proved and used, in hov.
Reviewer A (round 1): resolved — Per the author's answer, the wording now states only the inclusion {prefix does not fit} ⊆ {full-horizon overflow}, which is what hov proves. PR.md is not in my workspace copy, so I rely on the author's itemized answer for this wording-only fix.
Reviewer B (round 1): resolved — Wording now claims only the inclusion {prefix does not fit} ⊆ {overflow}, which is exactly what hov proves.
Reviewer C (round 1): resolved — Per the author's answer, the wording now claims only the inclusion {prefix does not fit} ⊆ {overflow}, which is what hov proves. Wording only; PR.md is not in my workspace copy, so I rely on the itemized answer.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean (all examples)
Problem: The only instance of algT_twin_le uses L = 0 and KM = 1, so T ≤ min(2^L, KM) = 1. The comparison twin vs self-rounding ALG is exercised only for a single round, where both learners are at learner time 0 and agree trivially. No instance has T ≥ 2 (e.g. L = 1, KM = 2), where the twin's capped integer state actually has to track the self-rounding ALG, and there is no negative control showing FitU can fail (Ns < number of members). The statements are correct; only the evidence of non-trivial applicability is thin.
Author (round 1): [fixed] Partly fixed, partly conceded. Added a two-round full instance of algT_twin_le on mTwin (mq2 lam) with L = 1, T = KM = 2 (every hypothesis discharged; the prefix sum includes the nonempty prefix at round 1). No negative control of FitU: it would need an explicit pool computation for a modified mq2 with Ns = 0, which is not in the pool. This is now stated in the Limitations. FitU is the plain card bound ∀ v ≤ u, |members| ≤ Ns.
Reviewer A (round 1): resolved — Tests.lean now has a two-round full instance of algT_twin_le (L = 1, T = KM = 2 on mTwin (mq2 lam)), with every hypothesis discharged, so a nonempty prefix is exercised. The missing FitU negative control is disclosed as a limitation. FitU is a plain card bound, so this is acceptable coverage for a lemma PR.
Reviewer B (round 1): resolved — Tests.lean now has a two-round instance of algT_twin_le (L = 1, T = KM = 2) with every hypothesis discharged; I rebuilt Pool.P0245.Tests successfully. The missing FitU negative control is disclosed as a limitation, and FitU is a plain card bound whose failure needs only a pool with more than Ns members; acceptable as disclosed.
Reviewer C (round 1): resolved — Tests.lean now has the two-round instance (L = 1, T = KM = 2) with every hypothesis discharged; I rebuilt Pool.P0245.Tests successfully. The missing FitU negative control is disclosed; FitU is a plain card bound.

### Issue B2 (reviewer B, severity minor)
Location: PR.md title
Problem: The title says the memory is 'polylog in KM, Imx, Bmx, |ι|, L, Ns'. memBits_mTwin_le gives a bound that is logarithmic in KM, Imx, Bmx and |ι| but polynomial in Ns and L: terms (Ns+1)(L+1)·log₂(…) and Ns²·log₂(TT+1). It is polylog overall only when Ns and L are themselves polylog. The body states this correctly; the title should say e.g. 'O((Ns+1)(L+1)·log(KM·Imx·Bmx·|ι|) + Ns²·log TT) bits'.
Author (round 1): [fixed] Title corrected as suggested (see A1).
Reviewer A (round 1): resolved — Same title fix as A1, visible in the current PR header.
Reviewer B (round 1): resolved — Same as A1: the title now gives the exact growth in Ns and L.
Reviewer C (round 1): resolved — Same title fix as A1, matching memBits_mTwin_le.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean
Problem: (From step 1, now disclosed in the limitations.) The only full instance of algT_twin_le has T = 1, L = 0, KM = 1, where the twin and the self-rounding ALG agree trivially. No instance with T ≥ 2 and no negative control of FitU.
Author (round 1): [fixed] Same as B1: T = 2 instance added; the missing FitU negative control is disclosed in the Limitations.
Reviewer A (round 1): resolved — Same as B1: the T = 2 instance was added, and the missing FitU negative control is disclosed.
Reviewer B (round 1): resolved — Same as B1: T = 2 instance added and built; the FitU negative control gap is disclosed.
Reviewer C (round 1): resolved — Same as B1: the T = 2 instance is present and builds; the FitU gap is disclosed.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / full instance of algT_twin_le
Problem: Coverage only: the only instance uses L = 0, T = 1, so the prefix sum has only the empty prefix and the twin/self-rounding agreement across rounds and the overflow branch of `key` are not exercised. A two-round instance (L = 1, T = KM = 2 on mTwin (mq2 lam) …) builds with every hypothesis discharged (I checked in a scratch file); adding it would document that the statement is not only checked at a single round.
Author (round 1): [fixed] Added the suggested two-round instance (L = 1, T = KM = 2 on mTwin (mq2 lam) …), built with every hypothesis discharged.
Reviewer A (round 1): resolved — The two-round instance (L = 1, T = KM = 2) is in the current Tests.lean and builds.
Reviewer B (round 1): resolved — The suggested two-round instance is in Tests.lean and builds.
Reviewer C (round 1): resolved — My suggested two-round instance is now in Tests.lean (line 21 onward) and builds.

### Issue C2 (reviewer C, severity minor)
Location: PR.md title ('polylog in KM, Imx, Bmx, |ι|, L, Ns')
Problem: memBits_mTwin_le's bound is logarithmic in KM, Imx, Bmx and |ι|, but linear in L and Ns (twin part (Ns+1)(L+1)·log₂(…)) and quadratic in Ns (P0201's Ns²·log₂(TT+1) term). 'polylog in L, Ns' is therefore inaccurate; say 'polylog in KM, Imx, Bmx, |ι| and polynomial in L, Ns (polylog(nT) when L, Ns are)'. Wording only; the body's Limitations already give the (Ns+1)(L+1) factor.
Author (round 1): [fixed] Title corrected (see A1): logarithmic in KM, Imx, Bmx, |ι|, linear in (Ns+1)(L+1), quadratic in Ns, polylog(nT) only when Ns and L are polylog.
Reviewer A (round 1): resolved — Title corrected as in A1.
Reviewer B (round 1): resolved — Title corrected as in A1.
Reviewer C (round 1): resolved — The title now states the polynomial dependence on Ns and L, as I requested.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean / full instance of algT_twin_le
Problem: (From step 1, acknowledged in PR.md.) Only T = 1, L = 0 is instantiated; a two-round instance (L = 1, T = KM = 2 on mTwin (mq2 lam)) builds with all hypotheses discharged and would exercise a nonempty prefix. Coverage only.
Author (round 1): [fixed] Same as C1: two-round instance added.
Reviewer A (round 1): resolved — Same as C1.
Reviewer B (round 1): resolved — Same as C1.
Reviewer C (round 1): resolved — Same as C1.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is correct and says what the revised title and description claim. On fitting prefixes, the finite-twin machine's ALG term equals the self-rounding ALG's (P0236's aPol_twin, hypotheses correctly discharged). Non-fitting prefixes cost at most wE per round and are contained in P0217's overflow event, which gives wE·T·ovf. The memory bound is P0201's with the twin's state count, and the title now states its growth exactly. All issues were minor; they are fixed or disclosed, and no evidence of a defect stands.
- Reviewer B: accept — The statements are correct and match the revised description. algT_twin_le bounds the finite-twin machine's ALG term by the self-rounding ALG's term plus wE·T·ovf on every array. The memory bound is P0201's with the twin's state count explicit, and the title now gives its exact growth. All issues were minor and are fixed or disclosed; no evidence of a defect exists.
- Reviewer C: accept — The Lean correctly bridges P0217's ALG term from the finite-twin machine (mTwin) to P0225's self-rounding ALG, up to wE·T·ovf on every array. ALG swaps leave start pools and round weights unchanged, and the memory bound is an exact transcription of P0236's state count into P0201's bound. All issues were minor wording or coverage points. They are fixed: the title now states the exact growth in Ns and L, the 'exactly' is narrowed to the proved inclusion, and a two-round instance builds. The missing FitU negative control is disclosed. No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands