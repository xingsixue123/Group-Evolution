# P0234: lemma — Machine-level regret of P0201's machine on P0194's per-thread process with the probing term bounded (P0228) and the rate-increase multiplier κ = (Σ_j sl_j)(Σ_j x_j) absorbed into BASE: regret(T+1) ≤ 1 + T·E_arr[ovf] + (wB + Σ_s x_s + κ)·regret(Sub(BASE, wB), ℓ(·+1), T) + E_arr[(1 − κ/wE)·algT_i + goodTerm + (Σ_s x_s + κ)·T·badTerm]; informative only when κ ≤ wE; goodTerm (end rates × lifetime margins, per-thread slack on the good event) and the ALG term algT are NOT bounded here

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Machine-level regret of P0201's machine on P0194's per-thread process with the probing term bounded (P0228) and the rate-increase multiplier κ = (Σ_j sl_j)(Σ_j x_j) absorbed into BASE: regret(T+1) ≤ 1 + T·E_arr[ovf] + (wB + Σ_s x_s + κ)·regret(Sub(BASE, wB), ℓ(·+1), T) + E_arr[(1 − κ/wE)·algT_i + goodTerm + (Σ_s x_s + κ)·T·badTerm]; informative only when κ ≤ wE; goodTerm (end rates × lifetime margins, per-thread slack on the good event) and the ALG term algT are NOT bounded here
tags: assembly, absorption, threads, upper-bound
depends: P0217, P0228, P0202, P0223, P0154

**What it is.** P0217 (`regret_le_base`) reduces the regret of P0201's machine to
`1 + T·E_arr[ovf] + (wB + X₁)·regret(Sub) + E_arr[algT_i + slotT]` (X₁ = Σ_s x_s). P0228 (`slot_expect`) bounds
`slotT ≤ κ·Σ_u E[bPol − aPol] + E[[G]·restD] + (X₁ + κ)·T·P(¬G)` for every sampling/filter array. The term
`κ·Σ_u E[bPol − aPol]` is the credit of rate increases (P0154/P0162): this PR moves it onto BASE (P0154's `absorb`
pattern), using `Σ_u E[bPol − ℓ_u(i)] ≤ regret(Sub)` (P0202) and `algT = wE·Σ_u E[aPol − ℓ_u(i)]`.

**Declarations.**
- `Pool.P0234.algTerm`: `Σ_{u<T} E_{coins<u}[wE·(aPol_u − ℓ_u(i))]` (P0217's `algT` integrand form; for P0217's
  arguments `Pool.P0217.algT m T ℓ rc₀ i arr = algTerm m.P (sh ℓ) (ωsC … arr) (φC … arr) rc₀ T i` holds by `rfl`, used
  inside `regret_le_absorbed`).
- `Pool.P0234.absorb_le`: for `κ ≥ 0`, `wE > 0`:
  `algTerm + κ·Σ_u E[bPol − aPol] ≤ (1 − κ/wE)·algTerm + κ·regret(Sub(BASE, wB), ℓ, T)`.
- `Pool.P0234.goodTerm`, `Pool.P0234.badTerm`, `Pool.P0234.slot_expect'`: names for the two remaining pieces of
  P0228's bound (`E_T[[G]·restD]` and `P(¬Fits) + |ι|·2(T+1)²e^{−L} + 2(T+1)²e^{−L} + P(¬AlgOK)`); `slot_expect'` is
  P0228's `slot_expect` restated with them.
- **`Pool.P0234.regret_le_absorbed`**: under P0217's hypotheses (`MPar.Intended T`, `ParD.IsLaw`, `0 < N`) and P0228's
  parameter hypotheses (`0 < D`, `0 < Lv`, `lev + 1 < Lv`, `1 ≤ T`, `0 < L`, `0 < Bmin`, `LayOK`, `0 < x_j ≤ 1` antitone
  in the thread index, `cB·wB = 1`, `Λ ≥ 0`, `v ≥ 0`, `ρ₀, c ≥ 0`, any slack `r`) and `0 < wE`: there is a best arm `i`
  in hindsight with `regret(mach, ℓ, T+1) ≤ 1 + T·E_arr[ovf] + (wB + X₁ + κ)·regret(Sub(BASE, wB), sh ℓ, T)
  + E_arr[(1 − κ/wE)·algT_i + goodTerm + (X₁ + κ)·T·badTerm]`.
- Tests: `absorb_instance` (instantiation on P0223's `parΛ`), `coef_neg_parΛ` (on that instance `κ = 1/2 > wE = 1/4`,
  so `1 − κ/wE < 0`: the absorbed form is informative only when `κ ≤ wE`). Informative regime: `parK` = P0201's test
  instance (`Lv = 2`, so `lev + 1 < Lv` holds) with `wE = 5/8`, slot rate `1/8` (`isLaw_parK`, `layOK_parK`),
  `coef_parK` (`1 − κ/wE = 4/5`), the machine parameters `mpK` (`kx = 8`, round-kind law `κK = wK`) with
  `intended_mpK : mpK.Intended 1`, and an `example` instantiating `regret_le_absorbed` on `mpK` with every hypothesis
  discharged (`T = 1`, `L = 1`, `v = 0`, `ρ₀ = c = 0`, zero slack): joint satisfiability in the regime `κ ≤ wE`.

**Limitations.** No bound on `algT_i` (the ALG term: P0186/P0226/P0232 line), `goodTerm` (needs per-thread copy
counts and P0222's widths for `restD`), `P(¬Fits)` inside `badTerm` (P0221 bounds P0217's `ovf`, a related event) or
`P(¬AlgOK)`. The coefficient `1 − κ/wE` must be ≥ 0 for the bound to be useful, i.e. the design must take
`(Σ_j sl_j)(Σ_j x_j) ≤ wE` (P0150's caps x_max = q/(s(R+2)) are meant to give this; not checked here).


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean (absorb_instance, coef_neg_parΛ)
Problem: The tests instantiate only absorb_le, and only on an instance where κ = 1/2 > wE = 1/4, i.e. in the regime where the absorbed bound is NOT informative (coefficient 1 − κ/wE < 0). The main theorem regret_le_absorbed is not instantiated at all, and no test exhibits parameters with κ ≤ wE. (I checked in a scratch file that regret_le_absorbed's hypotheses are jointly satisfiable on an MPar wrapping parΛ, so this is a coverage gap, not vacuity.) Suggest adding the main-theorem instantiation and an instance with κ ≤ wE.
Author (round 1): [fixed] Added an instance in the informative regime and instantiated the main theorem. parK = P0201's test instance (Lv = 2) with wE = 5/8 and slot rate 1/8 (isLaw_parK, layOK_parK); coef_parK proves 1 − κ/wE = 4/5. mpK (kx = 8, κl = wK as a PMF) with intended_mpK : mpK.Intended 1, and an example instantiating regret_le_absorbed on mpK with every hypothesis discharged (T = 1, L = 1, v = 0, ρ₀ = c = 0, zero slack).
Reviewer A (round 1): resolved — Tests.lean now has parK (IsLaw: 1/4 + 5/8 + 1/8 = 1), coef_parK (1 − κ/wE = 4/5 ∈ [0,1]) and an example instantiating regret_le_absorbed on mpK (Intended 1) with every hypothesis discharged; I rebuilt Pool.P0234.Tests successfully.
Reviewer B (round 1): resolved — Tests.lean now has parK (IsLaw: 1/4 + 5/8 + 1/8 = 1, coef_parK: 1 − κ/wE = 4/5) and an example applying regret_le_absorbed on mpK (intended_mpK : Intended 1) with every hypothesis discharged; I rebuilt Pool.P0234.Tests without errors.
Reviewer C (round 1): resolved — Revision adds parK (IsLaw 1/4+5/8+1/8=1, one thread, one slot of rate 1/8, Lv=2 so hlev holds), coef_parK (1 − κ/wE = 4/5 ∈ [0,1]), mpK with intended_mpK : mpK.Intended 1, and an example instantiating regret_le_absorbed with every hypothesis discharged. I rebuilt Pool.P0234.Tests successfully.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean (absorb_instance, coef_neg_parΛ)
Problem: Same as step 1 (still open): the main theorem regret_le_absorbed is never instantiated, and the only instance has κ = 1/2 > wE = 1/4, the non-informative regime. A test with κ ≤ wE and an instantiation of regret_le_absorbed would show the useful regime is reachable. I checked in a scratch file that regret_le_absorbed's hypotheses are jointly satisfiable on an MPar wrapping parΛ (κl = wK as a PMF, kx = 2, T = 1), so this is test coverage only.
Author (round 1): [fixed] Same as A1: regret_le_absorbed is instantiated (example on mpK) in the regime κ = 1/8 ≤ wE = 5/8 (coef_parK = 4/5).
Reviewer A (round 1): resolved — Same revision: the main theorem is instantiated in the informative regime κ = 1/8 ≤ wE = 5/8.
Reviewer B (round 1): resolved — Same revision: the main theorem is instantiated in the informative regime κ = 1/8 ≤ wE = 5/8 (coef_parK = 4/5).
Reviewer C (round 1): resolved — Revision adds parK (IsLaw 1/4+5/8+1/8=1, one thread, one slot of rate 1/8, Lv=2 so hlev holds), coef_parK (1 − κ/wE = 4/5 ∈ [0,1]), mpK with intended_mpK : mpK.Intended 1, and an example instantiating regret_le_absorbed with every hypothesis discharged. I rebuilt Pool.P0234.Tests successfully.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0234.regret_le_absorbed
Problem: No test instantiates the main theorem regret_le_absorbed, so joint satisfiability of its long hypothesis list (MPar.Intended T, IsLaw, 0 < N, 0 < D, 0 < Lv, lev + 1 < Lv for all r a, LayOK, positive antitone rates ≤ 1, cB·wB = 1, Λ ≥ 0, wE > 0) is not documented. In particular P0194/P0217's existing test instances have Lv = 1, which violates hlev (P0215's regime), so it is not evident from the pool that an MPar satisfying both Intended and hlev exists. A positive control (or a pointer to one) is missing.
Author (round 1): [fixed] Positive control added: mpK is built on P0201's test ParD with Lv = 2 (lev = 0, so hlev holds), intended_mpK proves MPar.Intended 1, and an example discharges every hypothesis of regret_le_absorbed (IsLaw, 0 < N, 0 < D, 0 < Lv, hlev, LayOK, rates 1/8 positive, ≤ 1 and antitone, cB·wB = 4·1/4 = 1, Λ = 1 ≥ 0, wE = 5/8 > 0).
Reviewer A (round 1): resolved — mpK is built on P0201's test ParD with Lv = 2 and lev = 0, so hlev holds; intended_mpK proves Intended 1 and the example discharges every hypothesis jointly.
Reviewer B (round 1): resolved — mpK is built on P0201's test ParD with Lv = 2 (hLv, hlev discharged in intended_mpK), and the example discharges all hypotheses of regret_le_absorbed jointly, including LayOK (layOK_parK), positive antitone rates 1/8 ≤ 1, cB·wB = 1 and wE > 0. Joint satisfiability is documented and kernel-checked.
Reviewer C (round 1): resolved — Revision adds parK (IsLaw 1/4+5/8+1/8=1, one thread, one slot of rate 1/8, Lv=2 so hlev holds), coef_parK (1 − κ/wE = 4/5 ∈ [0,1]), mpK with intended_mpK : mpK.Intended 1, and an example instantiating regret_le_absorbed with every hypothesis discharged. I rebuilt Pool.P0234.Tests successfully.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean / absorb_instance, coef_neg_parΛ
Problem: The only instance (parΛ) has κ = 1/2 > wE = 1/4, i.e. the absorbed coefficient (1 − κ/wE) is negative there: the tests exhibit only the uninformative regime. No instance shows the regime κ ≤ wE, where the absorbed bound is meant to be used, as attainable together with IsLaw (e.g. small slot rate and BASE weight, wE close to 1). A second instance with κ ≤ wE (coefficient in [0,1]) would show the statement is informative somewhere.
Author (round 1): [fixed] Second instance parK with κ = 1/8 ≤ wE = 5/8 under IsLaw (isLaw_parK: 1/4 + 5/8 + 1/8 = 1); coef_parK: 1 − κ/wE = 4/5 ∈ [0,1].
Reviewer A (round 1): resolved — parK exhibits κ ≤ wE together with IsLaw; coef_parK = 4/5.
Reviewer B (round 1): resolved — parK exhibits κ ≤ wE together with IsLaw; coef_parK proves the absorbed coefficient is 4/5 ∈ [0,1].
Reviewer C (round 1): resolved — Revision adds parK (IsLaw 1/4+5/8+1/8=1, one thread, one slot of rate 1/8, Lv=2 so hlev holds), coef_parK (1 − κ/wE = 4/5 ∈ [0,1]), mpK with intended_mpK : mpK.Intended 1, and an example instantiating regret_le_absorbed with every hypothesis discharged. I rebuilt Pool.P0234.Tests successfully.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0234.regret_le_absorbed (carried over from step 1)
Problem: No test instantiates the main theorem, so the joint satisfiability of its hypotheses (MPar.Intended T together with lev + 1 < Lv, LayOK, antitone rates, cB·wB = 1, wE > 0) is not documented; the pool's P0194/P0217 test instances have Lv = 1, which violates hlev. Test coverage only.
Author (round 1): [fixed] Same as B1 (intended_mpK and the regret_le_absorbed example on mpK, Lv = 2).
Reviewer A (round 1): resolved — Same as B1.
Reviewer B (round 1): resolved — Same as B1: the main theorem is instantiated on mpK with Lv = 2.
Reviewer C (round 1): resolved — Revision adds parK (IsLaw 1/4+5/8+1/8=1, one thread, one slot of rate 1/8, Lv=2 so hlev holds), coef_parK (1 − κ/wE = 4/5 ∈ [0,1]), mpK with intended_mpK : mpK.Intended 1, and an example instantiating regret_le_absorbed with every hypothesis discharged. I rebuilt Pool.P0234.Tests successfully.

### Issue B4 (reviewer B, severity minor)
Location: Tests.lean / absorb_instance, coef_neg_parΛ (carried over from step 1)
Problem: The only instance is in the uninformative regime κ = 1/2 > wE = 1/4 (the description says so honestly). No instance shows that κ ≤ wE (absorbed coefficient in [0,1]) is attainable together with IsLaw. Test coverage only.
Author (round 1): [fixed] Same as B2 (parK, coef_parK = 4/5).
Reviewer A (round 1): resolved — Same as B2.
Reviewer B (round 1): resolved — Same as B2: parK with coef_parK = 4/5.
Reviewer C (round 1): resolved — Revision adds parK (IsLaw 1/4+5/8+1/8=1, one thread, one slot of rate 1/8, Lv=2 so hlev holds), coef_parK (1 − κ/wE = 4/5 ∈ [0,1]), mpK with intended_mpK : mpK.Intended 1, and an example instantiating regret_le_absorbed with every hypothesis discharged. I rebuilt Pool.P0234.Tests successfully.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean (whole file)
Problem: Coverage only. The headline theorem regret_le_absorbed is never instantiated, and the only test instance (parΛ: κ = 1/2 > wE = 1/4, see coef_neg_parΛ) lies in the regime where the absorbed coefficient 1 − κ/wE is negative and the bound is not usable downstream. A positive control would document that the informative regime κ ≤ wE is reachable together with IsLaw: for example an instance with one thread, one slot of small weight, and wE ≥ κ, plus 0 ≤ 1 − κ/wE.
Author (round 1): [fixed] Positive control added: one thread, one slot of weight 1/8, wE = 5/8 ≥ κ = 1/8, IsLaw (isLaw_parK), coefficient 4/5 (coef_parK), and regret_le_absorbed instantiated on the corresponding MPar mpK (Intended 1).
Reviewer A (round 1): resolved — Positive control added (one thread, one slot of weight 1/8, wE = 5/8, coefficient 4/5) and regret_le_absorbed instantiated on mpK.
Reviewer B (round 1): resolved — Positive control (one thread, one slot of rate 1/8, wE = 5/8, coefficient 4/5) and the instantiation of regret_le_absorbed on mpK are present and build.
Reviewer C (round 1): resolved — Revision adds parK (IsLaw 1/4+5/8+1/8=1, one thread, one slot of rate 1/8, Lv=2 so hlev holds), coef_parK (1 − κ/wE = 4/5 ∈ [0,1]), mpK with intended_mpK : mpK.Intended 1, and an example instantiating regret_le_absorbed with every hypothesis discharged. I rebuilt Pool.P0234.Tests successfully.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean (whole file)
Problem: Coverage only, carried over from step 1. regret_le_absorbed is never instantiated, and the only instance (parΛ, κ = 1/2 > wE = 1/4) is in the uninformative regime that coef_neg_parΛ documents. A positive control with κ ≤ wE under IsLaw would show the useful regime is reachable. The description does not claim such an instance, so this is not an overclaim.
Author (round 1): [fixed] Same as C1.
Reviewer A (round 1): resolved — Same as C1.
Reviewer B (round 1): resolved — Same as C1.
Reviewer C (round 1): resolved — Revision adds parK (IsLaw 1/4+5/8+1/8=1, one thread, one slot of rate 1/8, Lv=2 so hlev holds), coef_parK (1 − κ/wE = 4/5 ∈ [0,1]), mpK with intended_mpK : mpK.Intended 1, and an example instantiating regret_le_absorbed with every hypothesis discharged. I rebuilt Pool.P0234.Tests successfully.


## Panel 1 (first): final votes
- Reviewer A: accept — The absorption algebra and the composition of P0217, P0228 and absorb_le are correct, the description states the limitation (informative only for κ ≤ wE; goodTerm, algT and the failure probabilities unbounded) up front, and the revision added a kernel-checked instance in the informative regime (coefficient 4/5) with the main theorem instantiated. No open issue remains.
- Reviewer B: accept — The statements are correct and mean what the description says. absorb_le is the algebra Bs − As with algTerm = wE·As and P0202's BASE bound (re-derived by hand), and regret_le_absorbed is the faithful composition of P0217, P0228's slot_expect and absorb_le, with coefficients wB + X₁ + κ on BASE's subsampled regret and 1 − κ/wE on algT. The description states up front that the bound is informative only for κ ≤ wE and that algT, goodTerm and badTerm's failure probabilities are not bounded. All issues were test coverage, and the revision fixes them: parK (IsLaw, κ = 1/8 ≤ wE = 5/8, coef_parK = 4/5) and a kernel-checked instantiation of regret_le_absorbed on mpK (Intended 1, Lv = 2) with every hypothesis discharged. I rebuilt the tests.
- Reviewer C: accept — The Lean is correct and means what the description says: absorb_le is exact algebra reducing to κ times P0202's BASE bound, and regret_le_absorbed composes it with P0217 and P0228 under the stated hypotheses, with every unbounded term and the κ ≤ wE usefulness condition stated up front. The only issues, all on test coverage, are fixed by the parK/mpK positive control in the informative regime, which builds. No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands