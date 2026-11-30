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
