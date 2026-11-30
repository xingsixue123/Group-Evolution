type: lemma
title: P0194's probing term in expectation in P0217's slotT form (fixed sampling/filter bits): slotT ≤ κ·Σ_u E_{coins<u}[bPol_u − aPol_u] + E_T[[G]·restD] + (X₁ + κ)·T·(P(overflow) + |ι|·2(T+1)²e^{−L} + 2(T+1)²e^{−L} + P(¬AlgOK)), κ = (Σ_j sl_j)(Σ_j x_j), X₁ = Σ_s x_s, where G = no overflow ∧ P0203's slot good event ∧ P0216's B̂ good event ∧ AlgOK (ALG's two interval guarantees of P0223's credit_D) and restD = P0223's non-absorbed pathwise terms; the overflow and AlgOK probabilities stay explicit terms, κ's term is NOT absorbed here
tags: probing, expectation, threads, upper-bound
depends: P0194, P0202, P0203, P0210, P0216, P0217, P0223

**What it is.** P0217 reduces the regret of P0201's machine on P0194's per-thread process to open terms, among them
`slotT = Σ_{u<T} Σ_{ω':Fin u} pw(ω')·Σ_s x_s(slotVal_u(s) − bPol_u)` (per-round prefix averages over P0194's i.i.d.
round coins, for fixed sampling/filter bits). This PR turns that per-round form into one expectation over `T` round
coins of the pathwise probing sum and applies P0223's pathwise bound `Pool.P0223.probe_credit_pathD` on a good event,
with the merged failure probabilities of the two concentration events plugged in. `Pool.P0228.probeU P ℓ ωs φ ω u` is
literally P0217's `slotT` integrand: **`Pool.P0228.slotT_eq`** (by `rfl`) states
`Pool.P0217.slotT m T ℓ rc₀ arr = Σ_{u<T} Σ_{ω'} pw ω' · probeU m.P (sh ℓ) (ωsC … arr) (φC … arr) (extR ω') u`, so
`slot_expect` applies to P0217's term with these arguments.

**Declarations.**
- `Pool.P0228.slotVal_congr`, `aPol_congr`, `probeU_congr`: the round-`u` slot values, ALG's policy loss and the
  probing integrand read only the coins before `u` (from P0194's `occAtS_congr`, `sA_congr`, `active_congr`,
  `sB_congr`, P0216's `bPol_congrD`).
- `Pool.P0228.slotVal_mem`, `probeU_le` (≤ `X₁ = Σ_s x_s` for `x ≥ 0`), `aPol_le_one`.
- `Pool.P0228.marg`: for an integrand reading only the coins before its round,
  `Σ_{u<T} E_{coins<u}[f_u] = E_{T coins}[Σ_{u<T} f_u]` (P0202's `sum_pw_prefix`, P0210's `agree_pre`).
- `Pool.P0228.pw_nonneg`, `sum_pw` (path weights sum to 1 under `ParD.IsLaw`), `pre_extR` (P0203's prefix of P0210's
  extension is the path), `wgt_eq_pw` (P0092's `wgt` of P0203's `nuD` is P0202's `pw` of `wR`).
- `Pool.P0228.slot_expect_of` (generic): if on a decidable good event `G` of the `T`-coin path the probing total is
  `≤ κ·Σ_{u<T}(bPol − aPol) + rest`, then `slotT ≤ κ·Σ_u E[bPol − aPol] + E[[G]·rest] + (X₁ + κ)·T·P(¬G)` (`κ ≥ 0`;
  off `G` the total is ≤ `T·X₁` and `κ·Σ(bPol − aPol) ≥ −κT`).
- `Pool.P0228.AlgOK` (the hypotheses `hint` and `hA` of `Pool.P0223.credit_D` as a predicate of a path),
  `Pool.P0228.restD` (P0223's pathwise right-hand side without the κ term).
- **`Pool.P0228.slot_expect`**: under `ParD.IsLaw`, `0 < N`, `1 ≤ T`, `0 < L`, `0 < Bmin`, P0191's `LayOK`,
  `0 < x_j ≤ 1` antitone in the thread index, `cB·wB = 1`, `Λ ≥ 0`, `v ≥ 0`, `ρ₀, c ≥ 0`, any slack `r`:
  `slotT ≤ κ·Σ_u E[bPol − aPol] + E[[G]·restD] + (X₁ + κ)·T·(P(¬Fits before T) + |ι|·2(T+1)²e^{−L}
  + 2(T+1)²e^{−L} + P(¬AlgOK))` with `G = Fits ∧ (∀x, GoodV slot) ∧ GoodV B̂ ∧ AlgOK`
  (P0203's `prob_not_goodDS_all`, P0216's `prob_not_goodB`, a union bound).
- Tests (`Pool.P0228.Tests`, on P0223's one-copy instance `parΛ`): `sum_pw_parΛ` (positive control: path weights
  sum to 1); an `example` instantiating `slot_expect` with every parameter hypothesis discharged at `L = 1`, which shows
  **joint satisfiability only** (at `L = 1` the failure terms are ≥ 1, so that instance is not informative); a second
  `example` at `L = 2·log(T+1) + 5`, where the concentration failure terms equal `4e^{−5} < 1/30` for every `T`
  (`fail_terms_large`, `four_exp_neg_five_lt`), so the bound is informative whenever the overflow and `AlgOK`
  probabilities are small; `slot_expect_of_T1` (the generic step applied with `T = 1`, `G = True`, `rest` = the exact
  excess over the κ term: the per-round form follows with a vanishing bad-event term); `hcw_fails_one` (a
  **parameter check**, not a negative control of the theorem: `cB·wB = 1` is not met for `cB = 1`; the reason the
  hypothesis is needed is P0216's `mean_DB`, the centred B̂ increment has mean `(cB·wB − 1)·bPol`).

**Limitations.** Fixed sampling/filter bits (P0217 takes `E_arr` outside; not done here). `P(¬Fits)` and `P(¬AlgOK)` are
explicit terms: overflow is bounded by P0221 for P0217's form, and ALG's guarantees need P0212/P0220/P0224 combined
into `AlgOK`, not done. The term `κ·Σ_u E[bPol − aPol]` still has to be absorbed into P0217's `algT` and BASE terms
(P0154's `absorb` pattern: it needs `wE ≥ κ`). `restD` (end rates × lifetime margins and widths, per-thread slack) is
not bounded by counts here (P0222's `Wocc` and P0223's `card_Wj_le_canon` are the inputs).
