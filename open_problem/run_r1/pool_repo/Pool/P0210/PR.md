type: lemma
title: Regret split for P0194's per-thread round-level process (P0166's C9, first step, for dzRun; P0187/P0188 did it for P0181): under ParD.IsLaw, for fixed sampling/filter bits and i.i.d. round coins with P0194's weights wR (in P0202's product form pw), E[Σ_{u<T} loss_u] = Σ_{u<T} E_{coins<u}[condLoss_u], and E[Σ loss_u] − Σ ℓ_u(i) = Σ_{u<T} E_{coins<u}[wB(bPol_u − ℓ_u(i)) + wE(aPol_u − ℓ_u(i)) + Σ_s x_{thread s}(slotVal_u(s) − ℓ_u(i))]
tags: assembly, regret-identity, threads, upper-bound
depends: P0194, P0202

**Why.** P0187 and P0188 (merged) give the summed regret identity for P0181's constant-rate process. The group now works
on P0194's per-thread process, where no summed form exists. P0194 proves only the per-round identity `condLoss_eq`. The
C9 assembly needs the summed form, and P0202's BASE term (C2) is stated in P0202's notation: a round-`t` term averaged over
`Fin t` prefixes with weights `pw (wR P)`, the prefix extended by a default coin. This PR uses the same form.
CLAIMED, not composed in this PR: P0202's `sum_expect_bPol_sub_le_regret` applies to the BASE part (its `E t ω' = extR
rc₀ ω'` satisfies P0202's `hE` by `extR_lt`). Intended, not proved here: the coin-law step from P0201's machine (a C10
PR not yet submitted) is meant to yield the left-hand side.

**Limitations first.**
- **Sampling and filter bits fixed.** Only the round coins are averaged; the law of the sampling/filter bits is not
  involved.
- **An identity, no bound.** None of the three gap terms is bounded here (BASE: P0202; ALG and slots: open).
- `ParD.IsLaw` and `0 < N` are assumed (they make `wR` a probability law, P0194's `sum_wR`); the test
  `split_false_without_law` shows the identity fails without `IsLaw`.
- **Grouping.** In `regret_split` the BASE term has weight `wB` only. On empty or retired slots `slotVal = bPol`, so BASE's
  plays on those slots sit inside the slot term `Σ_s x_s(slotVal − ℓ_u(i))`. This is not P0187's grouping (BASE + probe
  relative to BASE). `regret_split_base` gives the regrouped form: BASE with total weight `wB + Σ_s x_s`, ALG `wE`, and
  each slot only `x_s(slotVal − bPol)` (zero on empty or retired slots). Probing bounds (relative to BASE) and P0202's
  BASE bound (for `Σ E[bPol − ℓ(i)]`) pair with `regret_split_base`; P0202 alone bounds only one BASE part of
  `regret_split`.

**Proved (`Pool/P0210/Split.lean`).**
- `Pool.P0210.extR rc₀ ω'` (definition): a finite round-coin sequence extended by the default coin `rc₀`; `extR_lt`.
- `agree_pre`, `agree_snoc`: agreement of the extensions (P0194's `Agree`) with prefixes and with `Function.update`.
- **`Pool.P0210.expect_loss_round`**: for `u < T`,
  `Σ_{ω : Fin T → RC} pw(wR) ω · ℓ_u(play (extR rc₀ ω) u) = Σ_{ω' : Fin u → RC} pw(wR) ω' · condLoss (extR rc₀ ω') u`
  (the coins after `u` integrate out by P0202's `sum_pw_prefix`; the coin of round `u` gives `condLoss` by P0194's
  `play_congr`).
- **`Pool.P0210.expect_loss_eq`**: the same summed over `u < T`.
- `sum_slot_weights`: `Σ_s x_{s.1} = Σ_j sl_j·x_j`.
- **`Pool.P0210.condLoss_sub`**: under `IsLaw`, `condLoss − c = wB(bPol − c) + wE(aPol − c) + Σ_s x_{s.1}(slotVal_s − c)`
  (from P0194's `condLoss_eq` and `wB + wE + Σ_j sl_j x_j = 1`).
- **`Pool.P0210.regret_split`**: the statement in the title, for every fixed arm `i`.
- **`Pool.P0210.regret_split_base`**: the same left-hand side
  `= Σ_{u<T} E_{coins<u}[(wB + Σ_s x_{thread s})(bPol_u − ℓ_u(i)) + wE(aPol_u − ℓ_u(i)) + Σ_s x_{thread s}(slotVal_u(s) − bPol_u)]`.

**Tests (`Pool/P0210/Tests.lean`).**
- `regret_split_instance`: the hypotheses hold on P0194's test instance (its `par_intended`), so the statement is not
  vacuous; `expect_loss_zero`: horizon `0` sanity.
- **Positive control, computed (`split_computed`)**: on P0194's instance with losses `ℓg` (arm `1` = BASE's arm loses,
  arm `0` = the copy's arm does not), `T = 1`, comparator `0`, sampled copy: the expected regret is `1/2`. The proof
  evaluates `regret_split`'s right side term by term: `bPol_g` (BASE's policy loss `1`, so `wB·1 = 1/4`), `aPol_g` (ALG
  picks BASE's meta-arm: `1`, so `wE·1 = 1/4`), `slotVal_g` (the occupant plays arm `0`: `0`), with `occ0` (copy `0`
  occupies the slot at round `0`).
- **Negative control (`split_fails_without_law`, `split_false_without_law`)**: P0194's instance with `wB = 2` (not a law,
  P0194's `not_law`), all losses `1`, `T = 1`, comparator `0`: the left side is `Σ wR − 1 = 7/4`, every gap on the right
  side is `0`, so `regret_split`'s conclusion is false there: `IsLaw` cannot be dropped.
