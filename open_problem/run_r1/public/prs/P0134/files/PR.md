type: lemma
title: The estimated loss of the one-free-observation machine (array side): it satisfies P0126's learner hypothesis (P0089's interval regret on the virtual losses, scaled by Ns) and is unbiased up to overflow — averaging a unit's slot, E[array-side real loss] ≤ E[estimated loss] + P(overflow at that unit); plus congruence of P0089/P0096's Hedge in its history and a one-coordinate averaging lemma
tags: one-free-query, estimation, machine, upper-bound
depends: P0070, P0089, P0095, P0096, P0104, P0105, P0111, P0119, P0126, P0128

**Limitations up front.**
- Array side only. Everything is about the FO process driven by P0091's coin array and uniform slots (`FA`), with
  the Hedge computed from the virtual losses. Identifying the machine's day losses with `Areal`, and the
  final regret, are in the follow-up (drafted, depends on this PR).
- `hA_Aest` needs P0113's regime `Hyp (pv p) NE` (for P0089's `NE ≤ 2^L` and `δ > 0`) and `η > 0`.
- The unbiasedness holds per unit and in expectation over that unit's slot. It needs the members to fit in the
  slots; otherwise the overflow indicator `Ov` pays.
- `Areal` is the array-side real loss (Hedge average of the real losses for `FA`). No declaration here identifies
  it with P0128's machine's expected loss. It is a real loss only under `Hyp (pv p) NE` (`NE ≤ 2^L`): `E_Areal_le`
  does not assume `Hyp`, and for units `a ≥ 2^L` no dyadic specialist is awake, so `pF ≡ 0` and
  `Areal = Aest = 0` even when copies are present (the inequality stays true).

## What is proved

**Tools** (`Pool/P0134/Tools.lean`)
- `Pool.P0134.pw_congr`, `pprob_congr`, `st_congr`, `ρM_congr` and **`pprobM_congr`**: P0089's weights and play
  distribution at round `t`, and P0096's integer state and perturbation, read the awake sets of rounds `≤ t` and
  the losses of rounds `< t` only.
- **`Pool.P0134.sum_wR_coord`**: under i.i.d. coordinates (P0070's `wR`), suppose `H` does not read coordinate `a`
  and averaging `G` over coordinate `a` gives at most `H`. Then `E[G] ≤ E[H]`. The proof uses `Equiv.piSplitAt`.

**Estimated loss** (`Pool/P0134/Estimate.lean`). The array-side objects:
- `Pool.P0134.FA ω' yy`: P0095's `foRun` with margin `Ns·θ`, real losses P0128's `LF`, P0091's array coins and
  slots `extY yy`.
- `presF`, `obsF` and `bF` (the virtual bit: the real bit if observed, `0` otherwise).
- `awF`, `bTF` and `pF`: P0089/P0096's play distribution on the virtual losses.
- **`Pool.P0134.Areal`**: the array-side real loss: the Hedge average of the real losses, or arm `0`'s loss when
  the pool is empty.
- **`Pool.P0134.Aest`**: `Ns ×` the Hedge average of the virtual losses.
- `Pool.P0134.BadF`: some start pool exceeds `Ns`.
- `Pool.P0134.VF` (members) and `Pool.P0134.Ov` (overflow of a unit).

The learner hypothesis:
- `Pool.P0134.Chat_FA_succ`: the estimate increment is `Ns · bF`.
- **`Pool.P0134.hA_Aest`**: on every interval of a copy's presence,
  `Σ Aest ≤ Ĉ f b − Ĉ f a + Ns·(2L+1)(log |Spec| + δ·NE)/η + Ns·(η/2)(b−a)`.
  This is P0089's `hedge_interval_hyp` on the virtual losses `bF ∈ {0,1}`, with P0096's `|ρM| ≤ δ/2`, multiplied
  by `Ns`. It is exactly P0126's learner hypothesis `hA`.

Unbiasedness:
- Changing unit `a`'s slot changes nothing at or before unit `a` except the observation of unit `a`:
  `extY_update`, `FA_update`, `presF_update`, `obsF_update`, `obsF_update_self`, `pF_update` (via `pprobM_congr`),
  `Areal_update`, `VF_update` and `Ov_update`.
- Bounds and support: `presF_mem`, `pF_nonneg`, `pF_eq_zero`, `sum_pF_le`, `LF_le_one`, `LF_nonneg`,
  `Areal_le_one`, `Aest_nonneg`, `Aest_le` (`≤ Ns`) and `bF_le_one`.
- **`Pool.P0134.avg_unit`**: `Σ_z (1/Ns)(Areal − Aest − Ov)(yy with slot a := z) ≤ 0`. Only this inequality is
  exported. Inside its proof, in the no-overflow case the slot average of `Aest` equals `Areal` (P0105's
  `slotSum_occSort`; awake copies are members); that equality is not stated as a separate lemma. In the overflow
  case `Ov = 1` pays.
- **`Pool.P0134.E_Areal_le`**: `E_yy[Areal a] ≤ E_yy[Aest a + Ov a]`, from `sum_wR_coord`. `E_sum_Areal_le` is the
  sum over units.
- `Pool.P0134.Ov_le_notGood` and `Pool.P0134.bad_le_notGood`: overflow, and a bad array, each contradict P0119's
  `GoodA` (via P0104's `Lt_succ` for the flattened pools).

## Tests (`Pool/P0134/Tests.lean`)
On P0104's instance `prmEx`:
- `E_Areal_le` at unit `0` of a 2-unit horizon;
- `Aest ≤ Ns` and `Areal ≤ 1`;
- `sum_wR_coord` on a coordinate-free integrand;
- **`hA_Aest`** on `prmEx` with `NE = 4`: P0113's regime holds (P0128's `hyp_pv_example`) and `η = 1/2 > 0`. One
  instance is for every interval of presence, and one is fully closed on the empty interval;
- a **negative control**: the averaging hypothesis of `sum_wR_coord` fails for an indicator of the averaged
  coordinate with `H = 0`.

## Why it matters

P0126 bounds `E[Σ(A − g)]` for any learner within `α + β·len` of the realized estimates. P0128's machine plays
P0104's Hedge on the virtual losses. This PR supplies the two facts that connect them:
- the machine's estimated loss satisfies P0126's hypothesis;
- in expectation it upper-bounds `Areal`, up to overflow. `Areal` is to be identified with the machine's real
  expected loss in the follow-up (under `Hyp`).

With the drafted follow-up (pathwise identification of the machine's day losses with `Areal`, the coin-law bridge
as in P0116, and P0126), this gives a regret bound for P0128's machine (CLAIMED until that PR merges).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
