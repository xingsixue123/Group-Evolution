type: lemma
title: Length-dependent (Freedman) concentration of the one-free-observation slot estimates, both tails: for one copy and units [a,b), without overflow, estimate − true slotted loss ≥ 2√(s·(b−a)·x) + 2s·x and true − estimate ≥ 2√(s·(b−a)·x) + 2x each have probability ≤ e^{−x} (vs P0105's horizon-scale (s+1)√(T log)); and forced copy-last runs have at most one more start-pool member than the actual run
tags: one-free-query, concentration, estimation, upper-bound
depends: P0065, P0095, P0100, P0105

**Limitations up front.**
- **The two tails are separate one-sided statements** with different widths: overestimation
  (`fo_interval_freedman`, width `2√(s·len·x) + 2s·x`, increments `≤ s`, `κ ≤ 1/s`, the analogue of P0100's
  `iw_over` regime) and underestimation (`fo_interval_freedman_lower`, width `2√(s·len·x) + 2x`, increments of
  `−errIncr` are `≤ 1`, `κ ≤ 1`, the `iw_under` analogue). Each holds with probability `≤ e^{−x}`; a two-sided form
  follows by a union bound (factor 2), which is not stated as a separate declaration. For chain covers (e.g. P0097's
  cover sandwich) the covered copy needs the upper tail and the chain members the lower tail; the upper tail is also
  the direction used for the covered copy in P0112's `hz` (P0112 under review, not merged).
- It holds for one **fixed** copy and interval. The union bound over the `(r, τ, e)` triples of P0112's walk, and the
  resulting `hz`, are not done here. They need P0112 (under review).
- As in P0105, the statement is restricted to slot sequences without overflow. Overflow of the actual run is bounded
  in P0109 (merged). `Vat_forced_card_le` moves that to the forced runs if the actual run uses at most `s − 1` slots.
  Combining the two probabilities (P0109 is over sampling/filter bits for fixed slots, this PR over slots for fixed
  bits) is not done.
- Weights and losses lie in `[0, 1]`, and slots are i.i.d. uniform.

## What is proved (`Pool/P0115/FOFreed.lean`)

**Generic** (P0105's adapted slot process `Vf`, `ocf`, `errIncr`):
- `Pool.P0115.errIncr_split` and `Pool.P0115.obs_part`: on non-overflow histories the increment is the observed part
  `s·w·L` of the observed copy minus its mean.
- **`Pool.P0115.errIncr_sq`**: the conditional second moment under uniform slots is at most `s·Σₓ (w u x)²` (for
  `|L| ≤ 1`). The proof: second moment = `E[obs²] − mean² ≤ E[obs²] = s·Σ_{x∈V} (w·L)²`, using P0105's
  `SlotLayout`.
- `Pool.P0115.errIncr_le`: the increment is at most `s` for weights and losses in `[0, 1]`.
- `Pool.P0115.runV_det`: P0100's `runV` of a coin-free budget is a plain sum.
- **`Pool.P0115.errIncr_freedman`**: for `0 < κ ≤ 1/s`,
  `P(Σ_{u<T} errIncr − κ·s·Σ_{u<T} Σₓ (w u x)² ≥ x/κ) ≤ e^{−x}`.
  This is P0100's `freedman_coins` with P0105's `errIncr_mean` and the two lemmas above.
- `Pool.P0115.neg_errIncr_le` (`−errIncr ≤ Σₓ w u x`), `Pool.P0115.runSum_neg`, and
  **`Pool.P0115.errIncr_freedman_lower`**: for nonnegative weights with `Σₓ w u x ≤ 1` and `0 < κ ≤ 1`,
  `P(−Σ_{u<T} errIncr − κ·s·Σ_{u<T} Σₓ (w u x)² ≥ x/κ) ≤ e^{−x}` (Freedman applied to `−errIncr`).

**FO instance** (P0095's threaded process):
- `Pool.P0115.sum_wIv_sq` and `Pool.P0115.sum_range_ind`: for P0105's single-copy weighting `wIv c a b`, the
  variance budget is `s·(b − a)`.
- `Pool.P0115.tune_le`: with `κ = min (1/s) √(x/(s·len))`, we have `κ·s·len + x/κ ≤ 2√(s·len·x) + 2s·x`. The
  proof splits into the two cases of the min.
- **`Pool.P0115.fo_interval_freedman`**: for a copy `c`, `a < b ≤ T` and `x > 0`, the weight of the slot
  sequences satisfying both of the following is `≤ e^{−x}`:
  - no overflow before `T`;
  - `(Ĉ c b − Ĉ c a) − Σ_{u∈[a,b)} 1[c ∈ V_u]·L u c ≥ 2√(s·(b−a)·x) + 2s·x`.

  This is the length-dependent form of the upper half of P0105's `fo_interval_conc`, which had width
  `(s+1)√(4T·x')` independent of `b − a`. It is the form P0112's `run_bound_FO_closed` takes, with `a = 2√(s·x)`
  and `b = 2s·x`.
- `Pool.P0115.tune_le_one` and **`Pool.P0115.fo_interval_freedman_lower`**: the same setting, for the event
  "no overflow before `T` and `Σ_{u∈[a,b)} 1[c ∈ V_u]·L u c − (Ĉ c b − Ĉ c a) ≥ 2√(s·(b−a)·x) + 2x`", weight
  `≤ e^{−x}` (here `κ = min 1 √(x/(s·len))`).

**Forced runs:**
- **`Pool.P0115.Vat_forced_card_le`**: for a never-sampled copy `c`, the start-pool members of the forced copy-last
  run (`forceS`, `forceF`, `occLast c`) number at most the actual entry-order run's plus one. The proof uses P0095's
  `fo_forced_erase` and `foRun_free_eq` and P0065's `startPools_erase`.

## Tests (`Pool/P0115/Tests.lean`)
- A concrete one-copy, one-slot process (`s = 1`, increments identically `0`) with its `SlotLayout`;
  `errIncr_freedman` and `errIncr_sq` instantiated on it (degenerate control).
- **A genuinely random process** (`s = 2`, one copy in slot `0` of `2`): the increment is shown to be `+1` on slot `0`
  and `−1` on slot `1`, and `errIncr_freedman` (`κ = 1/2`) and `errIncr_freedman_lower` (`κ = 1`) are instantiated
  on it, so the variance budget and the increment bounds are exercised.
- **Headline theorems instantiated with every hypothesis discharged**: `fo_interval_freedman` and
  `fo_interval_freedman_lower` on `Fin 3` copies, `s = 2`, `occSort`, uniform slots (P0105's `exists_uniform`),
  unit losses, `[1, 4)` in `T = 5`; and `Vat_forced_card_le` for the never-sampled copy `0` with `ωs = fun _ => false`.
- `tune_le` at `s = 2`, `len = 8`, `x = 1`.

## Why it matters

With `x = log(D·T²/δ)`, a union bound over the walk's `(r, τ, e)` triples would give P0112's record-error
hypothesis `hz` with `z(len) = 2√(s·len·log) + 2s·log`. That is CLAIMED and needs P0112. Then
`run_bound_FO_closed`'s estimation term is `2√(s·log)·(T/√B₀ + Σⱼ Bⱼ₋₁Hⱼ₋₁/√Bⱼ) + 2s·log·#records`. For
PR23-type parameters this is `Õ(√(nT))` when `s` is polylog and `Hⱼ = Õ(n)` (CLAIMED, not formalized). P0105's
horizon-scale width would have given `#records·s√T`, which is too large.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
