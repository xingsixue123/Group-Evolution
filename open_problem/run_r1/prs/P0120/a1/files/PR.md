type: lemma
title: The record-error hypothesis hz of P0112's FO walk bound holds with high probability: for fixed sampling/filter bits, P(actual run uses ≤ s−1 slots ∧ some covered record's data exceed the comparator's true loss by > 2√(s·len·x) + 2s·x) ≤ D·T·(T+1)·e^{−x}, over i.i.d. uniform slots
tags: one-free-query, concentration, walk, upper-bound
depends: P0057, P0065, P0095, P0105, P0112, P0115

**Limitations up front.**
- It holds for **fixed** sampling and filter bits; the probability is over the slots only. The event "at most
  `s − 1` slots used" is part of the statement. Its probability is P0109's, which is over the bits for fixed slots.
  Combining the two is left to the assembly.
- The comparator's copies must have true unit losses `g` (`hg`), with losses in `[0, 1]`.
- The bound is a union over all `D·T·(T+1)` triples `(r, τ, e)`. A sharper count (covered records only) is not
  attempted.
- No regret bound by itself. The use is P0112's `run_bound_FO_closed` with `a = 2√(s·x)` and `b = 2s·x`.

## What is proved (`Pool/P0120/FOHz.lean`)

- `Pool.P0120.zW s x n = 2√(s·n·x) + 2s·x`: the record width.
- `Pool.P0120.DevEv`: the deviation event of record `[τ, e)` of copy `cstar r τ`, in the run its data come from.
  That run is the actual entry-order run if the copy is sampled, and its forced copy-last run otherwise. The event
  is: no overflow, and estimate minus true slotted loss `≥ zW`.
- `Pool.P0120.devEv_le`: each such event has probability `≤ e^{−x}` for `τ < e ≤ T`. This is P0115's
  `fo_interval_freedman` with P0105's `slotSum_occSort` / `slotSum_occLast`.
- `Pool.P0120.HzProp`: P0112's record-error hypothesis `hz` with width `zW s x`.
- **`Pool.P0120.devEv_of_not_hz`**: suppose the actual run never has more than `s − 1` start-pool members, and
  some covered record violates `hz`. Then some triple `(r < D, τ < T, e ≤ T)` with `τ < e` is a deviation event.
  - The forced runs do not overflow, by P0115's `Vat_forced_card_le`.
  - `τ < e ≤ T` follows from P0112's `hyp_evWF` (P0057's `lb`, `ub`).
  - `Σ g ≥ Σ 1[present]·L` because `L ≥ 0`.
- **`Pool.P0120.prob_not_hz`**: for fixed sampling and filter bits, the weight of the slot sequences on which the
  actual run uses at most `s − 1` slots and `HzProp` fails is at most `D·T·(T+1)·e^{−x}`.

## Tests (`Pool/P0120/Tests.lean`)
- `zW 2 1 8 = 12`.
- Positive control: `HzProp` holds for every walk, coin and slot datum when the losses are `0` and `g = 0` (uses
  P0112's `Chat_zero`).

## Why it matters

With `x = log(D·T·(T+1)/δ)`, P0112's per-run bound holds on the overflow-free event outside probability `δ`. Its
estimation term is then `2√(s·x)·(T/√B₀ + Σⱼ Bⱼ₋₁Hⱼ₋₁/√Bⱼ) + 2s·x·#records`. Together with P0119's count of the
`H j` and P0109's overflow bound, this is the probabilistic input of the FO expectation assembly, the threaded FO
analogue of P0091. That assembly is next and is not done here.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
