type: lemma
title: Finite-state implementation of P0089's dyadic-specialist learner (abstract): integer losses since wake + a floor-rounded grid log-normaliser reproduce P0089's perturbed weights exactly, with perturbation |ρ| ≤ ε and grid index ≤ u·⌊η/ε⌋
tags: hedge, machine, boosting, sleeping-experts
depends: P0089, P0019

**What this is (limitations first).**
- Abstract: there is no pool process and no machine type here. The input is any sequence of presence sets `pr u`
  (copies present at round `u`) and natural-number losses `b u f ≤ 1`. The output is a statement about P0089's
  `pw`/`pprob`/`palgLoss` under an explicit integer/grid recursion `Rec`.
- Hypothesis `hent`: copies never come back (a copy absent at `u` and present at `u+1` was absent at every
  `u' ≤ u`). The identities hold at rounds `u < 2^L` (P0089's specialists have starts in `Fin (2^L)`).
- It proves the step that P0089 labels CLAIMED ("a machine that stores each awake specialist's loss and a rounded
  cumulative log-normaliser runs this algorithm"). The rounding here is floor rounding, so `ρ ∈ (−ε, 0]`, and
  `|ρ| ≤ ε` (P0089 sketched round-to-nearest with `|ρ| ≤ 2ε_max`).

**Why.** The threaded (boosted) K-query route to `Õ(√(nT))` (P0086/P0091, with P0089's learner as the learner
hypothesis `hA`) needs a finite-state machine. This PR is the learner half of that machine: per present copy it
stores `L+1` pairs (integer loss since the level-`ℓ` specialist woke, grid index at the wake), and globally one
grid index. With `ε = 1/poly` and `kL ≤ T⌊η/ε⌋` these are `O(L·log T)` bits per copy.

**Definitions** (`Pool/P0102/Learner.lean`).
- `Pool.P0102.blk ℓ u = ⌊u/2^ℓ⌋·2^ℓ`, the aligned level-`ℓ` block containing `u`. `Pool.P0102.aligned_iff`: the
  aligned blocks containing `u` start exactly there. `blk_succ`, `blk_succ_of_dvd`.
- `Pool.P0102.mw u f ℓ = exp(−η·C + ε·(kL u − k))` with `(C, k) = lw u f ℓ`. `Pool.P0102.mA`, `Pool.P0102.mA'`:
  the awake mass before and after the exponential update with the losses of round `u`.
- `Pool.P0102.inc u = ⌊log(mA/mA')/ε⌋₊` (or `0` if nobody is present), and `Pool.P0102.rho u = ε·inc u − log(mA/mA')`.
- `Pool.P0102.Rec`: `kL 0 = 0`; `kL (u+1) = kL u + inc u`; `lw 0 f ℓ = (0,0)` for present `f`. For `f` present at
  `u+1`: if `f` was present at `u` and no new level-`ℓ` block starts at `u+1`, then `(C + b u f, k)`; otherwise
  `(0, kL (u+1))`.
- `Pool.P0102.aw` = P0089's `specAw (· ∈ pr ·)`, `Pool.P0102.cs` = P0089's `specLoss b`.
  `Pool.P0102.spc hu f ℓ` is the awake specialist `(f, ℓ, blk ℓ u)`.

**Proved.**
- `Pool.P0102.sum_awake`: sums over awake specialists = sums over present copies and levels `Fin (L+1)`.
- **`Pool.P0102.pw_eq_mw`**: under `Rec` and `hent`, for `u < 2^L`, P0089's `pw (fun _ => 1) η aw cs rho u` equals
  `mw u f ℓ` at every awake specialist `spc hu f ℓ`. The proof is an induction on `u`: awake specialists get
  P0089's factor `(mA/mA')·exp ρ = exp(ε·inc)` (`Pool.P0102.factor_eq`). Newly awake ones were never awake before
  (`hent`, alignment), so they keep the prior `1` (`Pool.P0102.pw_of_never`).
- **`Pool.P0102.rho_abs_le`**: `|rho u| ≤ ε` when `b ≤ 1`, `η ≥ 0`, `ε > 0`. Via `Pool.P0102.logRatio_mem`:
  `0 ≤ log(mA/mA') ≤ η`.
- `Pool.P0102.inc_le`: `inc u ≤ ⌊η/ε⌋₊`. `Pool.P0102.kL_le`: `kL u ≤ u·⌊η/ε⌋₊`, which gives the bound for a capped
  state component.
- **`Pool.P0102.pprob_eq`** and **`Pool.P0102.palgLoss_eq`**: P0089's played distribution and its expected loss
  at `u < 2^L` are the normalised machine weights, and
  `(Σ_{f∈pr u} (Σ_ℓ mw u f ℓ)·b u f)/mA u`.

Together with P0089's `hedge_interval_hyp` (with `δ = ε`), any machine whose state follows `Rec` along the presence
sets of a pool process is within `(2L+1)(log|Spec| + 2εT)/η + (η/2)·len` of every copy on every interval of its
presence. This is P0086/P0091's learner hypothesis.
