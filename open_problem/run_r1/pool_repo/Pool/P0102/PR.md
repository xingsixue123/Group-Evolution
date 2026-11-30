type: lemma
title: Finite-state implementation of P0089's dyadic-specialist learner (abstract): integer losses since wake + a floor-rounded grid log-normaliser reproduce P0089's perturbed weights exactly, with perturbation ρ ∈ (−ε, 0] and stored integers bounded (loss since wake ≤ u, wake index ≤ kL u ≤ u·⌊η/ε⌋); composed interval guarantee via P0089's hedge_interval_hyp
tags: hedge, machine, boosting, sleeping-experts
depends: P0089, P0019

**What this is (limitations first).**
- Abstract: there is no pool process and no machine type here. The input is any sequence of presence sets `pr u`
  (copies present at round `u`) and natural-number losses `b u f ≤ 1`. The output is a statement about P0089's
  `pw`/`pprob`/`palgLoss` under an explicit integer/grid recursion `Rec`.
- Hypothesis `hent`: copies never come back (a copy absent at `u` and present at `u+1` was absent at every
  `u' ≤ u`). The identities hold at rounds `u < 2^L` (P0089's specialists have starts in `Fin (2^L)`).
- It proves the step that P0089 labels CLAIMED ("a machine that stores each awake specialist's loss and a rounded
  cumulative log-normaliser runs this algorithm"), at the level of the recursion `Rec`. The rounding here is floor
  rounding: `ρ ∈ (−ε, 0]` is kernel-checked (`rho_mem`), hence `|ρ| ≤ ε` (`rho_abs_le`). P0089 sketched round-to-nearest
  with `|ρ| ≤ 2ε_max`.
- No finite state type and no machine (`QMachine`/`QCoinAlg`) are defined. The memory count below is informal
  arithmetic on kernel-checked bounds (`lw_le`, `kL_le`). `Rec` constrains `lw` only on present copies, so a machine must
  reset the entries of absent copies (a design choice for the encoding, not proved here).

**Why.** The threaded (boosted) K-query route to `Õ(√(nT))` (P0086/P0091, with P0089's learner as the learner
hypothesis `hA`) needs a finite-state machine. This PR is the learner half of that machine: per present copy it
stores `L+1` pairs (integer loss since the level-`ℓ` specialist woke, grid index at the wake), and globally one
grid index. By `lw_le` and `kL_le` (losses `≤ 1`, rounds `u < T`), a stored loss is `≤ T` and a stored grid
index is `≤ kL ≤ T⌊η/ε⌋₊`. So, informally (CLAIMED, not formalized: no state type is defined), with `ε = 1/poly(T)`
and `η ≤ 1` these are `(L+1)·(log₂(T+1) + log₂(T⌊η/ε⌋₊+1)) = O(L·log T)` bits per copy, plus one global index.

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
- **`Pool.P0102.rho_mem`**: `−ε < rho u ≤ 0` for every `u`, when `η ≥ 0`, `ε > 0` (any natural losses; it uses
  `0 ≤ log(mA/mA')` from `Pool.P0102.mA'_le`). **`Pool.P0102.rho_abs_le`**: `|rho u| ≤ ε`, under the same
  hypotheses (the earlier hypothesis `b ≤ 1` was unnecessary and is removed).
- `Pool.P0102.logRatio_mem`: `0 ≤ log(mA/mA') ≤ η` when `b ≤ 1`. `Pool.P0102.inc_le`: `inc u ≤ ⌊η/ε⌋₊` (needs
  `b ≤ 1`). `Pool.P0102.kL_le`: `kL u ≤ u·⌊η/ε⌋₊`.
- **`Pool.P0102.lw_le`**: under `Rec` and `b ≤ 1`, for every `u`, present `f` and every `ℓ`:
  `(lw u f ℓ).1 ≤ u` and `(lw u f ℓ).2 ≤ kL u`.
- **`Pool.P0102.rec_stS`**: `Rec` is satisfiable for every input. `Pool.P0102.stS` runs the update from
  `(0, (0,0))` (`Pool.P0102.stepS`), and its components satisfy `Rec`.
- **`Pool.P0102.pprob_eq`** and **`Pool.P0102.palgLoss_eq`**: P0089's played distribution and its expected loss
  at `u < 2^L` are the normalised machine weights, and
  `(Σ_{f∈pr u} (Σ_ℓ mw u f ℓ)·b u f)/mA u`.

- **`Pool.P0102.machine_interval`** (composition, CHECKED). Hypotheses: `Rec`, `hent`, `b ≤ 1`, `η > 0`,
  `ε > 0`, `T ≤ 2^L`, `Nonempty (Spec ι₀ L)`, `s ≤ s' ≤ T`, and `f ∈ pr u` for `s ≤ u < s'`. Then
  `Σ_{u∈[s,s')} (Σ_{g∈pr u} (Σ_ℓ mw u g ℓ)·b u g)/mA u ≤ Σ_{u∈[s,s')} b u f + (2L+1)(log|Spec ι₀ L| + 2εT)/η + (η/2)(s'−s)`.
  The proof applies P0089's `hedge_interval_hyp` with `δ = ε` (`rho_abs_le`), and rewrites each term by
  `palgLoss_eq`.

**Not proved here (CLAIMED).** That the composed bound is exactly the learner hypothesis `hA` of P0086/P0091 in the
form they state it, and its instantiation along a concrete pool process (which must supply `hent` and the presence
intervals), are left to the PR that assembles the threaded machine. The bound is only for rounds `< 2^L`.
