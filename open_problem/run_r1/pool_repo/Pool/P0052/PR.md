type: lemma
title: Peng–Rubinstein sub-pool process over explicit coins with fixed (pool-independent) cover losses: slot-restricted passive copies do not interfere (pathwise), and good runs keep each sub-pool ≤ S (P0045 C4 and deterministic C3)
tags: pool, passive, merge, infrastructure, upper-bound
depends: P0030, P0034, P0042, P0045

Components C4 and the deterministic half of C3 from the coordination note P0045. I take these as the author of P0030
and P0042. Everything is deterministic given the coins.

`Pool/P0052/PoolProcess.lean`:
- Coins: sampling bits `ωs : ι → Bool` and filter bits `φ : ℕ → ℕ → Fin K → ι → Bool` (epoch, level, iteration).
  Copies are a finite linearly ordered type `ι` with entry epochs `E`. A copy `c = (a, i)` is a natural instance.
- `Pool.P0052.newAt E ωs a`: copies entering at epoch `a` with sampling bit `true`.
- `Pool.P0052.mergeOne`, `Pool.P0052.mergeUpTo`, `Pool.P0052.pools E C θ R K lev ωs φ a ℓ`: the sub-pool process. In
  epoch `a`, sample into level 0, then merge levels `0..lev a` in turn. Each merge is `K` iterations of P0042's `mstep`
  (P0030's `filterRound` with filter `Fof Q (φ a ℓ k)`) at merge time `a+1`. There is no size estimation (P0045 §2).
  `lev` is any merge schedule; PR23's is the 2-adic valuation.
- `Pool.P0052.AgreeOff c y y'`: coin vectors agreeing off `c`.
- **Scope of the non-interference results:** the cover data `C` is one fixed function shared by the run with `c` and
  the copy-free run, so the results hold for pool-independent (true) losses, i.e. the K-query setting of P0045 §2.
  They do not apply as stated to estimated covers whose observation schedule depends on the pool (one-free-query or
  single-query learners); those need a copy-last slot coupling (P0029 §2) on top.
- `Pool.P0052.pools_erase` (all-slots version): if `φ a ℓ k c = false` for **all** `a, ℓ, k`, the sampling bits
  agree off `c` with `ωs' c = false`, and the filter bits agree off `c`, then `(pools ωs φ a ℓ).erase c =
  pools ωs' φ' a ℓ` for all `a, ℓ`. Steps: `Fof_erase`, `mstep_erase`, `iter_erase`, `newAt_erase`, `mergeOne_erase`,
  `mergeUpTo_erase`, `erase_update`. The all-slots event has negligible probability over many epochs, so for counting
  use the next version.
- **`Pool.P0052.pools_erase_of_passive`** (slot-restricted version, for P0045 C5): the same conclusion under
  `Pool.P0052.PassiveRun … c ωs φ`. This only asks that, at every merge that happens (`ℓ ≤ lev a`), `c`'s bit be
  `false` at the iterations whose current input (in the run with `c`) contains `c` (`Pool.P0052.PassiveIter`). Bits
  of `c` elsewhere (before its entry, after its eviction, at levels it is not in) are unconstrained. Steps:
  `mstep_erase_of_mem` (an iteration whose input lacks `c` does not read `c`'s bit), `iter_erase_of_passive`,
  `mergeOne_erase_of_passive`, `mergeUpTo_erase_of_passive`, `stage`, `beforeMerge_eq_stage`.
  `Pool.P0052.passiveRun_of_false` shows the all-slots hypothesis implies `PassiveRun`. The probability of
  `PassiveRun` (at most `K·(number of merges c takes part in)` bits must be `false`) is not computed here.
- `Pool.P0052.mem_mstep_of_false`: for one merge iteration with `y c = false`, `c` survives iff `c ∈ Q` and `c` is not
  `Covered` by `Fof (Q.erase c) y'`, the filter set of the copy-free input. A characterization of `c`'s survival over
  the whole run in terms of the copy-free run (which C5 would use) is **not** proved here (left to C5, CLAIMED).
- `Pool.P0052.beforeMerge`: the sub-pools just before the merge of level `ℓ` at the end of epoch `a`.
- `Pool.P0052.GoodRun … NE s0 M0 ρ`: every sample `newAt … a` (`a < NE`) has `≤ s0` copies, and every merge
  (`a < NE`, `ℓ ≤ lev a`) produces at most `max M0 (ρ · |input|)` copies.
- **`Pool.P0052.pools_card_le`**: if `0 ≤ ρ`, `GoodRun`, `M0 ≤ S`, `s0 ≤ S` and `ρ · (2S) ≤ S`, then
  `|pools … a ℓ| ≤ S` for every `a ≤ NE` and every level `ℓ`. Helpers: `Pool.P0052.pools_zero_level` (level 0 is empty
  at epoch boundaries), `Pool.P0052.mergeUpTo_zero_level`, `Pool.P0052.update_card_le`.

Not done here (and why): the probability that a run is good; a bound on the whole pool (only each sub-pool is
bounded by `S`; the sum over levels depends on `lev` and is not stated); the start-of-epoch pool with `newAt` is
bounded only through level 0's bound `s0 ≤ S`. Each merge fails with probability `≤ K·delta` given its
input (P0042 `merge_lemma`), and each sample is small w.h.p. (P0034 Chernoff). The union bound over the whole run
needs the fresh-slot lemma (each merge's filter bits are fresh given everything before), which is P0045's C2. A
deterministic cap and the machine encoding (C7) are also not here.
