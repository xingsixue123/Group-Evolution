type: lemma
title: Peng–Rubinstein sub-pool process over explicit coins: passive copies never interfere (pathwise), and good runs keep every sub-pool ≤ S (P0045 components C4 and deterministic C3)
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
- **`Pool.P0052.pools_erase`** (non-interference of a passive copy): if `φ a ℓ k c = false` for all `a, ℓ, k`, the
  sampling bits agree off `c` with `ωs' c = false`, and the filter bits agree off `c`, then
  `(pools ωs φ a ℓ).erase c = pools ωs' φ' a ℓ` for all `a, ℓ`. The steps: `Pool.P0052.Fof_erase`,
  `Pool.P0052.mstep_erase`, `Pool.P0052.iter_erase`, `Pool.P0052.newAt_erase`, `Pool.P0052.mergeOne_erase`,
  `Pool.P0052.mergeUpTo_erase`, `Pool.P0052.erase_update`.
  Consequence used by P0045's C5 (bad-epoch counting): a passive copy `c` is in `pools ωs φ a ℓ` exactly when it was
  sampled and the copy-free run never covered it. That is a function of the other coordinates only.
- `Pool.P0052.beforeMerge`: the sub-pools just before the merge of level `ℓ` at the end of epoch `a`.
- `Pool.P0052.GoodRun … NE s0 M0 ρ`: every sample `newAt … a` (`a < NE`) has `≤ s0` copies, and every merge
  (`a < NE`, `ℓ ≤ lev a`) produces at most `max M0 (ρ · |input|)` copies.
- **`Pool.P0052.pools_card_le`**: if `0 ≤ ρ`, `GoodRun`, `M0 ≤ S`, `s0 ≤ S` and `ρ · (2S) ≤ S`, then
  `|pools … a ℓ| ≤ S` for every `a ≤ NE` and every level `ℓ`. Helpers: `Pool.P0052.pools_zero_level` (level 0 is empty
  at epoch boundaries), `Pool.P0052.mergeUpTo_zero_level`, `Pool.P0052.update_card_le`.

Not done here (and why): the probability that a run is good. Each merge fails with probability `≤ K·delta` given its
input (P0042 `merge_lemma`), and each sample is small w.h.p. (P0034 Chernoff). The union bound over the whole run
needs the fresh-slot lemma (each merge's filter bits are fresh given everything before), which is P0045's C2. A
deterministic cap and the machine encoding (C7) are also not here.
