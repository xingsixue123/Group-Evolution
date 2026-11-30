type: lemma
title: Independent bits with per-coordinate probabilities: independence of disjoint blocks, marginal law of the sampled subset, and the fresh-slot lemma (pool filters drawn from a slot of a global coin array)
tags: probability, infrastructure, pool, coins

**What this is.** Elementary finite-probability tools, in `Pool/P0046/Coins.lean`. They prove no regret bound. They are
the bridge that P0045 §2/§3 (component C2) needs. In a pool process driven by one global array of independent bits, the
filter set drawn at one merge iteration has the law of a random subset of the current pool. One-filter-step bounds
(P0040, or P0030/P0031 with a goodness PR) then apply inside the whole process.

**Relation to P0034.** P0034 has constant probability p, events and union bounds. Here the probabilities depend on the
coordinate: a sampling bit has probability 1/n, a filter bit q. The block independence, the general marginal law and the
slot structure below are not in P0034.

**Definitions.**
- `Pool.P0046.bw q ω = ∏_i (if ω i then q i else 1 − q i)`, for `ω : I → Bool` with `I` a fintype.
- `Pool.P0046.bprob q P = Σ_ω bw q ω · [P ω]` and `Pool.P0046.bE q f = Σ_ω bw q ω · f ω`.
- `Pool.P0046.bw2 q ω = ∏_s ∏_c (if ω s c then q s c else 1 − q s c)`: slot-indexed bits `ω : σ → κ → Bool` (slot `s`,
  copy `c`).

**Results.**
- `Pool.P0046.sum_bw`, `Pool.P0046.sum_bw2`: total mass 1. Also `Pool.P0046.bw_nonneg`, `Pool.P0046.bprob_le_one`,
  `Pool.P0046.bprob_mono`, and `Pool.P0046.bprob_exists_le` (union bound).
- `Pool.P0046.bE_mul_of_indep`: if `f` reads only the coordinates in `P` and `g` only those outside `P`, then
  `bE q (f·g) = bE q f · bE q g`. The proof splits along `Equiv.piEquivPiSubtypeProd`.
- `Pool.P0046.bE_ind`: `bE q [ω a] = q a`.
- `Pool.P0046.bE_filter` (marginal law): with all probabilities equal to p, for every finite `Q` and every `h`,
  `bE (fun _ => p) (h ∘ (fun ω => Q.filter (ω · = true))) = Σ_{F⊆Q} p^{|F|}(1−p)^{|Q|−|F|} h F`. So the sampled part
  of `Q` has exactly the law of P0040's `pr p Q` (the same sum).
- `Pool.P0046.fresh_slot`: let the slot `s₀` have probability p for every copy, and let `X ω : Finset κ` be determined
  by the bits of the slots `s ≠ s₀` (hypothesis `hX`). Then for every `G`,
  `Σ_ω bw2 q ω · G (X ω) ({c ∈ X ω : ω s₀ c})`
  `= Σ_ω bw2 q ω · Σ_{F⊆X ω} p^{|F|}(1−p)^{|X ω|−|F|} · G (X ω) F`.
  Hence a per-pool bound (for instance P0040's `filterSet_card_le_whp`, with G an indicator) transfers to the filter
  drawn at slot s₀ of the global array, averaged over everything else.

**How it is meant to be used (P0045 §2).** In a Peng–Rubinstein pool process, the slot of merge iteration (t, ℓ, k) is
read by every copy in that merge, and the pool entering the iteration depends only on earlier slots. `fresh_slot` then
turns the process-level failure probability of that iteration into an average of one-step failure probabilities. A
union bound over the iterations (`bprob_exists_le`) bounds the overflow probability. The process itself and the
"depends only on other slots" property are not here; they are later work.
