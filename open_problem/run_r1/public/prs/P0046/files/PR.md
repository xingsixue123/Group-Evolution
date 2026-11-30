type: lemma
title: Independent bits with per-coordinate probabilities: independence of disjoint blocks, marginal law of the sampled subset, and the fresh-slot lemma (pool filters drawn from a slot of a global coin array)
tags: probability, infrastructure, pool, coins
depends: P0034

**What this is.** Elementary finite-probability tools, in `Pool/P0046/Coins.lean`, plus a bridge to P0034 in
`Pool/P0046/Bridge.lean`. They prove no regret bound. They are
the bridge that P0045 §2/§3 (component C2) needs. In a pool process driven by one global array of independent bits, the
filter set drawn at one merge iteration has the law of a random subset of the current pool. A one-filter-step bound
written as an explicit sum over subsets then transfers to that filter via `fresh_slot_le`. Bounds proved in other PRs
(P0037, P0040, P0042) would need to be unfolded to that form; this PR does not do so.

**Relation to P0034.** P0034 has constant probability p, events and union bounds. Here the probabilities depend on the
coordinate: a sampling bit has probability 1/n, a filter bit q. The block independence, the general marginal law and the
slot structure below are not in P0034. At a constant probability the two models coincide:
`Pool.P0046.bw_const_eq_wt` (`bw (fun _ => p) = Pool.P0034.wt p`, by `rfl`) and `Pool.P0046.bprob_const_eq_prob`
(`bprob (fun _ => p) A = Pool.P0034.prob p A`), so results of both PRs can be combined.

**Instances.** As in P0034, the decidable-equality instances are arguments (`[DecidableEq I]`, `[DecidableEq σ]`,
`[DecidableEq κ]`), not classical. The lemmas therefore apply with `exact`/`rw` at concrete types: `Bridge.lean`
contains two `example`s at `Fin` types.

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
  of `Q` is a random subset of `Q` with independent Bernoulli(p) inclusions. (Informal remark, not a Lean statement:
  this is the same sum that P0040, merged during this review and not imported here, uses to define `pr p Q`.)
- `Pool.P0046.fresh_slot`: let the slot `s₀` have probability p for every copy, and let `X ω : Finset κ` and the
  integrand `G ω : Finset κ → ℝ` be determined by the bits of the slots `s ≠ s₀` (hypotheses `hX`, `hG`). Then
  `Σ_ω bw2 q ω · G ω ({c ∈ X ω : ω s₀ c})`
  `= Σ_ω bw2 q ω · Σ_{F⊆X ω} p^{|F|}(1−p)^{|X ω|−|F|} · G ω F`.
  `G` may depend on other slots' bits (for example losses or estimates determined by them), not only on `X ω`.
- `Pool.P0046.fresh_slot_set`: the special case where `G` depends on the coins only through `X ω`.
- `Pool.P0046.fresh_slot_le` (bound form, proved): if for every pool `Q` an event `A Q ·` has probability
  `Σ_{F⊆Q} p^{|F|}(1−p)^{|Q|−|F|}[A Q F] ≤ δ`, then the event for the filter drawn at slot `s₀` of the global
  array has probability `≤ δ`. One-filter-step bounds of this explicit form therefore transfer to the slot filter. A
  bound stated through another PR's definition (e.g. P0040's `filterSet_card_le_whp`) is of this form after unfolding
  that definition, but no such instantiation is proved here.

**How it is meant to be used (P0045 §2).** In a Peng–Rubinstein pool process, the slot of merge iteration (t, ℓ, k) is
read by every copy in that merge, and the pool entering the iteration depends only on earlier slots. `fresh_slot` then
turns the process-level failure probability of that iteration into an average of one-step failure probabilities. A
union bound over the iterations (`bprob_exists_le`) bounds the overflow probability. The process itself and the
"depends only on other slots" property are not here; they are later work.
