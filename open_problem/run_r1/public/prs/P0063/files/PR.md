type: lemma
title: Probability that P0052's sub-pool process has a good run: union bound over all samples and merge iterations of one global coin array, via P0046's fresh-slot lemma (every sub-pool ≤ S except with probability ≤ NE·δs + NE·(Lt+1)·K·delta)
tags: pool, merge, probability, upper-bound, infrastructure
depends: P0030, P0034, P0042, P0046, P0052

**Limitations first.** The failure bound is explicit (`NE·δs + NE·(Lt+1)·K·delta`). It is small ("whp") only under P0042's parameter regime, which is hand arithmetic and not formalized. This PR has no algorithm, no machine and no regret bound. It covers only the chain-cover line
(P0030/P0042/P0052). The cover data `C` is fixed in advance: true losses, or any loss data that does not depend on the
coins (K-query setting). The failure term `delta` is P0042's bound and contains `Fintype.card ι`, the number of all
copies, raised to powers up to `R`. To make it small, P0042's internal parameter `kk` must satisfy `p·kk ≳ R·ln|ι|`.
With `|ι| ≤ nT` and `R ≈ log T` this keeps `kk`, and hence `M0 ≥ 4R·kk`, polylogarithmic. That recipe is hand
arithmetic and is not formalized here.

**What it does.** It closes the probabilistic half of P0045's component C3 for P0052's process. P0052 proved that a
`GoodRun` keeps every sub-pool `≤ S` (`Pool.P0052.pools_card_le`). It left open the probability that a run is good,
because that needs every merge iteration's filter to be fresh given the past (P0045's C2, now P0046).

**Coin model (`Pool/P0063/GoodRunProb.lean`).** All coins of a run form one array `ω : Slot NE Lt K → ι → Bool` with
P0046's product weight `Pool.P0046.bw2`. `Pool.P0063.Slot NE Lt K = Fin NE ⊕ (Fin NE × Fin (Lt+1) × Fin K)` has two
kinds of slot.
- The sampling slot `inl a`: copy `c` with `E c = a` is sampled iff `ω (inl a) c`. Its probability is `ps`.
- The filter slot `inr (a, ℓ, k)`: iteration `k` of the merge into level `ℓ + 1` at the end of epoch `a`. Its
  probability is `p` (`Pool.P0063.qOf`).

`Pool.P0063.ωsOf` and `Pool.P0063.φOf` read P0052's sampling coins `ωs` and filter coins `φ` off the array. Coins
outside the array are `false`.

**Results.**
- Locality (deterministic):
  - `Pool.P0063.mergeUpTo_congr`, `Pool.P0063.pools_congr`, `Pool.P0063.beforeMerge_congr`: the pools after epoch `a`
    read only the filter coins of epochs `< a`. The pools before the merge of level `ℓ` at epoch `a` read in addition
    only the merges of levels `< ℓ`.
  - `Pool.P0063.iterIn_local`: the input of merge iteration `(a, ℓ, k)` (`Pool.P0063.iterIn`, built from the merge input
    `Pool.P0063.mergeIn`) does not read the bits of slot `(a, ℓ, k)`.
- Entry epochs: `Pool.P0063.mem_mergeUpTo` (merge outputs come from their inputs), `Pool.P0063.E_lt_of_mem_pools`
  (copies in the pools after epoch `a` entered before `a`), and `Pool.P0063.E_le_of_mem_beforeMerge`.
- `Pool.P0063.exists_bad_of_anyBad`: P0042's recursive `anyBad` yields an explicit bad iteration `k` with its own input.
- `Pool.P0063.prob_eq_subsetSum`: P0034's `prob` of an event of `Fof Q y` equals the explicit subset sum. This is via
  P0046's `bE_filter`, and it is the form P0046's `fresh_slot_le` needs.
- One iteration, `Pool.P0063.iter_slot_le`: the event `Pool.P0063.Abad` that merge iteration `(a, ℓ, k)` fails to
  shrink its input has probability `≤ Pool.P0042.delta (card ι) p R kk M0`. The input is random, but its entry epochs
  are `≤ a + 1`. The proof combines P0046's `fresh_slot_le` with P0042's `prob_bad_le`.
- One sample, `Pool.P0063.sample_slot_le`: "epoch `a` samples more than `s0` copies" has probability `≤ δs`, for any
  `δs` that bounds the subset sum. `Pool.P0063.sample_tail_le` supplies such a `δs` by Chernoff (P0034's
  `prob_card_ge` with `κ = 1`): `exp(ps·|X|·(e−1) − (s0+1))`.
- `Pool.P0063.goodRun_of_noBad` (deterministic): if no slot is bad (`Pool.P0063.slotBad`), the run is a P0052
  `GoodRun` with `ρ = (1 − 1/(4R))^K`. This uses P0042's `card_iter_le`.
- **`Pool.P0063.prob_not_goodRun`**: the run is not good with probability at most
  `NE·δs + NE·(Lt+1)·K·delta`. The hypotheses are P0042's parameter conditions, monotone entry epochs, interval losses
  in `[0, Tmax]`, and `lev a ≤ Lt` for `a < NE`.
  - The interval-loss hypothesis `hC` is required for **every** copy `i : ι` (all intervals with `b ≤ NE`), not only
    for copies that can be in a pool. P0042's revised `merge_lemma` needs it only on `Q`. For per-epoch losses in
    `[0,1]` it holds automatically with `Tmax = NE`. An application with loss data defined only on sampled copies must
    first extend `C` to all of `ι`, for example by zero losses.
  - The union bound charges `delta` to **all** `NE·(Lt+1)·K` filter slots, including levels `ℓ > lev a` where no
    merge happens. So the factor `(Lt+1)` is slack: the tight count is `K·Σ_{a<NE}(lev a + 1)` merge iterations, and
    for the dyadic schedule this is smaller by about a log factor. The bound is valid as stated, but the factor is not
    necessary.
- **`Pool.P0063.prob_pools_large_le`**: with `M0 ≤ S`, `s0 ≤ S` and `ρ·2S ≤ S`, the probability that some sub-pool at
  some epoch `≤ NE` has more than `S` copies obeys the same bound. This is via `Pool.P0052.pools_card_le`.

**Non-vacuity.** The hypotheses of `prob_not_goodRun` are satisfiable, e.g. `R = 1`, `M0 = 16`, `kk = 4`, `p = 0`,
`θ = Tmax`. The bound is then large but the statement is not vacuous. The informative regime is the polylog recipe
above, which is stated, not formalized.

**What is still missing for a K-query learner (P0045).**
- (i) A machine whose state encodes these pools (C7). P0051 now gives the generic coin-machine bridge, and its coins
  must be identified with this array.
- (ii) Regret on the good event: per-epoch Hedge on the pool, plus the walk (P0049/P0056/P0057) with eviction data from
  P0052's process.
- (iii) Bad-epoch counting (P0048) with passive copies (P0052's `pools_erase`).
