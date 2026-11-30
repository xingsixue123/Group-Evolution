type: lemma
title: Expected regret of the one-level K-query pool baseline on P0063's coin array (P0045 C5+C6 assembled): E[regret] ≤ (θ+Rh)·NE + Bep·(L+2)(S+1)/(ps(1−q)^{K(2L+NE/2^L+1)}) + Bep·NE·P(some sub-pool > S), for any learner within Rh of the start pool per epoch (machine encoding, Hedge instantiation and parameters NOT done)
tags: upper-bound, pool, counting, certificate
depends: P0048, P0049, P0052, P0061, P0062, P0063

**Limitations first.**
- **K-query only**, with P0052's chain-cover process on true cumulative epoch losses.
- **Not a machine theorem.** The learner is an abstract per-run, per-epoch loss `A ω u` with two hypotheses:
  - within `Rh` of every copy in the start pool of epoch `u`;
  - within `Bep` of the comparator.

  The machine encoding (C7), the Hedge instantiation (P0061 `hedgeLoss_le` gives `Rh`) and the parameter arithmetic
  that makes the failure term small are **not** done here.
- The regret is in **epoch units**: `Σ_{u<NE} (A ω u − g u)` against one fixed comparator `istar`, whose epoch loss
  is `g u`.
- **Not yet the baseline's regret bound.** The bounded quantity is the coin-law average of `Σ_u (A ω u − g u)`, with
  `A` an abstract learner. It becomes a regret bound for a `QMachine` only after the machine encoding, the Hedge
  instantiation of `hA` with a concrete `Rh`, and the parameter choice. None of these is done here.
- **The margin θ is charged per epoch** (`θ·NE`), because P0061 `sum_le_oneLevel` bounds the number of walk intervals
  by the number of epochs. The first term is the intended `≈ NE·Rh` only if θ = O(1), as with exact (K-query)
  losses. With a length-dependent or estimate-based margin (bandit probes), this term would be too large to be
  useful.

**What it closes.** This assembles P0045's C5 and C6 for the one-level baseline:
- certificates for good opportunities: P0061, plus `cert_actual` here for copies that are actually sampled;
- the bad-opportunity count: P0048, with the clock-slot opportunity of P0062;
- the walk: P0049 via P0061 `sum_le_oneLevel`.

The good-run probability is P0063's. So, given the machine, the K-query baseline's regret is reduced to the
parameter recipe.

**`Pool/P0071/Coins.lean`**
- `Pool.P0071.cover_of_drop'` and `Pool.P0071.cert_actual`: certificates in the actual run, with no passivity
  needed. An evicted copy is never in the filter of the iteration that evicts it, so it is covered by that filter
  (`cover_of_evicted'`). P0061 needed `PassiveRun` because it transfers to the copy-free run.
- `Pool.P0071.exists_first_drop`: if a copy present at epoch `a` is absent after epoch `a + d`, it was dropped at some
  epoch `a' ∈ [a, a+d]`.
- Coin model.
  - Copies: `Copy n NE = Fin (NE·n)`, `cp a i = a·n + i`, `ent c = c/n`, with `ent_cp`, `cp_injective_left`,
    `ent_mono` and `ent_lt`.
  - Coins: `J = Slot NE L K × Copy`, P0063's array uncurried. `ωsOf` and `φOf` are P0063's readings.
- The opportunity of copy `c`, `Pool.P0071.Sopp c` / `Pool.P0071.vopp`:
  - its sampling slot `(inl (ent c), c)` is set to `true`;
  - its filter slots `(inr (a', ℓ, k), c)` with `(a', ℓ)` in P0062's `slots L (ent c) NE` are set to `false`.
- Under P0048's `force`:
  - `ωsOf_force_self`: the forced run samples `c`;
  - `agreeOff_ωs` and `agreeOff_φ`: forcing changes no other copy's coins;
  - `passive_force`: `c` is P0052-`PassiveRun` in the forced run, via P0062's `passiveRun_of_slots_lt`. P0063's
    `φOf` is false at and after epoch `NE`, so the tail condition holds deterministically.

**`Pool/P0071/Regret.lean`**
- `Pool.P0071.piS_ge`: the opportunity's probability is `≥ ps·(1−q)^{K(2L+NE/2^L+1)}`. Exactly one sampling slot is
  forced, and at most `K·|slots| ≤ K(2L+NE/2^L+1)` filter slots (P0062 `card_slots_le`).
- `Pool.P0071.wtv_uncurry`: P0048's weight of the uncurried array is P0046's `bw2` of the curried one.
- `Pool.P0071.evW`: the walk's eviction data for the copies of `istar`.
  - If the copy entering at `a` is sampled in `ω`, follow it in `ω`. If it is dropped at `a'`, the data is
    `some (a'+1)`; otherwise `some NE`.
  - If it is not sampled, follow the forced run. If the copy is dropped there at `a'`, the data is `some (a'+1)`;
    otherwise `none`, a bad epoch.
  - `Pool.P0071.hyp_evW`: the data satisfies P0049's `Hyp` (one level, unit epochs).
- `Pool.P0071.nb_le`: on a run with every sub-pool `≤ S`, each bad epoch `a` has `Surv a (force ω)`. Here `Surv`
  means the forced copy is in the pools after `NE` epochs and the forced run's sub-pools are `≤ S+1`; this uses P0052
  `pools_erase_of_passive`.
- **`Pool.P0071.run_bound`**: on a run with every sub-pool `≤ S` at epochs `≤ NE`,
  `Σ_{u<NE} (A ω u − g u) ≤ (θ+Rh)·NE + Bep·#{a : Surv a (force ω)}`. Good intervals are bounded by `cert_actual`
  or P0061 `cert_transfer`, or by presence to the end; bad epochs by `Bep`.
- `Pool.P0071.lvl_le` (levels `≤ L+1` under `levPR L`) and `Pool.P0071.cap_surv`: in every run at most `(L+2)(S+1)`
  opportunities satisfy `Surv`. This is P0048's cap.
- **`Pool.P0071.expected_bound`** (main). Assume `0 < ps ≤ 1` and `0 ≤ q < 1`, and that the hypotheses hold for every
  run. Then
  `Σ_ω wtv(pJ ps q) ω · Σ_{u<NE}(A ω u − g u) ≤ (θ+Rh)·NE + Bep·(L+2)(S+1)/(ps(1−q)^{K(2L+NE/2^L+1)}) + Bep·NE·P(¬good)`.
  On bad runs the pointwise bound is `Bep·NE`. Elsewhere it is `run_bound`, with P0048 `forced_count_card`.
- `Pool.P0071.notGood_eq`: the `P(¬good)` term equals the expression bounded by P0063's `prob_pools_large_le`, i.e.
  the sum over the curried array with weight `bw2 (qOf K ps q)`.

**Tests (`Pool/P0071/Tests.lean`).** Satisfiability only. Every hypothesis of `expected_bound` is discharged on two
concrete instances (`NE = 2`, `L = K = 1`, `ps = 1/2`, `q = 1/4`):
- a degenerate one (`n = 1`, all losses 0, zero learner);
- one with `n = 2` and copy-dependent losses (arm 0 loses 0 per epoch, arm 1 loses 1).

Neither shows that the bound is informative: no test evaluates the pool dynamics or shows that the right-hand side is
below the trivial `NE·Bep`. Informally (not proved), the bound is informative when `θ + Rh ≪ Bep`, the failure term
is small, and `(L+2)(S+1)/(ps(1−q)^{K(2L+NE/2^L+1)}) ≪ NE`. For example, with `ps = 1/n`, `q·K(2L+2) ≤ 1/2`
(so `(1−q)^{…} ≥ 1/2`) and `NE ≤ 2^L`, this means `2n(L+2)(S+1) ≪ NE`.

**What remains for a verified K-query (and, via P0015, single-query) baseline.**
1. A `Pool.P0064.QCoinAlg` (merged) whose state encodes the clock, the sub-pools and the pool copies' interval
   losses, and which plays Hedge over the start pool. Its update coins per epoch must be identified with the array.
   Its memory must be polylog.
2. `A ω u :=` that machine's epoch loss, with `Rh` from P0061 `hedgeLoss_le` and `Bep =` epoch length.
3. The parameter recipe: P0042's `delta` small (P0063 says this is hand arithmetic, not formalized), `θ` vs
   `Tmax`, and `S`, `M0`, `kk`, `q`. With `ps = 1/n`, `q·K(2L+2) ≤ 1/2` and `NE ≤ 2^L`, the bound reads
   `Õ(T'/√B + n·B·polylog)`, i.e. `Õ(n^{1/3}T'^{2/3})` (CLAIMED).
