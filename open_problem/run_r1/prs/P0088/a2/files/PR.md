type: lemma
title: One-free-query sub-pool process with slot-estimated covers: copy-last non-interference (pathwise), the plain-order (actual) and copy-last runs have the same law (P0070 instantiated), and the process is P0052's process on its own realized estimates
tags: pool, one-free-query, coupling, passive, upper-bound
depends: P0052, P0061, P0068, P0070, P0030, P0042

**Limitations up front.**
- No concentration bound for the estimates, no certificates with estimated covers, no regret bound and no machine
  encoding. This PR is the process and its coupling facts only. It is the first step of the one-free-query
  (estimated-cover) analogue of the K-query pipeline (P0052/P0061/P0063/P0071), which the pool still lacks.
- Copies whose filter bits are all `false` at every merge (the all-slots form of P0052's `pools_erase`). The
  slot-restricted form (P0062-style clock slots) is not done here. **Consequence:** on a finite coin array (P0063,
  P0071) this event has probability (1−q)^{NE·(L+1)·K}, exponentially small in the number of epochs NE, so
  `runO_erase` as stated cannot serve as the opportunity of P0048's counting with a useful π. A slot-restricted
  version (bits false only at the merges whose input contains `c`) is needed for that.
- The bridge `runO_eq_pools` gives only single-run deterministic consequences, about the ESTIMATED cover data. In
  particular P0061's certificate transfer does not apply as stated (see the bullet on `runO_eq_pools`).
- The pathwise theorem needs that the copy-last run never overflows the `S` slots before the horizon (hypothesis
  `hcap`). `card_members_le_of_card` shows that this holds whenever there are at most `S` copies in total. In general
  it is a good-run event, to be charged to its probability later.
- Overflow handling is a design choice of this model: if an epoch's pool has more than `S` members, nothing is observed
  in that epoch (`obs`).
- The law statement fixes the sampling and filter bits and averages over the slot draws only.

## Model (`Pool/P0088/SlotProcess.lean`)

P0052's sub-pool process, with the cover data replaced by **estimates collected through one free observation per
round**:
- copies `ι` (linearly ordered, entry epochs `E`, arm `arm c`), losses `ℓ : ℕ → Fin n → ℝ` per round;
- epochs of `B` rounds, `S` slots, slot draw `y u` at round `u`.

During epoch `a`, the members of the start pool (P0052's sub-pools after epoch `a−1`, with the copies entering at `a`
in level `0`) are laid out in the slots in an order `ord`. At round `u` the occupant `x` of slot `y u` is observed,
and `S · ℓ u (arm x)` is added to `x`'s estimate (`epochEst`). At the end of the epoch, P0052's `mergeUpTo` is applied
with the estimated cumulative losses. All of this is `Pool.P0088.runO ord ωs φ y`. Its state `St` holds the sub-pools
`P` and the estimate history `Ch` (`Ch e x` = estimate of `x` over epochs `< e`).

Two slot orders:
- `Pool.P0088.ordPlain`: entry order, which is what an algorithm can use;
- `Pool.P0088.ordLast c`: entry order with a designated copy `c` moved to the last occupied slot (an analysis
  device; the algorithm does not know which copy is "the copy").

## Proved

- `Pool.P0088.runO_erase` (**copy-last non-interference, pathwise**). Hypotheses:
  - `c`'s filter bits are all `false`;
  - the run with `c` sampled (`ωs`) and the run with `c` unsampled (`ωs'`) agree off `c`, and so do their filter bits;
  - the copy-last run has at most `S` members at every epoch `< A`.

  Conclusion, for every epoch `a ≤ A`, with the same slot draws `y` in both runs:
  - `(runO (ordLast c) ωs φ y a).P j` with `c` erased equals `(runO ordPlain ωs' φ' y a).P j`, for every level `j`;
  - every copy other than `c` has the same estimate history in both runs (`AgreeOffC`).

  The two ingredients are `ordLast_getElem?_eq_some` (in copy-last order every other copy keeps its plain-order slot)
  and `mergeUpTo_erase_C`. The latter is P0052's `mergeUpTo_erase` for two cover data that differ only at `c`, via
  `covered_congr_off` (P0068's `covered_congr`) and `mstep_erase_C`.
- `Pool.P0088.runO_eq_pools` (**bridge to P0052**). For every slot order, `(runO ord ωs φ y a).P` equals P0052's
  `pools E (Cfin …) θ R K lev ωs φ a`, where `Pool.P0088.Cfin` is the realized estimated cover data.
  - Ingredients: estimates of past epochs are never revised (`runO_Ch_stable`), every present copy entered before the
    current epoch (`runO_entry_lt`), and P0068's breakpoint locality (`mergeUpTo_congr_bp`).
  - So the deterministic single-run P0052 lemmas apply with `C := Cfin`. For example, `pools_card_le` applies
    under its GoodRun hypothesis, whose probability with coin-dependent cover data is open, since P0063 assumes a
    fixed `C`. Their conclusions are about the **estimated** cover data. P0061's certificate lemmas do **not** apply
    as stated, for two reasons.
    - `cert_transfer`, through P0052's `pools_erase_of_passive`, needs one cover function shared by the run with the
      copy and the copy-free run. Here the two runs carry different realized `Cfin`, which agree only off `c`
      (`AgreeOffC` from `runO_erase`), and use different slot orders.
    - A certificate with `C := Cfin` bounds the learner against estimated, not true, chain losses.
    Certificates therefore need a P0061 variant for cover data that agree off `c`, plus the concentration step listed
    under "what remains".
- `Pool.P0088.sum_runO_order` (**the law step**). With slot draws uniform on the `S` slots (P0070's weight `wR` with
  `μ ≡ 1/S`, `A·B` rounds), for every `f`:

  `Σ_ω wR ω · f(runO ordPlain ωs φ (ext ω) A) = Σ_ω wR ω · f(runO (ordLast c) ωs φ (ext ω) A)`.

  - The proof is `runO_relabel`: the plain run on draws `ω` is the copy-last run on draws relabeled at each round by
    the slot permutation `tau` matching the two orders of the current start pool. `tau` comes from P0070's
    `exists_perm`, with compatibility proved in `compat_obs` (both orders are duplicate-free lists of the same set,
    and the cap empties both on overflow). The relabeling is adapted (`sig`: it uses only earlier draws, by
    `runO_ylocal`).
  - Then P0070's `sum_relabel` applies.
  - This is the "in law" step P0070's description left for a concrete one-query design.
- `Pool.P0088.mean_round`: averaging one round's increment over a uniform slot gives the occupant's true loss, and
  `0` for a non-occupant. This is the unbiasedness behind the estimates; concentration is not done here.

## Tests (`Pool/P0088/Tests.lean`)

- `ordLast 0 {0,1,2} = [1,2,0]`, `ordPlain {0,1,2} = [0,1,2]`, and `ordLast c Q = ordPlain Q` when `c ∉ Q`.
- Overflow: `obs` returns `[]`.
- **Negative control:** in plain order, removing copy `0` from `{0,1}` changes the occupant of slot `0`. So plain-order
  runs with and without the copy are not slot-by-slot comparable, which is why `runO_erase` is stated for `ordLast`.
- `ordLast_getElem?_eq_some` on an instance.
- **Non-vacuity of `runO_erase`:** its hypotheses hold on a non-degenerate instance. Two copies with entry epochs 0
  and 1, both sampled in the copy run, the copy passive, the other copy with all filter bits `true`, two slots,
  arbitrary losses and draws.
- `mean_round` on an instance, for an occupant and for a non-occupant.

## How it is meant to be used (CLAIMED, not formalized here)

- P0048-style counting of bad opportunities is done in the **actual** run (plain order).
- Certificates for a hypothetical copy are computed in the **copy-last** run, where `runO_erase` transfers them to the
  copy-free run.
- `sum_runO_order` makes the two runs interchangeable for any event or functional of the final state, for example the
  copy's survival.
- What remains for a one-free-query learner:
  - a Freedman/Azuma bound for `Cfin − C` over the slot draws (the increments are conditionally unbiased by
    `mean_round`, with range `S`), turning estimated covers into true covers with a widened margin;
  - the good-run probability with adapted cover data (P0063 assumes fixed `C`);
  - the assembly (P0071 analogue) and a machine (P0078 analogue).
- With P0028 the one-level version would give single-query Õ(n^{1/4}T^{3/4}) for every n ≤ T. The K-query route
  (P0015, B ≥ n) gives that rate only for n ≤ T^{1/5}. A boosted version with P0027 would give the BCC-claimed
  Õ(n^{1/3}T^{2/3}) for every n.
