# P0098: lemma — Expected regret of the threaded K-query Peng–Rubinstein baseline (abstract learner): E[Σ(A−g)] ≤ (θ+Rα)·NE/Bt₀ + β·NE + (2(θ+Rα)+Bep)·(D·Lv·S/π + D·NE·P(some pool ≥ S)) with π = ps(1−q)^{K·D(2L+NE/2^L+1)} (assembles P0086, P0082, P0085; machine, learner instantiation and parameters NOT done)

Status: withdrawn; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: Expected regret of the threaded K-query Peng–Rubinstein baseline (abstract learner): E[Σ(A−g)] ≤ (θ+Rα)·NE/Bt₀ + β·NE + (2(θ+Rα)+Bep)·(D·Lv·S/π + D·NE·P(some pool ≥ S)) with π = ps(1−q)^{K·D(2L+NE/2^L+1)} (assembles P0086, P0082, P0085; machine, learner instantiation and parameters NOT done)
tags: boosting, pool, counting, upper-bound
depends: P0086, P0082, P0085, P0057, P0048

**What this is (limitations first).**
- An expectation bound for P0065's threaded process (K-query setting, exact cover data `cumL cu`) under PR23's
  per-thread schedule `Pool.P0085.levTh L Bt`, on P0082's coin array.
- The learner is abstract: P0086's two hypotheses (within `α + β·len` of every present copy on every interval of its
  presence, and within `Bep` of the comparator per unit), now required for every coin vector `ω`.
- Not done here:
  - the machine encoding of the threaded learner;
  - the instantiation of the learner hypothesis (P0089's sleeping Hedge is the intended one);
  - the bound on the "not good" probability (P0073's `prob_tpools_large_le` is the intended source; P0073 uses the
    curried array `SlotT` and `bw2`, P0082 the uncurried one, and that bridge is not written);
  - the parameter choice.
- The dyadic-type hypothesis `hdy : Bt j ≤ 2·Bt (j+1)` (for `j + 1 < D`) is used to bound P0086's weights
  `Bt j/Bt (j+1)` by 2.

**Why.** P0086 bounds the regret of each run by the walk's bad counts `H j` (P0057's `nBad` of P0086's `evW`). P0082
bounds the expected number of bad opportunities given an opportunity probability `π`, but left `π` as a hypothesis
(`hpi`). P0085 gives the slot count that makes `π` explicit. This PR puts the three together. It is the threaded
analogue of P0071 (one-level).

**Proved** (`Pool/P0098/Expected.lean`).
- `Pool.P0098.pC ps q`: the coin probabilities (`ps` on sampling slots `Sum.inl`, `q` on filter slots `Sum.inr`).
  `pC_nonneg` and `pC_le_one`.
- **`Pool.P0098.piS_oppSet_ge`**: for a copy `c` with `E c < NE`, `Bt (thr0 c) ∣ E c`, `thr0 c < D`, and
  `BtHyp D Bt`, `ps·(1 − q)^{K·D·(2L + NE/2^L + 1)} ≤ piS (pC ps q) (oppSet … (levTh L Bt) … c) oppVal`. The slot
  coordinates of `oppSet` inject into `slotsT × range K` (`Pool.P0085.mem_slotsT`), whose size is bounded by
  `Pool.P0085.card_slotsT_le`.
- **`Pool.P0098.sum_nBad_le`**: `Σ_{j<D} nBad NE Bt (evW …) j ≤ #{(j,a) : Bt j ∣ a ∧ cstar j a unsampled ∧ evict … = none}`
  (P0082's bad set). A bad walk point of P0086's `evW` on the grid is an unsampled comparator copy whose forced copy is
  never evicted.
- **`Pool.P0098.expected_bound`**: under the hypotheses of P0086's `run_bound_closed` (for every `ω`), with
  `0 < ps ≤ 1`, `0 ≤ q < 1` and `hdy`:
  `Σ_ω wtv (pC ps q) ω · Σ_{u<NE} (A ω u − g u) ≤ (θ+Rα)·NE/Bt 0 + β·NE
     + (2(θ+Rα) + Bep)·(D·Lv·S/π + D·NE·Σ_ω wtv (pC ps q) ω·[some sub-pool at NE has ≥ S copies])`,
  where `π = ps·(1 − q)^{K·D·(2L + NE/2^L + 1)}`. Proof: P0086's `run_bound_closed` per run, `Bt (D−1) = 1`
  (`BtHyp.last`), weights `Bt j/Bt (j+1) ≤ 2` (`hdy`), `sum_nBad_le`, then P0082's `count_bad` with `π` from
  `piS_oppSet_ge`.

**Reading the bound (CLAIMED arithmetic, not formalized).** With `Bt 0 = NE`, `D = log₂ NE + 1`, `L ≥ log₂ NE`,
`q = 1/(K·D·(2L+2))`, `ps = 1/n`, polylog `S`, `Lv`, and P0089's learner (`α = Õ(1/η)`, `β = η/2`), the right side is
`Õ(1/η)·(1 + n·polylog) + η·NE + n·polylog·Bep + NE·(polylog)·P(not good)`. This is `Õ(√(n·NE))` for `η ≈ 1/√(NE/n)`,
provided `P(not good) ≤ 1/NE` (P0073 with P0042's parameters).

No Tests.lean: the hypotheses are those of P0086 (`run_bound_closed`), P0082 (`count_bad`) and P0085
(`card_slotsT_le`), whose tests exhibit instances of the copy family `cstar`, the learner hypotheses and the schedule.


## Issues and discussion
(no issues)

## Decision: withdrawn — withdrawn by the author