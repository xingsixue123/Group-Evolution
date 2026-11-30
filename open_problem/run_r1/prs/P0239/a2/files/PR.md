type: lemma
title: Lifetime cap for P0194's probing term: each copy's end term rate_end·(margin + widths + Bmin) can be replaced by rate_end·min(margin + widths + Bmin, window length) (P0209/P0223/P0228 re-derived with the cap: probe_totalD_le_cap, probe_credit_pathD_cap, slot_expect_cap with restDcap ≤ restD), and copies ending at rate ≤ xf cost ≤ xf·T·Σ_j sl_j in total on fitting paths; motivation (CLAIMED, per-copy core checked): P0228's restD charges every copy that is active at its last round (in particular every sampled copy that stays in its entry thread) at least ≈ 2L whatever its rate, and P0194's 1-round finest thread has ≈ T sampled copies (count not formalized)
tags: probing, rates, threads, upper-bound
depends: P0209, P0223, P0228, P0154, P0196

**Limitations up front.**
- Pathwise plus P0228's expectation step; no new probability. The good events, `AlgOK`, overflow and the remaining
  terms of `restDcap` (credit slack, copies ending above the threshold) are bounded as in P0223/P0228, not further.
- The diagnosis below (why P0228's `restD` is too large for P0194's thread structure) is a **CLAIMED** counting
  argument. Only its per-copy core is checked in Lean (`Pool.P0239.Tests.rate_times_width_ge`): for a rate
  `0 < x ≤ 1`, rate × (range part of a width with range `1/x`) is `≥ 2L`. The count "about `T` sampled copies in the
  1-round thread" (n copies per round, sampling probability `ps = 1/n`) is not formalized.
- The cap removes the problem only together with a **parameter choice**, which is not made here. For the
  sum over copies ending at small rates to be `Õ(√(nT))`, the threshold `xf` in `capped_end_le` must be `≲ √(n/T)`.
  For the widths of the copies above the threshold, and P0226's walk widths `2L/xmin`, to be `Õ(B_min)`, every
  rate must be `≥ 1/B_min`. A floor `x_j = max(1/B_min, min(x_max, n·Bt_j/T))` gives both, with
  `xf = 1/B_min = √(n/T)`. This is CLAIMED bookkeeping for C11, not proved.

**The problem (CLAIMED, per-copy core checked).** P0194 runs threads in rounds, and P0065's `BtHyp` forces the finest
epoch `Bt (D−1) = 1` round. Copies of all `n` arms enter that thread every round, each sampled with `ps = 1/n`, so
about `T` sampled copies are active before `T`. P0228's `restD` (P0223's `probe_credit_pathD`) charges each copy `x`
that enters before `T` the end term `rateD(b x − 1)·(MOfW + Bmin)`. A copy that is never active (sampling bit false,
`bOf x = E x`) has end rate `0` and is charged `0`; the `≥ 2L` charge concerns copies active at their last round, in
particular sampled ones. `MOfW` contains P0219's slot width
`widV(Σ rS, rmax1 (rS x), L)`. Its range part is `2·rmax1·L` with `rmax1 ≥ 1/x_entry`. For a copy that is active at its last round and never leaves
its entry thread, rate × range part is `≥ 2L` (`rate_times_width_ge`; the inequality `MOfW ≥` that range part and the
copy count are CLAIMED, not formalized). So `E[restD] ≳ 2L·T`, linear in `T`, for ANY
choice of rates. A copy's true cost is `rate × (gap)`, and the gap since entry is at most the window length (every
per-round gap is `≤ 1`). A junk copy of a fine thread lives about one epoch, so its true cost is tiny. The cap
recovers this.

**Proved (`Pool/P0239/ProbeCap.lean`).**
- `Pool.P0239.member_rate_le_cap`: P0209's `member_rate_le` with end factor `min (M + Bmin) (b − a)`. The end factor
  of P0154's Abel bound is `isum g a b`. P0196's checks bound it by `M + Bmin`, and `g ≤ 1` bounds it by `b − a`.
- `Pool.P0239.probe_totalD_le_cap`: P0209's `probe_totalD_le` with end terms `rate_end·min (M x + Bmin) (b x − E x)`
  (same hypotheses).
- `Pool.P0239.probe_pathD_cap`, **`Pool.P0239.probe_credit_pathD_cap`**: P0223's `probe_pathD` and
  `probe_credit_pathD` with the capped end term. Same hypotheses; P0223's window, monotonicity and check discharges
  and its `credit_D` are reused.
- `Pool.P0239.restDcap`: P0228's `restD` with the capped end term. `Pool.P0239.restDcap_le_restD`: never larger.
- **`Pool.P0239.slot_expect_cap`**: P0228's `slot_expect` with `restDcap` in place of `restD`. Same hypotheses and
  same failure terms, via P0228's `slot_expect_of`.
- **`Pool.P0239.sum_window_le`**: on paths where every thread fits before `T`, the active windows `[E x, bOf x)` of the
  copies entering before `T` have total length `≤ T·Σ_j sl_j`. A window counts the rounds where the copy is active
  (P0223's `win_facts`), and each round has `≤ Σ_j sl_j` active copies (P0223's `card_active_le`).
- **`Pool.P0239.capped_end_le`**: for any threshold `xf ≥ 0`, the capped end terms are at most
  `Σ_{x : rate_end > xf} rate_end·(MOfW + Bmin) + xf·T·Σ_j sl_j`. Only copies whose final rate EXCEEDS the
  threshold pay margins and widths.

**Tests (`Pool/P0239/Tests.lean`).**
- `rate_times_width_ge`: the per-copy charge `x·widV(V, max 1 (1/x), L) ≥ 2L` for `0 < x ≤ 1`. This is why P0228's
  `restD` cannot be small when there are many copies.
- `cap_example` / `cap_example_values`: on a 1-round window with checks every 4 rounds, the capped bound is `1`
  (tight). P0209's uncapped end term is `4`.
- An `example` instantiating `slot_expect_cap` on P0228's test instance `parΛ` with every parameter hypothesis
  discharged. This is joint satisfiability only, as in P0228's first example.
- **The counting half on `parΛ`** (added in revision 1): `fits_parΛ` (every run fits at every round: one copy, one
  slot per thread); `active0_parΛ` and `window_pos` (the copy is active at round `0`, so its window `[E 0, bOf 0)` is
  nonempty for every `T ≥ 1`); `sum_window_instance` (`sum_window_le` with the fit hypothesis discharged on every run);
  `capped_end_instance` (`capped_end_le` with threshold `xf = 1`, fit hypothesis discharged on every run). These
  document joint satisfiability of the fit hypothesis with a nonempty window; the instance has a single copy, so the
  sums are not large.
