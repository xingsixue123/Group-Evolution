type: lemma
title: Actual-run slot tails for P0194's per-thread round process on [0,T), on P0203's good event and without thread overflow: for every copy active on [s,s') ⊆ [0,T), |Σ incrOf(pool data) − Σ ℓ| < widV(Σ_{[s,s')} 1/x_{curT}, max(1, max 1/x_{curT}), L); the lower tail in the shape of P0186's ActHyp.hlo but only for s' ≤ T (horizon-T, good-event form; not the ActHyp field), with a rate-floor length-only width or P0193's per-piece √-shape via P0171; the upper tail is for actual-run data of active copies only, NOT P0186's hup (recD / forced runs open); plus PresAct ⇔ active on P0194's pool
tags: concentration, certificate, threads, upper-bound
depends: P0203, P0186, P0193, P0171, P0194, P0191, P0158, P0156, P0065, P0105

**Why.** P0186 (merged) proves Design Z's per-run regret bound given per-run hypotheses (`Pool.P0186.ActHyp`), none
discharged. Its slot lower tail `hlo` asks, for every member actively present on `[s, s')` (all `s ≤ s'`, no horizon),
`Σ ℓ ≤ Σ incrOf(data) + W(s' − s)`. Its certificates also use an upper tail `hup` on the RECORD data `recD`: the actual
data for sampled copies, the forced run's data for unsampled ones.
P0203 (merged, mine) proves the interval-uniform slot concentration of P0194's process (P0176's `dzRun` with `B = 1`,
coin-dependent retirement rule) on P0194's round coins. `Pool.P0203.goodV_run` gives the pathwise form. This PR turns
that into tails on `[0, T)` for the actual run of P0194's process: the lower tail in the shape of `hlo` (not the field
itself, which has no horizon), and an actual-run upper tail (not `hup`). The widths come in two forms:
- a length-only width, which is what P0186 states;
- the copy- and interval-dependent width that P0150's thread-dependent rates need, in the per-piece shape of P0193's
  `pieceW_le_sqrt`.

**Proved (kernel-checked), `Pool/P0208/Tails.lean`.** `dat` (abbrev) is P0194's pool data (P0156's `gChat` of its
`dzRun`).
- `Pool.P0208.sp_ok`, `Pool.P0208.mem_members_iff`, `Pool.P0208.E_le_of_active`, and **`Pool.P0208.presAct_iff`**:
  P0186's `PresAct` on P0194's pool is "active (P0194's `active`) at every round of `[s, s')`". This is P0198's bridge
  for P0181, here for P0194.
- `Pool.P0208.gated_eq`: on rounds where the copy is active and all threads fit, P0203's gated sum is
  `Σ incrOf − Σ ℓ`.
- **`Pool.P0208.tails_of_good`**: if P0203's `GoodV` holds for copy `f` on the length-`T` prefix of `ω`, and
  `Fits` holds at every round `< T`, then for every `[s, s') ⊆ [0, T)` on which `f` is active, both
  `Σ ℓ ≤ Σ incrOf(dat) + widV(Σ rS f, rmax1 (rS f) s s', L)` and the reverse inequality (upper tail) hold.
- **`Pool.P0208.hlo_of_good`**: the lower tail with `ActHyp.hlo`'s hypothesis `PresAct`, but only for `s' ≤ T`, on
  the good event for all copies and with `Fits` before `T` (the horizon-`T`, good-event form; not the field).
- `Pool.P0208.rS_le`, **`Pool.P0208.widV_le_len`**: with every rate `≥ xmin ∈ (0, 1]`, the width is at most
  `2√(L·(s' − s)/xmin) + 2L/xmin`, which is monotone in the length.
- **`Pool.P0208.hlo_len`**: the same horizon-`T`, good-event form with that length-only `W` (on `[0, T)` only).
- **`Pool.P0208.widV_le_sqrt_occ`**: under P0171's occupancy hypotheses on the thread rates (`1/x_0 ≤ M`,
  `1/x_i ≤ max(M, T/(n·Bt_i))`, `Bt_{i−1} ≤ ρ·Bt_i`), for a copy entered by `s`, the width is at most
  `2ρ₀L + 2√(L·((s' − s)·M + thr0 f·ρT/n))` (via `Pool.P0171.sum_inv_rate_le` and `Pool.P0193.widV_le_sqrt`). This is
  the per-piece shape of P0193's `pieceW_le_sqrt`, with `c₀ = max_f thr0 f·ρT/n`.

**Tests (`Pool/P0208/Tests.lean`)**, on P0203's instance `parL` (one copy, one thread with one slot, `x = 1/2`):
- `Pool.P0208.Tests.presAct_iff_parL`: the bridge instantiates.
- `Pool.P0208.Tests.widV_len_parL`: the floor bound instantiates with `xmin = 1/2`, `L = 1`, length `4`.
- `Pool.P0208.Tests.rS_parL`: the round range is exactly `1/x = 2` (so `rS_le` is attained).
- `Pool.P0208.Tests.floor_needed` (negative control): `xmin = 1` is not a floor (`1 > x = 1/2`), and `rS_le`'s
  conclusion fails for it (`rS = 2 > 1`).

- **Positive control for the main theorem** (all hypotheses discharged): `Pool.P0208.Tests.goodV_parL` (on `parL`
  P0203's `GoodV` holds for EVERY coin prefix when `L > T`, since each gated error is in `[−2, 2]` by
  `Pool.P0208.Tests.abs_DS_le`, via `Pool.P0208.Tests.abs_runSum_gD_le`), `Pool.P0208.Tests.fits_parL` (`Fits`
  always holds), `Pool.P0208.Tests.active0` (the sampled copy is active at round 0), and
  **`Pool.P0208.Tests.tails_parL`**: `tails_of_good` instantiated on the nonempty interval `[0, 1)` with `T = 1`,
  `L = 2`.

**Limitations (stated up front).**
- **Horizon.** Every tail here holds only for intervals `[s, s')` with `s' ≤ T`. P0186's `ActHyp.hlo` is a field
  quantified over ALL `s ≤ s'`. So `hlo_of_good` and `hlo_len` do NOT build an `ActHyp` record, and `run_bound_mix` /
  `cov_cert_mix` cannot be applied from them alone. That needs either a horizon-restricted `ActHyp` (P0186's bound
  only reads rounds `< T`), or a padding argument beyond `T`. Padding would also change the other `ActHyp` fields that
  mention `ℓ`. Neither is done here.
- **`hup` is not discharged.** P0186's `hup` is about the record data `recD` (the forced run's `fChat` for UNSAMPLED
  copies) under "not retired in the record's run" only. The upper tail here (`tails_of_good`, second conjunct) is for
  the ACTUAL run's data of a copy ACTIVE at every round of `[s, s')`. Forced (unsampled) comparator copies are not
  covered; P0203 applies to their forced runs as P0194's process with other fixed bits, but that union and the bridge
  to `recD`/`recAux` are open. For sampled copies, the step from `hup`'s not-retired hypothesis to "active on
  `[E c, e)`" (start-pool membership) is also not proved.
- **No-overflow is a hypothesis** (`Fits` at every round `< T`). Its probability (P0176/P0185's pool sizes on P0194's
  process with its coin-dependent rule, cf. P0200) is not bounded here.
- **The good event is P0203's**, for fixed sampling/filter bits `ωs, φ`. P0186 also needs the record upper tail of
  UNSAMPLED copies in their FORCED runs. Those are P0194's process with other fixed bits (forced sampling bit, no
  filter bits). P0203 and `tails_of_good` apply to them unchanged, but the union over forced runs and the bridge to
  P0186's `recD`/`recAux` are not done here.
- The length-only form loses the thread benefit (it uses the smallest rate). The thread-aware form needs P0186 with
  P0193's per-piece widths, which is not done.
- Only the slot tails. P0186's other hypotheses (learner, IX, BASE draws and estimate, fake data) are not touched.
