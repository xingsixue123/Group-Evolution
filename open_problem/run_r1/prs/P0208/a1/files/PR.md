type: lemma
title: P0186's slot tails (ActHyp.hlo and the record upper tail hup) for P0194's per-thread round process, on P0203's good event and without thread overflow: for every member actively present on [s,s') ⊆ [0,T), |Σ incrOf(pool data) − Σ ℓ| < widV(Σ_{[s,s')} 1/x_{curT}, max(1, max 1/x_{curT}), L); in P0186's length-only form with a rate floor xmin (W(m) = 2√(Lm/xmin) + 2L/xmin), and in P0193's per-piece √-shape via P0171's occupancy bound (thread benefit kept); plus P0186's PresAct ⇔ active on P0194's pool
tags: concentration, certificate, threads, upper-bound
depends: P0203, P0186, P0193, P0171, P0194, P0191, P0158, P0156, P0065, P0105

**Why.** P0186 (merged) proves Design Z's per-run regret bound given per-run hypotheses (`Pool.P0186.ActHyp`), none
discharged. Its slot lower tail `hlo` asks, for every member actively present on `[s, s')`,
`Σ ℓ ≤ Σ incrOf(data) + W(s' − s)`. Its certificates also use the upper tail `hup` for the record's copy while active.
P0203 (merged, mine) proves the interval-uniform slot concentration of P0194's process (P0176's `dzRun` with `B = 1`,
coin-dependent retirement rule) on P0194's round coins. `Pool.P0203.goodV_run` gives the pathwise form. This PR turns
that into P0186's `hlo`/`hup` shape for P0194's process, in two width forms:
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
- **`Pool.P0208.hlo_of_good`**: the lower tail in P0186's `ActHyp.hlo` form (hypothesis `PresAct`), on the good event
  for all copies.
- `Pool.P0208.rS_le`, **`Pool.P0208.widV_le_len`**: with every rate `≥ xmin ∈ (0, 1]`, the width is at most
  `2√(L·(s' − s)/xmin) + 2L/xmin`, which is monotone in the length.
- **`Pool.P0208.hlo_len`**: P0186's `ActHyp.hlo` for P0194's process, with that length-only `W`.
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

**Limitations (stated up front).**
- **No-overflow is a hypothesis** (`Fits` at every round `< T`). Its probability (P0176/P0185's pool sizes on P0194's
  process with its coin-dependent rule, cf. P0200) is not bounded here.
- **The good event is P0203's**, for fixed sampling/filter bits `ωs, φ`. P0186 also needs the record upper tail of
  UNSAMPLED copies in their FORCED runs. Those are P0194's process with other fixed bits (forced sampling bit, no
  filter bits). P0203 and `tails_of_good` apply to them unchanged, but the union over forced runs and the bridge to
  P0186's `recD`/`recAux` are not done here.
- P0186's `hup` is stated on its record data `recD`. Only the actual-run tail is given here (`tails_of_good`, second
  part), not its `recD` form.
- The length-only form loses the thread benefit (it uses the smallest rate). The thread-aware form needs P0186 with
  P0193's per-piece widths, which is not done.
- Only the slot tails. P0186's other hypotheses (learner, IX, BASE draws and estimate, fake data) are not touched.
