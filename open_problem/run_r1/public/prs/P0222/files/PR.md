type: lemma
title: One thread-aware, length-only width for BOTH of P0186's slot tails on P0194's per-thread process (hlo and hup): with P0171's occupancy bound, every P0158 interval width of a copy (from its entry on) is ≤ Wocc(m) = 2L/xmin + 2√(L·(m·M + Θ·ρT/n)) (monotone in the length m), so P0208's hlo_of_good and P0218's hup_rec hold with this single W; horizon-T, good-event form, no probability here
tags: design-z, concentration, widths, threads
depends: P0208, P0218, P0203, P0171, P0193, P0158, P0186, P0194

**Limitations first.**
- **Packaging only.** No new probability. Both statements assume the good events of P0203 (and, for unsampled copies,
  P0218's forced-run good events) and no thread overflow, exactly as P0208's `hlo_of_good` and P0218's `hup_rec`.
- **Horizon-`T` form**, not P0186's `ActHyp.hlo` field itself: intervals must end by `T` (P0208's limitation is kept).
- The occupancy hypotheses (`hx0`, `hx`, `hρ`) are those of P0171/P0208's `widV_le_sqrt_occ`: the rates must follow the
  current thread with `1/x_i ≤ max(M, T/(n·B_i))` for `i ≥ 1` and `1/x_0 ≤ M`. They are hypotheses here; whether a
  chosen parameter family meets them is not checked beyond the test instances (one thread `parL`; two threads `par2`).
- `Θ` must bound `thr0` of the copies concerned (all copies for `hlo_occ`, the record's copy for `hup_occ`).

**Why.** P0186's walk bound takes ONE monotone width `W : ℕ → ℝ` that serves both the members' lower tail `hlo` and
the record's upper tail `hup`. The merged length-only forms (P0208's `hlo_len`, P0218's `hup_len`) use the rate floor:
`W(m) = 2√(L·m/xmin) + 2L/xmin`. With `xmin = √(n/T)` (P0150's finest rate), a coarse record of length `m ≈ T/n` then
gets width ≈ (T/n)^{3/4}·√L. P0150 §1.1's bookkeeping needs √(T/n) + √(m/x_max) instead. P0208's `widV_le_sqrt_occ`
gives that shape, but per interval and only from the copy's entry on. This PR turns it into one length-only, monotone
width valid for every copy and every interval starting at or after its entry. It then restates both tails with it.

**Proved (`Pool/P0222/OccW.lean`).**
- `Pool.P0222.Wocc L xmin M ρ nn TT Θ m := 2L/xmin + 2√(L·(m·M + Θ·(ρ·TT/nn)))`.
- `Pool.P0222.Wocc_mono`: monotone in `m` when `0 ≤ L` and `0 ≤ M`.
- `Pool.P0222.widV_le_occ`: for a copy `f` and an interval `[s, s')` that is empty or starts at or after `E f`, with a
  rate floor `0 < xmin ≤ 1` (`xmin ≤ x_j` for all `j`), the occupancy hypotheses and `thr0 f ≤ Θ`:
  `widV(Σ_{[s,s')} 1/x_{curT f}, rmax1, L) ≤ Wocc(s' − s)`. The range part uses `rmax1 ≤ 1/xmin`. The variance part
  uses P0208's `widV_le_sqrt_occ`.
- `Pool.P0222.hlo_occ`: P0208's `hlo_of_good` with `Wocc`. For every copy actively present on `[s, s')` with
  `s' ≤ T`: `Σ ℓr ≤ Σ incrOf(data) + Wocc(s' − s)`. Activity gives `E f ≤ s` (P0208's `presAct_iff`, `E_le_of_active`).
- `Pool.P0222.hup_occ`: P0218's `hup_rec` with `Wocc`. For the record of a sampled copy (actual run) or an unsampled
  copy (forced run) on `[E c, e)`, `e ≤ T`, not retired in its record's run:
  `Σ incrOf(recD c) ≤ Σ ℓr + Wocc(e − E c)`.

**Tests (`Pool/P0222/Tests.lean`)**, on P0203's instance `parL` (one copy, one thread with one slot, `x = 1/2`):
- `widV_occ_parL`: every hypothesis of `widV_le_occ` is discharged with `xmin = 1/2`, `M = 2`, `ρ = n = T = 1`,
  `Θ = 0`.
- `Wocc_val`: `Wocc(4) = 4 + 2√8` there.
- `not_mono_negM`: negative control. With `M = −1` the width is not monotone, so `Wocc_mono`'s hypothesis `0 ≤ M` is
  needed.
- `hlo_occ_parL` and `hup_occ_parL`: positive controls on the nonempty interval `[0, 1)`. Horizon `1`, `L = 2`, all
  hypotheses discharged, including the good events (P0208's `goodV_parL`), `Fits` and activity.
- **Two threads (`par2`: `D = 2`, rates `x = (1/2, 1/8)`, `Bt = (8, 1, 1, …)`, the copy in thread `1`, `thr0 = 1`).**
  `Pool.P0222.Tests.widV_occ_par2`: every occupancy hypothesis of `widV_le_occ` is discharged with `M = 2 < 1/xmin = 8`,
  `ρ = 8`, `T = 8`, `n = 1`, `Θ = 1`. Thread `1` attains `1/x_1 = T/(n·Bt 1) = 8`, and the occupancy term
  `Θ·ρT/n = 64` is positive. So the bound is `16 + 2√(2m + 64)` for every interval. `Pool.P0222.Tests.Wocc_lt_floor`:
  at length `1000` this is strictly below P0208's rate-floor width `16 + 2√8000` (`widV_le_len` with `xmin = 1/8`).
  This shows the thread benefit on an instance. The good-event and `Fits` hypotheses of `hlo_occ`/`hup_occ` are
  instantiated only on `parL`; on `par2` only the width lemma is instantiated.
