type: lemma
title: Occupancy of a thread by a migrating copy (P0065's curT): after its entry a copy is in thread i ≥ 1 for at most Bt(i−1) units of any window, so for rates following the current thread the variance proxy Σ_u 1/x(curT u) is ≤ |I|·M + thr0·ρ·T/n on every window I after entry (P0150 §1.1's bound, used by P0166's clock-determined margins); deterministic
tags: rates, concentration, threads, upper-bound
depends: P0065, P0150, P0166

**Limitations first.**
- Deterministic and combinatorial, about P0065's `Pool.P0065.curT` only.
- The "variance proxy" reading of `Σ 1/x(curT u)` assumes positive rates (`x i > 0`). The Lean statement does not
  require it: a zero rate would contribute `1/0 = 0` (see `sum_inv_rate_le` below).
- No concentration: P0158 supplies Freedman with clock-determined variances. This PR bounds the variance proxy that
  goes into it.
- No process, no margin choice, no union over copies.
- "Units" are P0065's units. In P0166's design a unit is a finest epoch of B_min rounds, so a per-round rate x gives the
  per-unit weight w i = B_min/x_i, and `sum_w_curT_le` applies with that w.

**Why.** P0150 §1.1 lets the probe rate of a member follow its CURRENT thread, x_i = min(x_max, n·B_i/T). Its key
observation is that the slot-estimate variance of any copy on any window of its life is at most |I|/x_max + R·ρ·T/n,
independent of the entry thread. The reason is that a copy stays in thread i for at most B_{i−1} units, and
B_{i−1}/x_i = ρT/n for uncapped threads. P0166 (C3, C7) needs this to bound its clock-determined margins Λ_y and θ.
P0158's open-items note lists "the curT bound on Var(I)" as open.

**Proved** (`Pool/P0171/VarT.lean`).
- `Pool.P0171.sub_lt_of_curT_eq`: if `E c ≤ x ≤ y` and `curT c x = curT c y = i ≥ 1` (with `Bt (i-1) > 0`), then
  `y − x < Bt (i-1)`.
  - Proof: otherwise a multiple m of `Bt (i-1)` lies in (x, y].
  - Then `curT c y ≤ canonT m ≤ i − 1`, by `Pool.P0065.curT_le_canonT` and `Pool.P0065.canonT_le_of_dvd`.
- `Pool.P0171.card_curT_eq_le`: for `E c ≤ a`, `#{x ∈ [a,b) : curT c x = i} ≤ Bt (i-1)` (`i ≥ 1`).
- `Pool.P0171.sum_w_curT_le`: for any `w : ℕ → ℝ` and `M` with `w 0 ≤ M`, all `Bt i > 0` and `E c ≤ a`:
  `Σ_{x∈[a,b)} w(curT c x) ≤ (b−a)·M + Σ_{i ∈ [1, thr0 c]} Bt(i−1)·max(w i − M, 0)`.
  - The sum is split as M + (w − M)⁺ and grouped by thread value; thread 0 contributes nothing.
- `Pool.P0171.sum_inv_rate_le`: P0150 §1.1's form. Assume `M ≥ 0`, `1/x 0 ≤ M`,
  `1/x i ≤ max M (T/(n·Bt i))` for `i ≥ 1` (true for `x i = min x_max (n·Bt i/T)` with `M = 1/x_max`), and
  `Bt (i−1) ≤ ρ·Bt i`. Then `Σ_{u∈[a,b)} 1/x(curT c u) ≤ (b−a)·M + thr0 c·(ρT/n)`.
  - Scope: positivity of the rates is NOT assumed. In Lean `1/0 = 0`, so a thread with rate `x i = 0` satisfies
    the hypotheses vacuously and contributes 0. The sum is the variance proxy of an importance-weighted slot
    estimate only for positive rates `x i > 0` (e.g. `x i = min x_max (n·Bt i/T)` with positive parameters).
    Uses of this bound as a variance bound must have `x i > 0`.

No divisibility chain between epoch lengths is used.

**Tests** (`Pool/P0171/Tests.lean`).
- `tight`: with `D = 2`, `Bt 0 = 2`, `Bt 1 = 1`, a copy entering thread 1 at unit 0 is in thread 1 exactly at units
  0 and 1, so the bound `Bt 0 = 2` is attained. The canonT values are computed (`canon1`, `canon2`).
- Negative control `before_entry`: a copy with entry 10 has `curT = thr0 = 1` at all units 0..9, i.e. 10 > Bt 0
  units. The hypothesis `E c ≤ a` is necessary.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
