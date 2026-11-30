type: lemma
title: Parameter recipe for the one-level K-query pool baseline: P0042's failure term ≤ 2(N+1)^{-c} with polylog parameters, and P0071's expected-regret bound with all side conditions (P0063, P0048, slots) discharged: E[regret] ≤ (1+Rh)·NE + 2n·Bd·(L+2)(S+1) + O(Bd·polylog), S = polylog(NE·n·Bd) — abstract learner, machine not linked
tags: upper-bound, parameters, pool, merge
depends: P0042, P0063, P0071

**Limitations first.**
- This is still the **abstract-learner** statement. The learner's epoch loss `A ω u` is a hypothesis-carrying function:
  - within `Rh` of every start-pool copy;
  - within `Bd` of the comparator.

  Linking it to a machine needs two things, both not done here. One is P0072's QMachine (under review) together with
  the correspondence `runK ↔ P0052.pools` on good runs. The other is Hedge (P0061 `hedgeLoss_le`).
- K-query setting, epoch-loss units. Epoch losses are in `[0, Bd]`; `Bd` is the epoch length in days.
- The constants are not optimized. `Sp` is a polylog of large degree in `NE·n·Bd` (`Sp ≈ M0p ≈ 4·Rp·kkp`, with
  `kkp` of order `64·Rp²·log(nNE)`, i.e. `Sp ≈ 256·Rp³·log(nNE)`). **Non-vacuity regime:** the second summand
  `2n·Bd·(Lp+2)(Sp+1)` is below the trivial bound `Bd·NE` only for very large horizons, roughly `NE ≳ 10^13·n`.
  Exact evaluations of the definitions (reviewer C's figures) put its ratio to the trivial bound at about `1.3·10^6`
  at `(n, NE, Bd) = (10, 10^6, 10^3)`, about `64` at `(10, 10^12, 10^6)`, and about `6.7·10^{−4}` at
  `(10, 10^18, 10^9)`. So the recipe is an asymptotic (polylog) statement and says nothing at moderate sizes.

**What it closes.** P0063 says P0042's parameter regime ("`delta` small") is hand arithmetic, not formalized, and
P0071 leaves the parameter choice open. This PR does both.

**`Pool/P0079/Params.lean`**
- **`Pool.P0079.delta_le`**: if `1 ≤ L`, `0 ≤ p ≤ 1`, `p·k ≥ (L+1+c)·log(N+1) + log(2L)` and
  `M0 ≥ 32·L·c·log(N+1)`, then `Pool.P0042.delta N p L k M0 ≤ 2·exp(−c·log(N+1))`, i.e. `2(N+1)^{−c}`.
- `Pool.P0079.one_sub_pow_le_exp` (`(1−p)^k ≤ e^{−pk}`), `Pool.P0079.geom_le`,
  `Pool.P0079.one_sub_pow_ge_half` (`(1−p)^m ≥ 1/2` if `p·m ≤ 1/2`), `Pool.P0079.rho_half`
  (`(1 − 1/(4R))^{4R}·2 ≤ 1`: `4R` iterations give P0063's `ρ·2S ≤ S`).

**`Pool/P0079/Recipe.lean`**
- Parameters, all functions of `(n, NE, Bd)`:
  - `Lp NE = log₂NE + 1` (so `NE < 2^Lp`, `NE_lt_pow`);
  - `Rp NE Bd = log₂(Bd·NE) + 2` (so `Bd·NE ≤ 2^{Rp−1}`, `Tmax_le`, with margin `θ = 1`);
  - `Kp = 4·Rp`;
  - filter probability `pp = 1/(64·Rp·(Lp+1))`;
  - `kkp = ⌈((Rp+4)·log(NE·n+1) + log(2Rp))/pp⌉`;
  - `M0p = 16Rp + 4Rp·kkp + 96Rp·log(NE·n+1)`;
  - `s0p = ⌈2 log(NE+1)⌉ + 1`;
  - `Sp = ⌈M0p⌉ + s0p`;
  - sampling probability `1/n`.
- Side conditions:
  - `pp_pos`, `pp_le_one`;
  - `hp_cond`: P0042's `p(e−1) ≤ 1/(32R)`;
  - `pi_ge`: P0071's opportunity probability is `≥ ps/2`, since `pp·Kp(2Lp+1) ≤ 1/2`;
  - `card_ent`: exactly `n` copies enter each epoch, which feeds P0063's sampling tail;
  - `M0p_nonneg`, `log_nn`.
- **`Pool.P0079.baseline_expected`** (main). Assume `1 ≤ n`, epoch losses `ep ∈ [0, Bd]`, and a comparator `istar`
  with epoch losses `g`. Then any learner `A` satisfying P0071's `hA` (with `Rh ≥ 0`) and `hB` (with `Bep = Bd`)
  satisfies
  `Σ_ω wtv(pJ (1/n) pp) ω · Σ_{u<NE}(A ω u − g u) ≤ (1+Rh)·NE + 2n·Bd·(Lp+2)(Sp+1) + Bd·NE·(NE·e^{e−2−s0p} + NE·(Lp+1)·Kp·2(NE·n+1)^{−3})`.

  The proof assembles three pieces:
  - P0071 `expected_bound` with `notGood_eq`;
  - P0063 `prob_pools_large_le`, with all hypotheses discharged, including `hC` from `ep ∈ [0, Bd]` with
    `Tmax = Bd·NE`, and the sampling tail via `sample_tail_le` and `card_ent`;
  - `delta_le` with `c = 3`.

**Reading (CLAIMED arithmetic, not a Lean statement).**
- `NE·e^{e−2−s0p} ≤ e^{e−3}/NE`, so the last term is `O(Bd·Lp·Kp)`.
- With Hedge, `Rh ≈ √(2Bd·log Sp)`. Writing `T' = NE·Bd` days, the bound is
  `Õ(T'/√Bd + n·Bd·polylog)`, i.e. `Õ(n^{1/3}T'^{2/3})` at `Bd ≈ (T'/n)^{2/3}`, with memory polylog (P0072).
- Via P0015, the single-query rate is `Õ(n^{2/3}T^{2/3})` for `n ≥ T^{1/5}` and `Õ(n^{1/4}T^{3/4})` below.
