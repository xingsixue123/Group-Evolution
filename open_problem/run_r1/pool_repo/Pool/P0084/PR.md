type: lemma
title: Expected loss of P0078's K-query pool machine is at most 1 + E_ω[Ψ ω] under P0063's coin-array law (Ψ = Hedge loss on P0052's start pools on all-Good runs, NE·B otherwise); memory bound Ns·log₂(NE·n·2^(Lt+1)(B+1)+1) + Ns²·log₂(NE·B+1), clock not counted
tags: machine, pool, upper-bound, infrastructure
depends: P0078, P0064, P0063, P0061, P0051, P0046, P0009

**Limitations first.**
- **Upper bound, not an equality.** `sum_expLoss_le` is an inequality; equality holds only per day on good runs
  (`dayLoss_eq`).
- **K-query setting** (`Ns` free queries per day, full information on the pool), not a single-query result. This is
  P0078's machine, whose day `0` plays an arbitrary arm (the `1` below).
- **Clock not counted.** The machine is time-dependent (its update reads the day index). `memBits_mach_le` bounds
  `log₂|State|` of this time-dependent machine. A homogeneous machine (P0001 `IsHomogeneous`, as in
  `MinimaxPolylogAchievable` or P0021's targets) needs `withClock`, adding `log₂(T+1)` bits (`T = NE·B + 1` here).
- **Level schedule.** The theorems assume only `lev a < Lt + 1`. If some `lev a = Lt`, merges can place copies at level
  `Lt + 1`, P0078's `Good` can fail on every path, `Ψ = NE·B`, and the bound is trivial. A useful bound needs
  `lev a + 1 ≤ Lt` (or a separate bound on the probability of `¬Good`); the convention `Lt = L + 1` of P0071/P0079
  with `lev a ≤ L` gives this.
- This PR is no regret bound yet. It reduces the machine's expected loss to an expectation, over P0063's coin array,
  of a pathwise quantity `Ψ`. `Ψ` is Hedge's loss over each epoch's start pool on good runs (every epoch `Good` in
  P0078's sense), and `NE·B` otherwise.
- The regret assembly (P0071's `expected_bound` with Hedge as the learner, P0079's parameters, P0063 for the bad
  event) is the next PR. It is written in my workspace and builds on this one.
- `Ψ` is stated on the machine's array, which has filter levels `0..Lt`. P0071/P0079 use levels `0..L` with
  `Lt = L+1`. The next PR drops the unused level by the same marginal lemma (`sum_bw_comp`).

**`Pool/P0084/Machine.lean`.**
- `Pool.P0084.sum_bw_comp`: a marginal of independent bits under an injective relabelling of coordinates.
  `Σ_y bw q y · G (y ∘ σ) = Σ_ω bw (q ∘ σ) ω · G ω`.
- `Pool.P0084.dayLoss_eq`: on a day `aB + r` where P0078's `Inv` holds and the pool is nonempty, the play law's
  expected loss `E (playL η x) (loss bit)` equals the `r`-th term of P0061's `hedgeLoss` over `U x`, with in-epoch
  losses `Pool.P0084.xa`. Helpers: `Pool.P0084.E_playL` (the play law's expectation as a weighted average over the pool
  copies), `Pool.P0084.E_le_one`, `Pool.P0084.sum_range_regroup`.
- `Pool.P0084.poolOf`, `Pool.P0084.cost` (hedgeLoss over the start pool, or `B` if it is empty) and `Pool.P0084.Ψ`.
- `Pool.P0084.path_le`: for every coin path `zf`, the play laws' expected losses over days `1..NE·B` are at most
  `Ψ (Φ (zf 0 ∘ inr) (zf ∘ succ))`. It uses P0078's `run_inv` on good runs and loss bits `≤ 1` otherwise.
- The coin law:
  - `Pool.P0084.sum_W_restrict`: future update coins integrate out.
  - `Pool.P0084.σ` and `Pool.P0084.σ_inj`: P0063's slot bits sit among the machine's coins. The sampling bits of
    epoch `a` are on day `aB`; the filter bits of epoch `a` are on day `(a+1)B`.
  - `Pool.P0084.Φ_ext`: the slot array `Φ` read off the coins is `y ∘ σ`.
  - `Pool.P0084.W_eq_bw` and `Pool.P0084.bw2_eq_bw`: P0064's coin weight is P0046's `bw`.
- **`Pool.P0084.sum_expLoss_le`**. Hypotheses: `0 < B`, `lev a < Lt + 1` for `a < NE`, every loss sequence `ℓ`.
  Then `Σ_{t < NE·B+1} (mach …).toQ.expLoss ℓ t ≤ 1 + Σ_ω bw2 (qOf K ps p) ω · Ψ … (u ↦ ℓ (u+1)) ω`. This is the exact
  coin-array law of P0063, P0071 and P0079.
- **`Pool.P0084.memBits_mach_le`**: `memBits ≤ Ns·log₂(NE·n·2^(Lt+1)·(B+1) + 1) + Ns²·log₂(NE·B + 1)`. This uses
  P0078's `card_PState_le`.

**Relation to P0072/P0080 (merged).** They give a second encoding with a pathwise correspondence and a per-epoch
Hedge identity. P0080 lists the law bridge to P0071's coin space as open; this PR is that bridge for P0078's machine.
