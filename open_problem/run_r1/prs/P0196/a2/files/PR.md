type: lemma
title: Probing term of P0181's round-level process for one-slot layouts, pathwise (P0166's C9, probing part; uses P0187's probeVal): if every active member holds exactly one slot position, each ever-active member is active on an interval [E x, b x) ⊆ [0, T), its margins are ≤ Λ̄ at its checks, and at every (b″) check the true gap since entry is ≤ the estimated gap + W, then Σ_{t<T} Σ_y probeVal ≤ (Λ̄ + W + Bmin)·#(members ever active); the step "still active after a check ⇒ rule (b″) did not fire ⇒ estimated gap < Λ" is proved from P0181's rule; placement, interval and concentration are hypotheses, not discharged
tags: upper-bound, probes, accounting, process
depends: P0187, P0181, P0156

**What this is.** P0187 splits the expected regret of P0181's process into ALG's, BASE's and the probing term.
The probing term is `(1/S)·Σ_t E[Σ_y probeVal t y]`, where `probeVal` is (occupant's loss − BASE's policy loss) on
an occupied active slot position and `0` elsewhere. This PR bounds `Σ_{t<T} Σ_y probeVal t y` pathwise, for a fixed
coin path `ω`. It covers **one-slot layouts only**: under the hypothesis `hplace`, every active member holds exactly
one of the `S` positions, so its per-round probing mass is the constant `1/S`. That is why P0129/P0174's Abel identity
is not needed. P0181's layout `occ` is a free parameter and may place a member on several positions. That is how
P0150's thread-dependent rates would be encoded with uniform `1/S` positions, and such layouts are **outside this
PR's scope**.

**Declarations (`Pool/P0196/Probing.lean`).**
- `Pool.P0196.sum_le_of_checks` (pure): for increments `g ≤ 1` and `0 < Bmin`, `0 ≤ M`, if the partial sum from `a` is
  `≤ M` at every check boundary `m` (`a < m < b`, `Bmin ∣ m`), then `Σ_{[a,b)} g ≤ M + Bmin`.
- `Pool.P0196.nSlots` (number of slot positions holding member `x` at round `t`) and `Pool.P0196.sum_probeVal_eq`:
  `Σ_y probeVal t y = Σ_x nSlots t x · (ℓ_t(arm x) − bPol t)`.
- `Pool.P0196.probe_total_le`: under `hplace` (`nSlots t x = 1` if `x` is active at `t`, else `0`, for `t < T`), and a
  per-member bound `Γ x` on `Σ_{t<T, x active}(ℓ_t(arm x) − bPol t)`, the probing sum is
  `≤ Σ_{x ever active before T} Γ x`.
- `Pool.P0196.estGap` (the estimated gap read by rule (b″): own data since entry minus BASE's estimate `Bh` since
  entry) and **`Pool.P0196.estGap_lt`**: if `x` is active at rounds `c` and `c + 1`, `E x ≤ c` and `Bmin ∣ c + 1`,
  then `estGap (c+1) < Λ x c`. The proof uses P0156's `mem_aux_succ` and P0181's `rhZ`: an active member that is not
  retired after a check did not trigger the rule.
- `Pool.P0196.member_le`: if `x` is active on exactly `[E x, b)` within the horizon (`hint`), the margins are
  `≤ Λ̄` **at the check rounds inside the lifetime** (`Λ x c ≤ Λ̄` only for `E x ≤ c` and `c + 1 < b`; so for margins
  growing with the age, `Λ̄` is the margin at the member's own lifetime, not at the horizon), `0 ≤ Λ̄ + W`, and at every check boundary `m` inside (`E x < m < b`, `Bmin ∣ m`) the true gap since entry is
  `≤ estGap m + W` (`hconc`), then the member's total gap against BASE over its active rounds is
  `≤ Λ̄ + W + Bmin`.
- **`Pool.P0196.probe_total_le_count`**: under `hplace`, and `hbT`, `hEb`, `hint`, `hΛ`, `hconc` required **only for
  copies that are active at some round `< T`** (copies never active, e.g. entering after `T`, are unconstrained),
  `Σ_{t<T} Σ_y probeVal t y ≤ (Λ̄ + W + Bmin)·#{x | ∃ t < T, x active at t}`.

**Open hypotheses (stated, not discharged).**
- `hplace`: a no-overflow property of the layout `occ`. CLAIMED, not proved anywhere: it holds for P0111-type capped
  one-slot layouts when the members fit in the slots. It is not proved here for any concrete `occ`.
- `hint` (with `hbT`, `hEb`): the active rounds of an ever-active member form an interval `[E x, b x)` with
  `b x ≤ T`. In zRun, membership in the start pools runs from the sampling unit until a merge removes the copy, and
  retirement is permanent (P0156's `aux_mono`). This is not proved here. (P0198, submitted separately, proves exactly
  this form.)
- `hconc`: one-sided concentration of the member's slot estimate and of `Bh` at check times (P0158/P0139 shape),
  plus the identification `E[S·Lw·ℓ·1[observed]] = ℓ` (`Lw = 1`, one slot each).
- The count of ever-active members must still be bounded in expectation over the sampling coins.

**Use in C9 (CLAIMED).** With P0187: probing term ≤ `(1/S)·(Λ̄ + W + Bmin)·E[#ever-active members] + T·P(good
event fails)`.

**Tests (`Pool/P0196/Tests.lean`).**
- `Pool.P0196.Tests.sum_checks_pos` (positive control of the check lemma with two interior checks): increments `1` on
  `[0,5)`, checks every 2 rounds, conclusion `5 ≤ 4 + 2`.
- `Pool.P0196.Tests.checks_needed` (negative control): with `M = 1` the check hypothesis fails at `m = 2`.
- On P0181's occupied-slot instance `parO`: `active0` (copy 0 is active at round 0), `nSlots0` (it holds exactly
  one slot position, i.e. `hplace` at `T = 1`), and `probe_parO`, which applies `probe_total_le_count` with an
  active member (`T = 1`, `b = 1`, `Λb = W = 0`). That instance has no interior check boundary, so `hconc` and `hΛ`
  hold vacuously there. The check logic is exercised by `sum_checks_pos`.

**Limitations.** Pathwise and deterministic, for one coin path. One-slot layouts only (`hplace`). P0150's
thread-dependent rates (several positions per member) are not covered. No probability, no expectation over `ωs`, `φ`.
