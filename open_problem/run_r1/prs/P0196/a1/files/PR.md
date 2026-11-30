type: lemma
title: Probing term of P0181's round-level process, pathwise (P0166's C9, probing part; uses P0187's probeVal): if every active member holds exactly one slot position, each member is active on an interval [E x, b x), and at every (b″) check the true gap since entry is ≤ the estimated gap + W, then Σ_{t<T} Σ_y probeVal ≤ (Λ̄ + W + Bmin)·#(members ever active); the step "still active after a check ⇒ rule (b″) did not fire ⇒ estimated gap < Λ" is proved from P0181's rule; placement, interval and concentration are hypotheses, not discharged
tags: upper-bound, probes, accounting, process
depends: P0187, P0181, P0156

**What this is.** P0187 splits the expected regret of P0181's process into ALG's, BASE's and the probing term.
The probing term is `(1/S)·Σ_t E[Σ_y probeVal t y]`, where `probeVal` is (occupant's loss − BASE's policy loss) on
an occupied active slot position and `0` elsewhere. This PR bounds `Σ_{t<T} Σ_y probeVal t y` pathwise, for a fixed
coin path `ω`. It is the constant-rate case: in P0181 every member has one slot, so its per-round probing mass is
`1/S`. P0129/P0174's Abel identity is not needed because the rate is constant while the member is active.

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
  `≤ Λ̄`, `0 ≤ Λ̄ + W`, and at every check boundary `m` inside (`E x < m < b`, `Bmin ∣ m`) the true gap since entry is
  `≤ estGap m + W` (`hconc`), then the member's total gap against BASE over its active rounds is
  `≤ Λ̄ + W + Bmin`.
- **`Pool.P0196.probe_total_le_count`**: under `hplace`, `hint` and `hconc` for every member,
  `Σ_{t<T} Σ_y probeVal t y ≤ (Λ̄ + W + Bmin)·#{x | ∃ t < T, x active at t}`.

**Open hypotheses (stated, not discharged).**
- `hplace`: a no-overflow property of the layout `occ`. It holds for P0111-type capped layouts when the members fit
  in the slots. It is not proved here for any concrete `occ`.
- `hint`: the active rounds of a member form the interval `[E x, b x)`. In zRun, membership in the start pools runs
  from the sampling unit until a merge removes the copy, and retirement is permanent (P0156's `aux_mono`). The
  membership half (no re-entry after removal) is not proved here.
- `hconc`: one-sided concentration of the member's slot estimate and of `Bh` at check times (P0158/P0139 shape),
  plus the identification `E[S·Lw·ℓ·1[observed]] = ℓ` (`Lw = 1`, one slot each).
- The count of ever-active members must still be bounded in expectation over the sampling coins.

**Use in C9 (CLAIMED).** With P0187: probing term ≤ `(1/S)·(Λ̄ + W + Bmin)·E[#ever-active members] + T·P(good
event fails)`.

**Limitations.** Pathwise and deterministic, for one coin path. Constant rate only (P0181's layout has no unit
argument). No probability, no expectation over `ωs`, `φ`.
